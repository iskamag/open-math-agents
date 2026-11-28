import numpy as np
from itertools import combinations
from core import min_half_exact, alpha_exact, andrasfai, petersen
from test_claimC import bipartite
from test_psi import psi_LP

def sigma_L_I(A, I, k):
    n = A.shape[0]; a = len(I); q = k - a
    if q <= 0: return 0.0
    dI = np.array([sum(A[v,u] for u in I) for v in range(n)], dtype=float)
    comp = [v for v in range(n) if v not in I]
    L = [v for v in comp if dI[v] <= a/2.0 + 1e-12]
    if len(L) < q: return np.inf
    return float(np.sort(dI[L])[:q].sum())

rng = np.random.default_rng(9)
from test_claimC2 import random_tf_3col
cases = [("A3", andrasfai(3).astype(float)), ("A4", andrasfai(4).astype(float)),
         ("A5", andrasfai(5).astype(float)), ("Petersen", petersen().astype(float))]
for n in [8,10,12,14]:
    for _ in range(150):
        A = random_tf_3col(n, rng)
        if A is not None: cases.append((f"rand{n}", A.astype(float)))
print(f"{'n':>3s} {'Isize':>5s} {'Psi':>7s} {'SigmaL':>7s} {'Psi<=Sig':>8s} {'Sig<=E0':>8s}")
bad1=bad2=0; worst=0
for name, A in cases:
    n=A.shape[0]
    if n%2: continue
    k=n//2; E0=n*n/50
    for r in range(k,0,-1):
        found=False
        for I in combinations(range(n), r):
            if any(A[i,j] for i,j in combinations(I,2)): continue
            comp=[v for v in range(n) if v not in I]
            if not bipartite(A,comp): continue
            found=True
            ps=psi_LP(A,list(I),k); sg=sigma_L_I(A,list(I),k)
            if ps > sg + 1e-9: bad1+=1
            if sg > E0 + 1e-9: bad2+=1
            worst=max(worst, sg/E0)
            if min_half_exact(A,np.ones(n)/n) > 0.005 and r==k:
                pass
        if found: break
print("violations Psi<=SigmaL:", bad1, "  SigmaL<=E0:", bad2, "  worst SigmaL/E0:", round(worst,4))
