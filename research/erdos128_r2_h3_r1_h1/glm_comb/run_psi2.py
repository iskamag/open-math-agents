import sys
import numpy as np
sys.path.insert(0, "/home/iskam/src/vibe/maths/e128_h3_tri")
from opt_3col import sa_search
import search
from core import min_half_exact
from scipy.optimize import linprog
from test_claimC import bipartite
from itertools import combinations

def weighted_psi(A, w):
    m = A.shape[0]; best = np.inf; arg=None
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        if not all(not A[i,j] for i,j in combinations(S,2)): continue
        comp = [i for i in range(m) if i not in S]
        if not bipartite(A, comp): continue
        a = float(w[S].sum()); q = 0.5 - a
        if q < -1e-12: continue
        if q < 1e-12: best=0.0; arg=(S,None); continue
        if float(w[comp].sum()) < q - 1e-12: continue
        dS = A[np.ix_(comp,S)] @ w[S] if S else np.zeros(len(comp))
        cost = dS * w[comp]
        mm=len(comp); A_ub=[]; b_ub=[]
        for ii in range(mm):
            for jj in range(ii+1,mm):
                if A[comp[ii],comp[jj]]:
                    row=np.zeros(mm); row[ii]=1; row[jj]=1; A_ub.append(row); b_ub.append(1.0)
        res = linprog(cost, A_ub=np.array(A_ub) if A_ub else None, b_ub=np.array(b_ub) if b_ub else None,
                      A_eq=w[comp].reshape(1,-1), b_eq=np.array([q]), bounds=[(0,1)]*mm, method="highs")
        if res.success and res.fun < best: best=float(res.fun); arg=(S,res.x)
    return best, arg

res = []
for (na,nb,nc) in [(4,4,4),(5,4,3),(5,5,5),(4,3,3)]:
    for seed in range(3):
        v, al, ed, cs, bA, bw = sa_search(na,nb,nc, alpha_cap=None, steps=1200, seed=seed)
        res.append((v, al, (na,nb,nc), seed, bA, bw))
res.sort(key=lambda t:-t[0])
print(f"{'case':28s} {'minhalf':>8s} {'alpha':>6s} {'F1':>8s} {'Xu':>8s} {'Psi':>8s}")
for v, al, sz, seed, A, w in res[:8]:
    part = np.array([0]*sz[0]+[1]*sz[1]+[2]*sz[2])
    d = search.eval_weighted(A, w, part, exact=True)
    ps, arg = weighted_psi(A, w)
    print(f"{str(sz)+' s'+str(seed):28s} {d['mh']:8.6f} {d['alpha']:6.4f} {d['F1']:8.6f} {d['Xu']:8.6f} {ps:8.6f}  S={arg[0] if arg else None}")
