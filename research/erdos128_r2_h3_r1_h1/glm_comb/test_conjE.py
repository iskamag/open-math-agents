"""New bound (Theorem E):
   With I a maximum independent set, a=|I|, q=k-a, define
      H = {v in V\\I : d_I(v) > a/2},   L = {v in V\\I : d_I(v) <= a/2}.
   H is a vertex cover of G[V\\I] (TF: d_I(u)+d_I(v) <= a on every edge), hence
   H is independent, so |H| <= a < k.  Extending H by the (k-|H|) largest-cost
   vertices of L gives a vertex cover U of size k with
      cost(U) = e(I, V\\I) - Sigma_L(q),
   where Sigma_L(q) = sum of the q smallest d_I-values over L.
   Since Psi = e(I,V\\I) - max_{|U|=k, U cover} cost(U), we get
      Psi <= Sigma_L(q).
   This is TIGHT at the balanced C5 blow-up.
Conjecture E:  Sigma_L(q) <= n^2/50.
"""
import numpy as np
from itertools import combinations
from core import min_half_exact, alpha_exact, color3, andrasfai, petersen, c5
from test_claimC import bipartite
from test_goodIS import all_bipartitions
from test_psi import psi_LP


def sigma_L(A, I, k):
    n = A.shape[0]
    a = len(I)
    q = k - a
    if q <= 0:
        return 0.0
    dI = np.array([sum(A[v, u] for u in I) for v in range(n)], dtype=float)
    comp = [v for v in range(n) if v not in I]
    L = [v for v in comp if dI[v] <= a / 2.0 + 1e-12]
    if len(L) < q:
        return np.inf
    vals = np.sort(dI[L])
    return float(vals[:q].sum())


def best_sigma(A, k):
    n = A.shape[0]
    best = np.inf
    arg = None
    for r in range(k, 0, -1):
        found = False
        for I in combinations(range(n), r):
            if any(A[i, j] for i, j in combinations(I, 2)):
                continue
            comp = [v for v in range(n) if v not in I]
            if not bipartite(A, comp):
                continue
            found = True
            s = sigma_L(A, list(I), k)
            if s < best:
                best = s
                arg = I
        if found:
            break
    return best, arg


if __name__ == "__main__":
    rng = np.random.default_rng(9)
    from test_claimC2 import random_tf_3col
    print(f"{'n':>3s} {'minh':>8s} {'E0':>7s} {'Psi':>8s} {'SigmaL':>8s} {'Sig/E0':>7s}")
    worstE = 0
    viol = []
    cases = []
    for name, A in [("A3", andrasfai(3)), ("A4", andrasfai(4)), ("A5", andrasfai(5)),
                    ("Petersen", petersen())]:
        cases.append((name, A.astype(float)))
    for n in [8, 10, 12, 14]:
        for _ in range(200):
            A = random_tf_3col(n, rng)
            if A is not None:
                cases.append((f"rand{n}", A.astype(float)))
    for name, A in cases:
        n = A.shape[0]
        if n % 2:
            continue
        k = n // 2
        w = np.ones(n) / n
        mh = min_half_exact(A, w)
        ps, I = None, None
        from test_psi import best_psi
        ps, I = best_psi(A, k)
        sg, I2 = best_sigma(A, k)
        E0 = n * n / 50
        if sg / E0 > worstE:
            worstE = sg / E0
        if mh > 0.005:
            print(f"{n:3d} {mh*n*n:8.3f} {E0:7.2f} {ps:8.3f} {sg:8.3f} {sg/E0:7.3f}  {name}")
        if sg > E0 + 1e-9:
            viol.append((name, n, sg, E0))
    print("worst SigmaL/E0 =", round(worstE, 4), " violations:", len(viol))
    for v in viol[:5]:
        print("   VIOLATION", v)
