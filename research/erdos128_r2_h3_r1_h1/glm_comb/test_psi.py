"""Test the LP certificate  Psi(I) = min { sum_v d_I(v) y_v : y >= 0, sum y = k - |I|,
   y_u + y_v <= 1 for all uv in E(G[V\\I]) }  (an independent 'fill' T of size k-|I|).

Because G[V\\I] is bipartite, this LP is integral, so Psi(I) is exactly
   min { e(I u T) : T subset V\\I independent, |T| = k - |I| },
i.e. a genuine half-set certificate.  Question: is Psi(I) <= n^2/50 ?
"""
import numpy as np
from itertools import combinations
from scipy.optimize import linprog
from core import min_half_exact, alpha_exact
from test_claimC import bipartite
from test_goodIS import all_bipartitions


def psi_LP(A, I, k):
    """Exact LP value of Psi(I).  A: graph, I: independent set (list)."""
    n = A.shape[0]
    Iset = set(I)
    comp = [v for v in range(n) if v not in Iset]
    q = k - len(I)
    if q <= 0:
        return 0.0
    if q > len(comp):
        return np.inf
    m = len(comp)
    idx = {v: i for i, v in enumerate(comp)}
    dI = np.array([sum(A[v, u] for u in I) for v in comp], dtype=float)
    # constraints: y_u + y_v <= 1 ; sum y = q ; 0<=y<=1
    A_ub, b_ub = [], []
    for ii in range(m):
        for jj in range(ii + 1, m):
            if A[comp[ii], comp[jj]]:
                row = np.zeros(m)
                row[ii] = 1
                row[jj] = 1
                A_ub.append(row)
                b_ub.append(1.0)
    A_eq = np.ones((1, m))
    b_eq = np.array([q], dtype=float)
    res = linprog(dI, A_ub=np.array(A_ub) if A_ub else None,
                  b_ub=np.array(b_ub) if b_ub else None,
                  A_eq=A_eq, b_eq=b_eq, bounds=[(0, 1)] * m, method="highs")
    return float(res.fun) if res.success else np.inf


def best_psi(A, k):
    """min over maximum-size good independent sets I of Psi(I)."""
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
            v = psi_LP(A, list(I), k)
            if v < best:
                best = v
                arg = I
        if found:
            break
    return best, arg


if __name__ == "__main__":
    rng = np.random.default_rng(3)
    from test_claimC2 import random_tf_3col
    print(f"{'n':>3s} {'min_half':>9s} {'E0':>7s} {'bestPsi':>9s} {'Psi/E0':>7s} {'a':>3s}")
    worst = (0, None)
    for n in [8, 10, 12, 14]:
        for _ in range(150 if n <= 12 else 40):
            A = random_tf_3col(n, rng)
            if A is None:
                continue
            k = n // 2
            w = np.ones(n) / n
            mh = min_half_exact(A, w)
            ps, I = best_psi(A, k)
            E0 = n * n / 50
            if ps / E0 > worst[0]:
                worst = (ps / E0, (n, mh, ps, E0, len(I) if I else 0, A.copy()))
            if mh > 0.005:
                print(f"{n:3d} {mh:9.5f} {E0:7.3f} {ps:9.4f} {ps/E0:7.3f} {len(I) if I else -1:3d}")
    print("worst Psi/E0 =", worst[0], "at n=", worst[1][0], "min_half=", round(worst[1][1], 5))
    print(worst[1][5].astype(int))
