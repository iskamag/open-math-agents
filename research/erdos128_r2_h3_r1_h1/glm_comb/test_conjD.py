"""Conjecture D: with I a maximum independent set and B,C a bipartition of V\\I,
     (a - d_q^B) + (a - d_q^C) <= n^2/(25 q),      q = k - a,  a = |I|.
Combined with Theorem 6 (A := I) this yields  min_{|S|=k} e(S) <= n^2/50.
Test on random + structured TF 3-colourable graphs, reporting the worst ratio.
"""
import numpy as np
from itertools import combinations
from core import min_half_exact, alpha_exact, color3, andrasfai, mobius, cycle, c5, petersen, blowup
from test_claimC import bipartite
from test_goodIS import all_bipartitions


def conjectD_value(A, I, B, C, k):
    n = A.shape[0]
    a = len(I)
    q = k - a
    if q <= 0:
        return 0.0, 0.0, np.inf
    if len(B) < q or len(C) < q:
        return np.inf, np.inf, np.inf
    dI = np.zeros(n)
    for v in range(n):
        dI[v] = sum(A[v, u] for u in I)
    dB = np.sort(dI[B])
    dC = np.sort(dI[C])
    D = (a - dB[q - 1]) + (a - dC[q - 1])
    return D, n * n / (25 * q), (dB[q - 1] + dC[q - 1])


def best_over_goodIS(A, k):
    n = A.shape[0]
    best = (np.inf, np.inf, np.inf, None)
    bestratio = np.inf
    for r in range(k, 0, -1):
        found = False
        for I in combinations(range(n), r):
            if any(A[i, j] for i, j in combinations(I, 2)):
                continue
            comp = [v for v in range(n) if v not in I]
            if not bipartite(A, comp):
                continue
            found = True
            for B, C in all_bipartitions(A, comp):
                D, bound, ds = conjectD_value(A, list(I), B, C, k)
                if bound <= 0:
                    continue
                if D / bound < bestratio:
                    bestratio = D / bound
                    best = (D, bound, ds, (I, len(B), len(C)))
        if found:
            break
    return best


if __name__ == "__main__":
    rng = np.random.default_rng(5)
    from test_claimC2 import random_tf_3col
    worst = 0
    print(f"{'n':>3s} {'minh':>7s} {'alpha':>6s} {'D':>8s} {'n^2/25q':>9s} {'ratio':>7s}")
    cases = []
    for name, A in [("A3", andrasfai(3)), ("A4", andrasfai(4)), ("A5", andrasfai(5)),
                    ("C7", cycle(7)), ("C9", cycle(9)), ("Mob8", mobius(8)), ("Mob12", mobius(12)),
                    ("Petersen", petersen())]:
        cases.append((name, A.astype(float)))
    for n in [8, 10, 12, 14]:
        for _ in range(150):
            A = random_tf_3col(n, rng)
            if A is not None:
                cases.append((f"rand{n}", A.astype(float)))
    for name, A in cases:
        n = A.shape[0]
        k = n // 2
        if n % 2:
            continue
        w = np.ones(n) / n
        mh = min_half_exact(A, w)
        al = alpha_exact(A, w)
        D, bound, ds, info = best_over_goodIS(A, k)
        if not np.isfinite(bound) or bound <= 0:
            continue
        r = D / bound
        if r > worst:
            worst = r
        if mh > 0.005:
            print(f"{n:3d} {mh:7.4f} {al:6.3f} {D:8.3f} {bound:9.3f} {r:7.3f}  {name} {info[1:] if info else ''}")
    print("worst D/(n^2/25q) =", round(worst, 4))
