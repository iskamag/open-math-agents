"""Exact min over the fractional half-set polytope by enumerating extreme points.

Fact: A has zero diagonal and A_ij >= 0, so along every edge of
P = {0 <= x <= w, sum x = 1/2} the objective is concave; hence the min is attained
at an extreme point, which has at most one fractional coordinate.

So:  min = min over T subseteq [m] with w(T) <= 1/2, and j not in T with
     w_j >= 1/2 - w(T), of   e(T) + x * e(j, T),   x = 1/2 - w(T).
Cost O(m 2^m).
"""
import numpy as np
from itertools import combinations


def min_half_enum(A, w):
    A = np.asarray(A, dtype=float)
    w = np.asarray(w, dtype=float)
    m = len(w)
    best = np.inf
    for mask in range(1 << m):
        idx = [i for i in range(m) if (mask >> i) & 1]
        wt = float(w[idx].sum()) if idx else 0.0
        if wt > 0.5 + 1e-12:
            continue
        eT = 0.0
        for a in range(len(idx)):
            for b in range(a + 1, len(idx)):
                eT += A[idx[a], idx[b]] * w[idx[a]] * w[idx[b]]
        if abs(wt - 0.5) < 1e-12:
            best = min(best, eT)
            continue
        x = 0.5 - wt
        for j in range(m):
            if (mask >> j) & 1:
                continue
            if w[j] < x - 1e-12:
                continue
            ejT = sum(A[j, i] * w[i] for i in idx)
            best = min(best, eT + x * ejT)
    return best


def c5_blowup_minhalf(s):
    """min_{|S|=n/2} e(S) for the C5 blow-up with parts s (tuple of 5 ints), n even."""
    n = sum(s)
    assert n % 2 == 0
    A = np.zeros((5, 5))
    for i in range(5):
        A[i, (i + 1) % 5] = A[(i + 1) % 5, i] = 1.0
    w = np.array(s, dtype=float) / n
    return min_half_enum(A, w)


if __name__ == "__main__":
    from itertools import product
    print("C5 blow-ups with all parts >= 1, n even, alpha < n/2:")
    print(f"{'parts':18s} {'n':>3s} {'min/n^2':>9s} {'alpha/n':>8s} {'>1/50?':>7s}")
    worst = (-1, None)
    for s in product(range(1, 13), repeat=5):
        n = sum(s)
        if n % 2 or n > 40:
            continue
        alpha = max(s[i] + s[(i + 2) % 5] for i in range(5))
        if alpha >= n // 2:
            continue
        v = c5_blowup_minhalf(s)
        if v > worst[0]:
            worst = (v, s, alpha / n)
        if v > 0.02 + 1e-9:
            print(f"{str(s):18s} {n:3d} {v:9.6f} {alpha/n:8.4f} {'YES':>7s}")
    print("WORST:", round(worst[0], 6), worst[1], "alpha/n=", round(worst[2], 4))
