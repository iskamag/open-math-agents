"""Test: does Theorem 6, applied to the best 'good' independent set I
(I independent, G[V\\I] bipartite), already give  min_{|S|=k} e(S) <= n^2/50 ?

For a good I with a = |I| and bipartition (B,C) of V\\I, Theorem 6 gives
    min(e(I u B_low), e(I u C_low)) <= 0.5 * (k-a) * (a - Delta),
    Delta = (d_q^B + d_q^C - a)_+ ,  q = k - a.
We compute the minimum of this bound over all good I and all bipartitions, and
compare with n^2/50 and with the true min_half.
"""
import numpy as np
from itertools import combinations
from core import is_tf, color3, min_half_exact, alpha_exact
from test_claimC import bipartite, max_indep_sets


def all_bipartitions(A, comp):
    """All bipartitions of the induced subgraph on comp (list of (B,C) index lists)."""
    comp = list(comp)
    if not comp:
        return [([], [])]
    # connected components
    seen = set()
    comps = []
    for s in comp:
        if s in seen:
            continue
        stack = [s]
        seen.add(s)
        cur = []
        while stack:
            u = stack.pop()
            cur.append(u)
            for v in comp:
                if A[u, v] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        comps.append(cur)
    # each component: 2-coloring; if not bipartite return []
    parts = []
    for cc in comps:
        col = {cc[0]: 0}
        stack = [cc[0]]
        ok = True
        while stack:
            u = stack.pop()
            for v in cc:
                if A[u, v]:
                    if v not in col:
                        col[v] = 1 - col[u]
                        stack.append(v)
                    elif col[v] == col[u]:
                        ok = False
                        break
            if not ok:
                break
        if not ok:
            return []
        parts.append(([v for v in cc if col[v] == 0], [v for v in cc if col[v] == 1]))
    out = []
    for bits in range(1 << len(parts)):
        B, C = [], []
        for i, (b, c) in enumerate(parts):
            if (bits >> i) & 1:
                B += c
                C += b
            else:
                B += b
                C += c
        out.append((B, C))
    return out


def thm6_bound_for_I(A, I, B, C, k):
    """Theorem 6 bound 0.5*(k-a)*(a-Delta) with a=|I|, q=k-a, Delta=(d_q^B+d_q^C-a)_+."""
    a = len(I)
    q = k - a
    if q <= 0 or len(B) < q or len(C) < q:
        return np.inf, np.inf, np.inf
    dI = np.zeros(A.shape[0])
    for v in range(A.shape[0]):
        dI[v] = sum(A[v, u] for u in I)
    dB = np.sort(dI[B])
    dC = np.sort(dI[C])
    dqB = dB[q - 1]
    dqC = dC[q - 1]
    Delta = max(0.0, dqB + dqC - a)
    return 0.5 * q * (a - Delta), Delta, (dqB + dqC)


def best_good_independent_bound(A, k):
    n = A.shape[0]
    best = np.inf
    info = None
    for r in range(k, 0, -1):
        found = False
        for I in combinations(range(n), r):
            ok = all(not A[i, j] for i, j in combinations(I, 2))
            if not ok:
                continue
            comp = [v for v in range(n) if v not in I]
            if not bipartite(A, comp):
                continue
            found = True
            for B, C in all_bipartitions(A, comp):
                bnd, Delta, ds = thm6_bound_for_I(A, I, B, C, k)
                if bnd < best:
                    best = bnd
                    info = (r, Delta, ds, len(B), len(C))
        if found:
            break  # only maximum-size good independent sets
    return best, info


if __name__ == "__main__":
    rng = np.random.default_rng(11)
    print(f"{'n':>3s} {'min_half':>9s} {'alpha':>6s} {'bestThm6':>9s} {'E0':>7s} {'ratio':>6s} {'a':>3s} {'Delta':>7s} {'dqB+dqC':>8s} {'|B|,|C|':>8s}")
    worst = 0
    for n in [8, 10, 12, 14, 16]:
        for _ in range(120 if n <= 12 else 40):
            from test_claimC2 import random_tf_3col
            A = random_tf_3col(n, rng)
            if A is None:
                continue
            k = n // 2
            w = np.ones(n) / n
            mh = min_half_exact(A, w)
            al = alpha_exact(A, w)
            bnd, info = best_good_independent_bound(A, k)
            E0 = n * n / 50
            if mh > 1e-9 and bnd / n ** 2 > worst:
                worst = bnd / n ** 2
            if mh > 0.005:
                print(f"{n:3d} {mh:9.5f} {al/n:6.3f} {bnd:9.5f} {E0:7.3f} {bnd/E0:6.3f} "
                      f"{info[0] if info else -1:3d} {info[1] if info else -1:7.3f} "
                      f"{info[2] if info else -1:8.3f} {str((info[3],info[4])) if info else '':>8s}")
    print("worst bestThm6/n^2 among nontrivial:", worst)
