"""Decisive structural test.

Claim C: for every 3-colourable graph G and every maximum independent set I,
G[V\\I] is bipartite.

If Claim C holds (even just for triangle-free G), then Theorem 6 applied with A = I
gives, writing alpha = |I| and q = k - alpha:

    e(I u B_low) + e(I u C_low) <= alpha*q - (d_q^B + d_q^C - alpha)_+ * q
                            <= (k-alpha) alpha <= (n/10)(2n/5) = n^2/25,

so min <= (k-alpha)alpha/2 <= n^2/50, with strict inequality whenever alpha < 2n/5.
That would prove H1 for all 3-colourable triangle-free graphs.
"""
import numpy as np
from itertools import combinations
from core import is_tf, color3


def bipartite(A, idx):
    """Is the induced subgraph on idx bipartite?"""
    idx = list(idx)
    if not idx:
        return True
    pos = {v: i for i, v in enumerate(idx)}
    color = {}
    for s in idx:
        if s in color:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            cu = color[u]
            for v in idx:
                if A[u, v]:
                    if v not in color:
                        color[v] = 1 - cu
                        stack.append(v)
                    elif color[v] == cu:
                        return False
    return True


def max_indep_sets(A):
    """All maximum independent sets (as frozensets)."""
    n = A.shape[0]
    best = 0
    out = []
    for r in range(n, 0, -1):
        found = []
        for S in combinations(range(n), r):
            ok = all(not A[i, j] for i, j in combinations(S, 2))
            if ok:
                found.append(frozenset(S))
        if found:
            return found
    return []


def test_exhaustive(nmax=6, require_tf=False):
    bad = []
    for n in range(1, nmax + 1):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(pairs)):
            A = np.zeros((n, n), dtype=np.int8)
            for t, (i, j) in enumerate(pairs):
                if (mask >> t) & 1:
                    A[i, j] = A[j, i] = 1
            c = color3(A)
            if c is None:
                continue
            if require_tf and not is_tf(A):
                continue
            for I in max_indep_sets(A):
                comp = [v for v in range(n) if v not in I]
                if not bipartite(A, comp):
                    bad.append((A.copy(), I))
        print(f"  n={n}: cumul bad = {len(bad)}")
    return bad


def test_random_tf(n, trials=3000, seed=0):
    rng = np.random.default_rng(seed)
    bad = []
    for _ in range(trials):
        p = rng.uniform(0.1, 0.7)
        A = np.zeros((n, n), dtype=np.int8)
        part = rng.integers(0, 3, size=n)
        for i in range(n):
            for j in range(i + 1, n):
                if part[i] != part[j] and rng.random() < p:
                    A[i, j] = A[j, i] = 1
        # remove triangles
        for _ in range(10):
            tri = None
            for i in range(n):
                nb = np.where(A[i])[0]
                for a in range(len(nb)):
                    for b in range(a + 1, len(nb)):
                        if A[nb[a], nb[b]]:
                            tri = (i, nb[a], nb[b])
                            break
                    if tri:
                        break
                if tri:
                    break
            if tri is None:
                break
            i, x, y = tri
            A[i, x] = A[x, i] = 0
        if not is_tf(A):
            continue
        for I in max_indep_sets(A):
            comp = [v for v in range(n) if v not in I]
            if not bipartite(A, comp):
                bad.append((A.copy(), I))
                break
    return bad


if __name__ == "__main__":
    print("=== exhaustive over all graphs, n <= 6 ===")
    bad = test_exhaustive(6, require_tf=False)
    print("non-TF counterexamples:", len(bad))
    print("=== exhaustive over all triangle-free graphs, n <= 7 ===")
    bad2 = test_exhaustive(7, require_tf=True)
    print("TF counterexamples:", len(bad2))
    for A, I in bad2[:3]:
        print(A, I)
    print("=== random TF graphs n = 8..12 ===")
    for n in range(8, 13):
        b = test_random_tf(n, trials=400, seed=n)
        print(f"  n={n}: {len(b)} bad")
        for A, I in b[:2]:
            print("   ", A.astype(int).tolist(), "I=", sorted(I))
