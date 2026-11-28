"""Conjecture F: for a maximum independent set I with V\\I = B u C bipartite, q=k-|I|,
     min( Sigma_B(q), Sigma_C(q) ) <= n^2/50,
where Sigma_X(q) = sum of the q smallest d_I-values among X (weighted: cheapest weight q).
This is exactly the cost of the half-set  I u (cheapest q of B)  resp.  I u (cheapest q of C),
so Conjecture F => H1.
"""
import sys
import numpy as np
from itertools import combinations
from core import min_half_exact, alpha_exact, andrasfai, petersen, color3
from test_claimC import bipartite
from test_goodIS import all_bipartitions


def sigma_sorted(vals_w, q):
    """cheapest total weight q from a list of (d_I, weight)."""
    items = sorted(vals_w)
    rem = q
    c = 0.0
    for d, wt in items:
        if rem <= 1e-15:
            break
        take = min(wt, rem)
        c += take * d
        rem -= take
    return c if rem <= 1e-12 else np.inf


def conjF_weighted(A, w):
    A = np.asarray(A, dtype=float)
    w = np.asarray(w, dtype=float)
    m = A.shape[0]
    best = np.inf
    arg = None
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        if not all(not A[i, j] for i, j in combinations(S, 2)):
            continue
        comp = [i for i in range(m) if i not in S]
        if not bipartite(A, comp):
            continue
        a = float(w[S].sum())
        q = 0.5 - a
        if q < -1e-12:
            continue
        if q < 1e-12:
            best = 0.0
            arg = (S, None, None)
            continue
        # bipartition of comp
        col = {}
        ok = True
        for s in comp:
            if s in col:
                continue
            col[s] = 0
            stack = [s]
            while stack:
                u = stack.pop()
                for v in comp:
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
                break
        if not ok:
            continue
        dS = A[:, S] @ w[S] if S else np.zeros(m)
        for flip in (0, 1):
            B = [v for v in comp if col[v] == flip]
            C = [v for v in comp if col[v] == 1 - flip]
            sB = sigma_sorted([(dS[v], w[v]) for v in B], q)
            sC = sigma_sorted([(dS[v], w[v]) for v in C], q)
            v = min(sB, sC)
            if v < best:
                best = v
                arg = (S, B, C)
    return best, arg


def conjF_unweighted(A, k):
    n = A.shape[0]
    best = np.inf
    for r in range(k, 0, -1):
        found = False
        for I in combinations(range(n), r):
            if any(A[i, j] for i, j in combinations(I, 2)):
                continue
            comp = [v for v in range(n) if v not in I]
            if not bipartite(A, comp):
                continue
            found = True
            a = len(I)
            q = k - a
            dI = np.array([sum(A[v, u] for u in I) for v in range(n)], dtype=float)
            for B, C in all_bipartitions(A, comp):
                if len(B) < q or len(C) < q:
                    continue
                sB = float(np.sort(dI[B])[:q].sum())
                sC = float(np.sort(dI[C])[:q].sum())
                best = min(best, sB, sC)
        if found:
            break
    return best


if __name__ == "__main__":
    print("=== unweighted ===")
    from test_claimC2 import random_tf_3col
    rng = np.random.default_rng(13)
    print(f"{'n':>3s} {'minh':>8s} {'E0':>7s} {'conjF':>8s} {'F/E0':>7s}")
    worst = 0
    cases = [("A3", andrasfai(3)), ("A5", andrasfai(5)), ("Petersen", petersen())]
    for n in [8, 10, 12, 14]:
        for _ in range(200):
            A = random_tf_3col(n, rng)
            if A is not None:
                cases.append((f"rand{n}", A))
    for name, A in cases:
        n = A.shape[0]
        if n % 2:
            continue
        k = n // 2
        mh = min_half_exact(A.astype(float), np.ones(n) / n) * n * n
        v = conjF_unweighted(A.astype(float), k)
        E0 = n * n / 50
        worst = max(worst, v / E0)
        if mh > 0.3:
            print(f"{n:3d} {mh:8.2f} {E0:7.2f} {v:8.2f} {v/E0:7.3f} {name}")
    print("worst conjF/E0 =", round(worst, 4))

    print("\n=== weighted hard cases (parent SA) ===")
    sys.path.insert(0, "/home/iskam/src/vibe/maths/e128_h3_tri")
    from opt_3col import sa_search
    import search
    for (na, nb, nc) in [(4, 4, 4), (5, 4, 3), (4, 3, 3)]:
        for seed in range(3):
            v0, al, ed, cs, bA, bw = sa_search(na, nb, nc, alpha_cap=None, steps=1200, seed=seed)
            part = np.array([0] * na + [1] * nb + [2] * nc)
            d = search.eval_weighted(bA, bw, part, exact=True)
            v, arg = conjF_weighted(bA, bw)
            print(f"  ({na},{nb},{nc}) s{seed}: minhalf={d['mh']:.6f} alpha={d['alpha']:.4f} "
                  f"conjF={v:.6f}  (E0=0.02)")
