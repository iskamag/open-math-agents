"""Experiment 1: exhaustive over all 3-colourable TF supports with h <= 6 vertices,
weights optimised.  Maximize  min(F1_sort, min_u X_u)  and  exact min_half,
with and without H1-type constraints.
"""
import numpy as np
from itertools import permutations
import search
from core import (min_half_exact, alpha_exact, d2_exact, F1_sort, Xu_family,
                  color3, is_tf, all_colorings)


def canon(A):
    n = A.shape[0]
    best = None
    for p in permutations(range(n)):
        B = A[np.ix_(p, p)].astype(np.uint8)
        b = B.tobytes()
        if best is None or b < best:
            best = b
    return best


def enum_supports(hmax=6):
    """All 3-colourable TF graphs on <= hmax vertices, up to iso, with all 3-colourings."""
    out = []
    seen = set()
    for n in range(2, hmax + 1):
        # enumerate labelled graphs on n vertices, filter
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        if len(pairs) > 22:
            continue
        for mask in range(1 << len(pairs)):
            A = np.zeros((n, n), dtype=np.int8)
            for t, (i, j) in enumerate(pairs):
                if (mask >> t) & 1:
                    A[i, j] = A[j, i] = 1
            if A.sum() == 0:
                continue
            # triangle-free
            A2 = (A @ A) * A
            if A2.sum():
                continue
            key = canon(A)
            if key in seen:
                continue
            seen.add(key)
            cols = all_colorings(A, limit=200)
            if not cols:
                continue
            # keep colourings up to colour permutation
            cset = set()
            for c in cols:
                cset.add(tuple(sorted([tuple(v == k for v in c) for k in range(3)])))
            out.append((n, A, list(cset)))
    return out


def optimize_weights(A, part, objective="families", steps=1500, seed=0, cons=None):
    """SA over the simplex to maximise the objective (exact evaluation, small support)."""
    rng = np.random.default_rng(seed)
    h = A.shape[0]
    cons = cons or {}

    def pen(d):
        p = 0.0
        if "alpha_cap" in cons:
            p += 50 * max(0.0, d["alpha"] - cons["alpha_cap"])
        if "e_min" in cons:
            p += 50 * max(0.0, cons["e_min"] - d["e"])
        return p

    def val(w):
        d = search.eval_weighted(A, w, part, exact=True)
        v = min(d["F1"], d["Xu"]) if objective == "families" else d["mh"]
        return v - pen(d), v, d

    w = np.ones(h) / h
    s, v, d = val(w)
    best = (s, v, w.copy(), d)
    for step in range(steps):
        T = 0.01 * (1e-4 / 0.01) ** (step / steps)
        w2 = np.maximum(0.0, w + rng.normal(scale=0.05, size=h))
        if w2.sum() <= 0:
            continue
        w2 /= w2.sum()
        s2, v2, d2 = val(w2)
        if s2 >= s or rng.random() < np.exp((s2 - s) / max(T, 1e-12)):
            w, s, v, d = w2, s2, v2, d2
            if s > best[0]:
                best = (s, v, w.copy(), d)
    return best


if __name__ == "__main__":
    import sys
    hmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    sups = enum_supports(hmax)
    print(f"# supports with h<={hmax}: {len(sups)}")
    best_fam = (-1, None, None, None)
    best_mh = (-1, None, None, None)
    for (n, A, cols) in sups:
        for c in cols:
            part = np.array([next(k for k in range(3) if c[k][v]) for v in range(n)])
            s, v, w, d = optimize_weights(A, part, "families", steps=800, seed=hash(canon(A)) % 1000)
            if s > best_fam[0]:
                best_fam = (s, v, (A, part, w), d)
            s2, v2, w2, d2 = optimize_weights(A, part, "exact", steps=800, seed=1)
            if s2 > best_mh[0]:
                best_mh = (s2, v2, (A, part, w2), d2)
    print(f"max min(F1,Xu) = {best_fam[0]:.6f}")
    A, part, w = best_fam[2]
    print("support:\n", A)
    print("part:", part, "w:", np.round(w, 4))
    print("d:", {k: (round(v, 5) if isinstance(v, float) else v) for k, v in best_fam[3].items() if k != 'Xu_all'})
    print(f"max exact min_half = {best_mh[0]:.6f}")
    A, part, w = best_mh[2]
    print("support:\n", A)
    print("part:", part, "w:", np.round(w, 4))
    print("d:", {k: (round(v, 5) if isinstance(v, float) else v) for k, v in best_mh[3].items() if k != 'Xu_all'})
