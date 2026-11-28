"""Search machinery: weighted 3-colourable triangle-free graphs (twin-class representation).

A weighted graph is (A, w, part): A is a 0/1 support graph on m twin classes,
w in the simplex, part in {0,1,2}^m a proper 3-colouring of the support.
The object it represents is the complete blow-up with class weights w.
"""
import numpy as np
from core import (min_half_exact, alpha_exact, d2_exact, F1_sort, Xu_family,
                  subset_dp)


# ------------------------------------------------------------------ fast heuristics

def min_half_fast(A, w, rng=None, restarts=40):
    """Heuristic (upper bound) on min_{0<=x<=w, |x|=1/2} e(x) via Frank-Wolfe."""
    if rng is None:
        rng = np.random.default_rng(0)
    A = np.asarray(A, dtype=float)
    n = len(w)
    w = np.asarray(w, dtype=float)

    def lmo(grad):
        idx = np.argsort(grad, kind="stable")
        x = np.zeros(n)
        rem = 0.5
        for i in idx:
            if rem <= 1e-15:
                break
            take = min(w[i], rem)
            x[i] = take
            rem -= take
        return x

    best = np.inf
    starts = [w * 0.5]
    for v in range(n):
        g = np.ones(n)
        g[A[v] > 0.5] = -1.0
        starts.append(lmo(g))
    for _ in range(restarts):
        starts.append(lmo(rng.normal(size=n)))
    for x0 in starts:
        x = x0.copy()
        for _ in range(60):
            grad = A @ x
            s = lmo(grad)
            if 0.5 * float(s @ (A @ s)) < 0.5 * float(x @ (A @ x)) - 1e-14:
                x = s
            else:
                d = s - x
                b = float(grad @ d)
                if b >= -1e-14:
                    break
                aa = float(d @ (A @ d))
                t = 1.0 if aa <= 1e-14 else min(1.0, max(0.0, -b / aa))
                x = x + t * d
        best = min(best, 0.5 * float(x @ (A @ x)))
    return best


def max_indep_fast(A, w, rng=None, restarts=200):
    """Heuristic max-weight independent set (greedy + random restarts)."""
    if rng is None:
        rng = np.random.default_rng(0)
    A = np.asarray(A)
    n = len(w)
    best = 0.0
    for _ in range(restarts):
        key = rng.random(n) + 1e-6 * rng.normal(size=n)
        order = np.argsort(-key)
        chosen = np.zeros(n, dtype=bool)
        avail = np.ones(n, dtype=bool)
        for v in order:
            if avail[v]:
                chosen[v] = True
                avail &= ~A[v].astype(bool)
                avail[v] = False
        best = max(best, float(w[chosen].sum()))
    return best


# ------------------------------------------------------------------ evaluation

def eval_weighted(A, w, part, exact=True, rng=None):
    """All quantities of interest for a weighted 3-colourable TF graph."""
    A = np.asarray(A, dtype=float)
    w = np.asarray(w, dtype=float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    Wc = np.array([float(w[C[c]].sum()) for c in range(3)])
    deg = A @ w
    e_tot = float(0.5 * (w @ deg))
    eAB = float((w * C[0]) @ (A @ (w * C[1])))
    eAC = float((w * C[0]) @ (A @ (w * C[2])))
    eBC = float((w * C[1]) @ (A @ (w * C[2])))
    if exact and len(w) <= 16:
        mh = min_half_exact(A, w)
        al = alpha_exact(A, w)
        d2 = d2_exact(A, w)
    else:
        mh = min_half_fast(A, w, rng)
        al = max_indep_fast(A, w, rng)
        d2 = np.nan
    f1 = F1_sort(A, part, w)
    xu = Xu_family(A, part, w)
    return dict(mh=mh, alpha=al, D2=d2, e=e_tot, eAB=eAB, eAC=eAC, eBC=eBC,
                Wc=Wc, F1=f1, Xu=float(np.min(xu)), Xu_all=xu,
                min_d=float(deg.min()), max_d=float(deg.max()))


# ------------------------------------------------------------------ local search

def repair_tf(A, part, rng):
    """Remove triangles (across classes) at random."""
    A = A.copy()
    while True:
        tri = None
        n = A.shape[0]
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
            return A
        i, x, y = tri
        r = rng.random()
        if r < 0.33:
            A[i, x] = A[x, i] = 0
        elif r < 0.66:
            A[i, y] = A[y, i] = 0
        else:
            A[x, y] = A[y, x] = 0


def sa_weighted(m=9, steps=3000, seed=0, objective="families", constraints=None,
                init=None, temp0=0.003, temp1=1e-5, verbose=False, exact=True):
    """Simulated annealing over weighted 3-colourable TF graphs with m twin classes.

    objective: 'families' -> maximize min(F1, min_u X_u);  'exact' -> maximize min_half.
    constraints: dict with keys alpha, e, D2, eij, Wmin (lower bounds) / alpha_cap.
    """
    rng = np.random.default_rng(seed)
    if init is None:
        part = np.array([i % 3 for i in range(m)])
        A = np.zeros((m, m), dtype=int)
        w = np.ones(m) / m
    else:
        A, w, part = init[0].copy(), init[1].copy(), init[2].copy()
    cons = constraints or {}

    def penal(d):
        p = 0.0
        if "alpha_cap" in cons:
            p += 20.0 * max(0.0, d["alpha"] - cons["alpha_cap"])
        if "e_min" in cons:
            p += 20.0 * max(0.0, cons["e_min"] - d["e"])
        if "D2_min" in cons:
            if np.isfinite(d["D2"]):
                p += 20.0 * max(0.0, cons["D2_min"] - d["D2"])
        if "eij_min" in cons:
            for e in (d["eAB"], d["eAC"], d["eBC"]):
                p += 20.0 * max(0.0, cons["eij_min"] - e)
        if "Wmin" in cons:
            for W in d["Wc"]:
                p += 20.0 * max(0.0, cons["Wmin"] - W)
        return p

    def value(A, w, part):
        d = eval_weighted(A, w, part, exact=exact, rng=rng)
        v = min(d["F1"], d["Xu"]) if objective == "families" else d["mh"]
        return v - penal(d), v, d

    s, v, d = value(A, w, part)
    best_s, best_v, best_d, best_state = s, v, d, (A.copy(), w.copy(), part.copy())

    for step in range(steps):
        T = temp0 * (temp1 / temp0) ** (step / max(steps, 1))
        r = rng.random()
        if r < 0.45:
            # toggle an edge between different classes
            cand = [(i, j) for i in range(m) for j in range(i + 1, m) if part[i] != part[j]]
            if not cand:
                continue
            i, j = cand[rng.integers(len(cand))]
            A2 = A.copy()
            A2[i, j] = A2[j, i] = 1 - A2[i, j]
            A2 = repair_tf(A2, part, rng)
            w2, p2 = w, part
        elif r < 0.65:
            # recolour one class
            A2 = A.copy()
            p2 = part.copy()
            i = rng.integers(m)
            p2[i] = rng.integers(3)
            A2 = repair_tf(A2, p2, rng)
            # also drop same-colour edges
            for a in range(m):
                for b in range(a + 1, m):
                    if p2[a] == p2[b] and A2[a, b]:
                        A2[a, b] = A2[b, a] = 0
            w2 = w
        else:
            # weight shift
            A2, p2 = A, part
            w2 = np.maximum(0.0, w + rng.normal(scale=0.03, size=m))
            if w2.sum() <= 0:
                continue
            w2 = w2 / w2.sum()
        s2, v2, d2 = value(A2, w2, p2)
        if s2 >= s or rng.random() < np.exp((s2 - s) / max(T, 1e-12)):
            A, w, part, s, v, d = A2, w2, p2, s2, v2, d2
            if s > best_s:
                best_s, best_v, best_d = s, v, d
                best_state = (A.copy(), w.copy(), part.copy())
    return best_v, best_state, best_d


# ------------------------------------------------------------------ enumeration

def canonical(A, part=None):
    """Canonical form of a small labelled graph (min over permutations)."""
    A = np.asarray(A, dtype=np.uint8)
    n = A.shape[0]
    from itertools import permutations
    best = None
    for p in permutations(range(n)):
        B = A[np.ix_(p, p)]
        b = bytes(B.flatten().tobytes())
        if best is None or b < best:
            best = b
    return best


def enumerate_tripartite_tf(a, b, c, dedupe=True, cap=None):
    """All triangle-free tripartite graphs with fixed part sizes (a,b,c), labelled,
    optionally deduped up to isomorphism."""
    n = a + b + c
    part = [0] * a + [1] * b + [2] * c
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if part[i] != part[j]]
    out = []
    seen = set()
    for mask in range(1 << len(pairs)):
        if cap is not None and len(out) >= cap:
            break
        A = np.zeros((n, n), dtype=np.int8)
        for t, (i, j) in enumerate(pairs):
            if (mask >> t) & 1:
                A[i, j] = A[j, i] = 1
        # triangle-free?
        ok = True
        for i in range(n):
            nb = np.where(A[i])[0]
            if len(nb) >= 2:
                sub = A[np.ix_(nb, nb)]
                if sub.sum() > 0:
                    ok = False
                    break
        if not ok:
            continue
        if dedupe:
            key = canonical(A)
            if key in seen:
                continue
            seen.add(key)
        out.append(A)
    return out
