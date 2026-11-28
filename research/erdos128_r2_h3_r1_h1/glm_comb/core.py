"""Core exact tools for the 3-colourable triangle-free half-set problem (Erdos #128).

Everything here is exact (floating point only through the 2^n subset DP, which is
a finite algorithm).  Graphs are simple, undirected, stored as 0/1 numpy int arrays
or (for speed inside hot loops) as python int bitmasks.

Conventions
-----------
* A graph on n vertices is `A` (n x n 0/1 symmetric, zero diagonal).
* Weights are nonnegative, normalised to sum 1 (so the "half" is 1/2).
* For an unweighted graph every weight is 1/n and a "half set" is a k = n/2 set.
"""
import numpy as np
from itertools import combinations

# ---------------------------------------------------------------- basics


def is_tf(A):
    A = np.asarray(A)
    return int(np.sum((A @ A) * A)) == 0


def edges(A):
    n = A.shape[0]
    return [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j]]


def deg(A):
    return A.sum(axis=1)


def color3(A):
    """Return a proper 3-colouring (list of 0/1/2) or None."""
    A = np.asarray(A)
    n = A.shape[0]
    order = list(np.argsort(-A.sum(axis=1)))
    colors = [-1] * n
    nbr = [[j for j in range(n) if A[v, j]] for v in range(n)]

    def bt(t):
        if t == n:
            return True
        v = order[t]
        used = {colors[u] for u in nbr[v] if colors[u] >= 0}
        for c in range(3):
            if c not in used:
                colors[v] = c
                if bt(t + 1):
                    return True
                colors[v] = -1
        return False

    return colors if bt(0) else None


def all_colorings(A, limit=100000):
    """All proper 3-colourings up to nothing (i.e. all, as tuples)."""
    A = np.asarray(A)
    n = A.shape[0]
    nbr = [[j for j in range(n) if A[v, j]] for v in range(n)]
    out = []
    colors = [-1] * n

    def bt(t):
        if len(out) >= limit:
            return
        if t == n:
            out.append(tuple(colors))
            return
        v = t
        used = {colors[u] for u in nbr[v] if colors[u] >= 0}
        for c in range(3):
            if c not in used:
                colors[v] = c
                bt(t + 1)
                colors[v] = -1

    bt(0)
    return out


# ------------------------------------------------------- subset DP (weights)

def subset_dp(A, w):
    """Return (W, E) over all 2^n masks: W[m]=sum of w in m, E[m]=sum of A_ij w_i w_j inside m."""
    n = len(w)
    N = 1 << n
    W = np.zeros(N)
    E = np.zeros(N)
    for i in range(n):
        bit = 1 << i
        W[bit:2 * bit] = W[:bit] + w[i]
        if i:
            d = np.zeros(bit)
            for j in range(i):
                if A[i, j]:
                    jb = 1 << j
                    if jb < bit:
                        d.reshape(-1, 2 * jb)[:, jb:] += A[i, j] * w[j]
            E[bit:2 * bit] = E[:bit] + w[i] * d
    return W, E


def min_half_exact(A, w=None, half=0.5):
    """Exact min of sum_{uv in E} x_u x_v over 0<=x<=w, sum x = half.

    Uses the Motzkin-Straus/extreme-point fact: A has zero diagonal and nonnegative
    entries, hence the objective is concave along every edge of the box-simplex
    polytope, so the min is attained at an extreme point (at most one fractional
    coordinate).  Valid for n <= ~22.
    """
    A = np.asarray(A, dtype=float)
    n = A.shape[0]
    if w is None:
        w = np.ones(n) / n
    w = np.asarray(w, dtype=float)
    W, E = subset_dp(A, w)
    best = np.inf
    m1 = np.abs(W - half) < 1e-12
    if m1.any():
        best = float(E[m1].min())
    idx = np.where(W < half - 1e-12)[0]
    Wi = W[idx]
    Ei = E[idx]
    for j in range(n):
        if w[j] < 1e-15:
            continue
        jb = 1 << j
        ok = ((idx & jb) == 0) & (Wi + w[j] >= half - 1e-12)
        if not ok.any():
            continue
        ms = idx[ok]
        rem = half - Wi[ok]
        degj = (E[ms | jb] - E[ms]) / w[j]
        vals = Ei[ok] + rem * degj
        best = min(best, float(vals.min()))
    return best


def alpha_exact(A, w=None):
    """Exact max-weight independent set (n <= ~22)."""
    A = np.asarray(A)
    n = A.shape[0]
    if w is None:
        w = np.ones(n) / n
    w = np.asarray(w, dtype=float)
    N = 1 << n
    masks = np.arange(N, dtype=np.int64)
    ind = np.ones(N, dtype=bool)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i, j]:
                ind &= (((masks >> i) & 1) * ((masks >> j) & 1)) == 0
    W, _ = subset_dp(A, w)
    return float(W[ind].max())


def d2_exact(A, w=None, half=0.5):
    """Exact min over T of e(T)+e(V\\T)  (== min_x e(x)+e(1-x))."""
    A = np.asarray(A, dtype=float)
    n = A.shape[0]
    if w is None:
        w = np.ones(n) / n
    w = np.asarray(w, dtype=float)
    W, E = subset_dp(A, w)
    e_tot = float(E[-1])
    # e(T)+e(V\T) = e_tot - 2 e(T, V\T);  e(T,V\T) = sum_{i in T} w_i d_{V\T}(i)
    # do it directly by a second DP on the "cross" quantity:
    # cross[m] = sum_{i in m} w_i * (deg_w(i) - deg_w into m)
    degw = A @ w
    N = 1 << n
    cross = np.zeros(N)
    for i in range(n):
        bit = 1 << i
        if i:
            d = np.zeros(bit)
            for j in range(i):
                if A[i, j]:
                    jb = 1 << j
                    d.reshape(-1, 2 * jb)[:, jb:] += A[i, j] * w[j]
            cross[bit:2 * bit] = cross[:bit] + w[i] * (degw[i] - 2 * d)
    return float(e_tot - 2 * cross.min())


# ------------------------------------------------------------ the two families

def _fill_from_pool(A, w, fixed, pool, need, score):
    """Take all of `fixed` (weight <= half) and greedily `need` weight from `pool`
    (an independent set) ordered by `score` (ascending).  Exact because pool is
    independent so no internal edges appear."""
    rem = need
    x = fixed.astype(float) * w
    idx = np.where(pool)[0]
    idx = idx[np.argsort(score[idx], kind="stable")]
    for i in idx:
        if rem <= 1e-15:
            break
        take = min(w[i], rem)
        x[i] = take
        rem -= take
    if rem > 1e-12:
        return np.inf
    return float(0.5 * (x @ (A @ x)))


def F1_sort(A, part, w=None, half=0.5):
    """min over ordered pairs (i,j), i!=j, of e(all of class i + cheapest half-W_i from class j)."""
    A = np.asarray(A, dtype=float)
    n = A.shape[0]
    if w is None:
        w = np.ones(n) / n
    w = np.asarray(w, dtype=float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    Wc = [float(w[C[c]].sum()) for c in range(3)]
    best = np.inf
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            need = half - Wc[i]
            if need < -1e-12:
                continue
            score = A @ (w * C[i])
            v = _fill_from_pool(A, w, C[i], C[j], need, score)
            best = min(best, v)
    return best


def R_u(A, part, u, w=None):
    """R_u = (B \\ N_B(u)) u (C \\ N_C(u)) for u in class A (any class)."""
    part = np.asarray(part)
    ci = part[u]
    nb = A[u] > 0.5
    out = np.zeros(A.shape[0], dtype=bool)
    for v in range(A.shape[0]):
        if part[v] != ci and not nb[v]:
            out[v] = True
    return out


def Xu_family(A, part, w=None, half=0.5, trim=True):
    """Exact X_u for every u:
       if w(R_u) >= half: min over half-subsets of R_u (trim), else
       R_u + cheapest (half - w(R_u)) of the own class by d_{R_u}.
    Returns the list of values (inf when undefined/impossible)."""
    A = np.asarray(A, dtype=float)
    n = A.shape[0]
    if w is None:
        w = np.ones(n) / n
    w = np.asarray(w, dtype=float)
    part = np.asarray(part)
    out = []
    for u in range(n):
        ci = part[u]
        if w[u] < 1e-15:
            out.append(np.inf)
            continue
        Ru = R_u(A, part, u)
        Wr = float(w[Ru].sum())
        if Wr > half + 1e-12:
            if trim and n <= 22:
                # min over half-subsets of R_u
                idx = np.where(Ru)[0]
                sub = np.zeros(n, dtype=bool)
                best = np.inf
                # brute force over sub-masks with weight ~ half
                W, E = subset_dp(A[np.ix_(idx, idx)], w[idx])
                m = len(idx)
                # need weight 'half' from these
                sel = np.abs(W - half) < 1e-12
                if sel.any():
                    best = float(E[sel].min())
                # fractional fill (generic)
                ii = np.where(W < half - 1e-12)[0]
                Wi, Ei = W[ii], E[ii]
                for j in range(m):
                    if w[idx[j]] < 1e-15:
                        continue
                    jb = 1 << j
                    ok = ((ii & jb) == 0) & (Wi + w[idx[j]] >= half - 1e-12)
                    if not ok.any():
                        continue
                    ms = ii[ok]
                    rem = half - Wi[ok]
                    dg = (E[ms | jb] - E[ms]) / w[idx[j]]
                    vals = Ei[ok] + rem * dg
                    best = min(best, float(vals.min()))
                out.append(best)
            else:
                out.append(np.inf)
        else:
            need = half - Wr
            score = A @ (w * Ru)
            v = _fill_from_pool(A, w, Ru, part == ci, need, score)
            out.append(v)
    return out


def family_values(A, part, w=None, half=0.5):
    """Return F1_sort and min_u X_u (with trim) and min_u X_u (no trim)."""
    f1 = F1_sort(A, part, w, half)
    xu = Xu_family(A, part, w, half, trim=True)
    xu0 = Xu_family(A, part, w, half, trim=False)
    return dict(F1=f1, Xu=float(np.min(xu)) if xu else np.inf,
                Xu_notrim=float(np.min(xu0)) if xu0 else np.inf)


# ------------------------------------------------------------- graph builders

def c5():
    A = np.zeros((5, 5), dtype=int)
    for i in range(5):
        A[i, (i + 1) % 5] = A[(i + 1) % 5, i] = 1
    return A


def petersen():
    verts = list(combinations(range(5), 2))
    n = len(verts)
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(n):
            if set(verts[i]).isdisjoint(verts[j]):
                A[i, j] = 1
    return A


def cycle(n):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        A[i, (i + 1) % n] = A[(i + 1) % n, i] = 1
    return A


def mobius(n):
    """C_n plus chords i ~ i+n/2 (n even)."""
    A = cycle(n)
    h = n // 2
    for i in range(h):
        A[i, i + h] = A[i + h, i] = 1
    return A


def andrasfai(m):
    """Andrasfai graph A_m: n = 3m-1 vertices, i ~ i+d for d = 1 mod 3 (d < n)."""
    n = 3 * m - 1
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for d in range(1, n):
            if d % 3 == 1:
                A[i, (i + d) % n] = 1
    return A


def blowup(H, mult):
    """Blow-up: replace vertex i of H by an independent set of size mult[i]."""
    H = np.asarray(H)
    h = H.shape[0]
    n = int(sum(mult))
    A = np.zeros((n, n), dtype=int)
    ofs = np.cumsum([0] + list(mult[:-1]))
    for i in range(h):
        for j in range(h):
            if H[i, j]:
                for p in range(mult[i]):
                    for q in range(mult[j]):
                        A[ofs[i] + p, ofs[j] + q] = 1
    return A, [c for c in range(h) for _ in range(mult[c])]


def blowup_weighted(H, weights):
    """Weighted blow-up: twin classes = vertices of H, weights = weights."""
    H = np.asarray(H)
    return H, np.asarray(weights, dtype=float)


def random_tripartite(a, b, c, p, rng):
    """Random triangle-free tripartite graph with fixed parts."""
    n = a + b + c
    A = np.zeros((n, n), dtype=int)
    part = [0] * a + [1] * b + [2] * c
    for i in range(n):
        for j in range(i + 1, n):
            if part[i] != part[j] and rng.random() < p:
                A[i, j] = A[j, i] = 1
    # remove triangles greedily
    changed = True
    while changed:
        changed = False
        for i in range(n):
            nb = np.where(A[i])[0]
            for j in nb:
                for kk in nb:
                    if j < kk and A[j, kk]:
                        # remove edge (i,j) or (j,kk)
                        if rng.random() < 0.5:
                            A[i, j] = A[j, i] = 0
                        else:
                            A[j, kk] = A[kk, j] = 0
                        changed = True
    return A, part


def complete_maximal(A, part, rng):
    """Greedily add cross-part edges without creating triangles (shuffled)."""
    n = len(part)
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if part[i] != part[j] and A[i, j] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if np.dot(A[i], A[j]) == 0:
            A[i, j] = A[j, i] = 1
    return A


def kneser(n_, k):
    """Kneser graph KG(n_,k): vertices = k-subsets, adjacency = disjointness."""
    vs = list(combinations(range(n_), k))
    m = len(vs)
    A = np.zeros((m, m), dtype=int)
    for i in range(m):
        for j in range(i + 1, m):
            if set(vs[i]).isdisjoint(vs[j]):
                A[i, j] = A[j, i] = 1
    return A


# --------------------------------------------------------------- verification

def check_basic():
    """Sanity checks against hand-computed values."""
    out = []
    for name, A in [("C5", c5()), ("Petersen", petersen()), ("C6", cycle(6)),
                    ("C8", cycle(8)), ("A3", andrasfai(3)), ("A4", andrasfai(4)),
                    ("A5", andrasfai(5)), ("Mob8", mobius(8)), ("Mob10", mobius(10))]:
        n = A.shape[0]
        w = np.ones(n) / n
        col = color3(A)
        mh = min_half_exact(A, w)
        al = alpha_exact(A, w)
        d2 = d2_exact(A, w)
        if col is not None:
            fv = family_values(A, col, w)
        else:
            fv = dict(F1=np.inf, Xu=np.inf, Xu_notrim=np.inf)
        out.append((name, n, is_tf(A), col is not None, mh, al, d2, fv))
    return out


if __name__ == "__main__":
    print(f"{'graph':8s} {'n':>3s} {'TF':>3s} {'3c':>3s} {'min/2':>9s} {'alpha':>7s} {'D2':>8s} "
          f"{'F1':>9s} {'Xu':>9s} {'Xu0':>9s} {'min(F1,Xu)':>11s} {'n^2/50':>8s}")
    for (name, n, tf, c3, mh, al, d2, fv) in check_basic():
        E0 = n * n / 50 / (n * n) if n else 0  # normalised: n^2/50 / n^2 = 1/50
        print(f"{name:8s} {n:3d} {str(tf):>3s} {str(c3):>3s} {mh:9.6f} {al:7.4f} {d2:8.5f} "
              f"{fv['F1']:9.6f} {fv['Xu']:9.6f} {fv['Xu_notrim']:9.6f} "
              f"{min(fv['F1'], fv['Xu']):11.6f} {1/50:8.5f}")
