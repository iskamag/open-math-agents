import itertools
import numpy as np

def exact_min_half_small(A, w):
    """Exact min_{0<=x<=w, sum x = 0.5} 0.5 x^T A x for small n <= 16.
    Wait: for concave/indefinite quadratic over {0<=x<=w, sum x=0.5},
    an optimal solution exists with at most ONE fractional coordinate (0 < x_i < w_i)?
    WAIT: Is that true for indefinite x^T A x?
    NO! If A has a positive eigenvalue on the tangent space (e.g. a bipartite edge x1*x2 has +2 x1 x2,
    which is NOT concave, wait: on x1 + x2 = c, x1*x2 = x1(c - x1) IS CONCAVE!!
    Because A has ZERO diagonal! Wait: for ANY graph (zero diagonal), on ANY 2-variable line
    x_i + x_j = const, the quadratic is A_ij x_i x_j = A_ij x_i (c - x_i) which is CONCAVE since A_ij >= 0!!
    THEOREM (Motzkin-Straus / concavity on 1D faces):
    Since A_ii = 0 and A_ij >= 0, along EVERY edge of the polytope {0<=x<=w, sum x=0.5}
    (which moves two coordinates x_i += t, x_j -= t),
    f(t) = 0.5 x^T A x has second derivative d^2 f / dt^2 = -A_ij <= 0 (CONCAVE!!)!
    THEREFORE THE GLOBAL MINIMUM IS ALWAYS ATTAINED AT AN EXTREME POINT OF {0<=x<=w, sum x=0.5}!!
    An extreme point has AT MOST ONE coordinate strictly between 0 and w_i!!"""
    n = len(w)
    A = np.asarray(A, dtype=float)
    w = np.asarray(w, dtype=float)
    best = 1e9
    best_x = None
    # Enumerate all subsets S with sum_{i in S} w_i <= 0.5 and remaining vertex j with w_j >= 0.5 - sum_S
    # For n <= 15, 2^n <= 32768 is super fast!
    # Vectorized bitmask DP for subset weights and internal edge sums
    N = 1 << n
    W = np.zeros(N, dtype=float)
    E = np.zeros(N, dtype=float)
    # Precompute bit by bit
    for i in range(n):
        bit = 1 << i
        # for masks m < bit
        W[bit:2*bit] = W[:bit] + w[i]
        # edges from i to subset m:
        # compute dot(A[i, :i], indicator(m)) * w[i]
        # wait: do incrementally
        deg_in = np.zeros(bit, dtype=float)
        for j in range(i):
            if A[i, j] != 0:
                jb = 1 << j
                # add A[i,j]*w[j] to all m with bit j set
                deg_in[np.arange(bit) & jb != 0] += A[i, j] * w[j]
        E[bit:2*bit] = E[:bit] + w[i] * deg_in

    # Now for each mask m with W[m] <= 0.5 + 1e-12:
    # if W[m] >= 0.5 - 1e-12: candidate E[m]
    # else for each j not in m with W[m] + w[j] >= 0.5 - 1e-12:
    #   rem = 0.5 - W[m]
    #   val = E[m] + rem * sum_{i in m} A[j, i] * w[i]
    # Actually: sum_{i in m} A[j, i] * w[i] = (E[m | (1<<j)] - E[m]) / w[j] (if w[j] > 0)!
    exact_mask = (W >= 0.5 - 1e-12) & (W <= 0.5 + 1e-12)
    if np.any(exact_mask):
        idx = np.argmin(np.where(exact_mask, E, 1e9))
        if E[idx] < best:
            best = E[idx]
            best_x = np.array([w[i] if (idx & (1 << i)) else 0.0 for i in range(n)])

    sub_masks = np.where(W < 0.5 - 1e-12)[0]
    W_sub = W[sub_masks]
    E_sub = E[sub_masks]
    for j in range(n):
        if w[j] <= 1e-12:
            continue
        jb = 1 << j
        ok = ((sub_masks & jb) == 0) & (W_sub + w[j] >= 0.5 - 1e-12)
        if not np.any(ok):
            continue
        ms = sub_masks[ok]
        rem = 0.5 - W_sub[ok]
        # degree of j into m
        deg_j = (E[ms | jb] - E[ms]) / w[j]
        vals = E[ms] + rem * deg_j
        k = int(np.argmin(vals))
        if vals[k] < best:
            best = float(vals[k])
            m = int(ms[k])
            x = np.array([w[i] if (m & (1 << i)) else 0.0 for i in range(n)])
            x[j] = float(rem[k])
            best_x = x
    return best, best_x

def fast_min_half(A, w, n_restarts=30, rng=None):
    """Fast heuristic upper bound on min_{0<=x<=w, sum x=0.5} 0.5 x^T A x (exploiting extreme-point theorem!)."""
    if rng is None:
        rng = np.random.default_rng(0)
    n = len(w)
    if n <= 12:
        return exact_min_half_small(A, w)
    A = A.astype(float)
    best = 1e9
    best_x = None

    def lmo(grad):
        idx = np.argsort(grad)
        x = np.zeros(n)
        rem = 0.5
        for i in idx:
            take = min(w[i], rem)
            x[i] = take
            rem -= take
            if rem <= 1e-15:
                break
        return x

    starts = [w * 0.5]
    for v in range(n):
        g = np.ones(n)
        g[A[v] > 0.5] = -1.0
        starts.append(lmo(g))
    for _ in range(n_restarts):
        starts.append(lmo(rng.normal(size=n)))

    for x0 in starts:
        x = x0.copy()
        for _ in range(40):
            grad = A @ x
            s = lmo(grad)
            if 0.5 * float(s @ (A @ s)) < 0.5 * float(x @ (A @ x)) - 1e-13:
                x = s
            else:
                d = s - x
                b = float(grad @ d)
                if b >= -1e-13:
                    break
                a = float(d @ (A @ d))
                t = 1.0 if a <= 1e-13 else min(1.0, max(0.0, -b / a))
                x = x + t * d
        val = 0.5 * float(x @ (A @ x))
        if val < best:
            best = val
            best_x = x.copy()
    return best, best_x

def max_indep_weight_small(A, w):
    n = len(w)
    masks = [0]*n
    for i in range(n):
        for j in range(n):
            if A[i,j]: masks[i] |= (1<<j)
    best = 0.0
    def bt(i, avail, cur):
        nonlocal best
        if cur > best: best = cur
        if i == n: return
        # upper bound
        rem = sum(w[j] for j in range(i, n) if avail & (1<<j))
        if cur + rem <= best + 1e-12: return
        if avail & (1<<i):
            bt(i+1, avail & ~masks[i], cur + w[i])
        bt(i+1, avail, cur)
    bt(0, (1<<n)-1, 0.0)
    return best

def complete_maximal(A, part, rng):
    """Greedily add cross-part edges without creating triangles."""
    n = len(part)
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if np.dot(A[i], A[j]) == 0:
            A[i, j] = A[j, i] = 1
    return A

def sa_search(na, nb, nc, alpha_cap=None, steps=800, seed=0):
    rng = np.random.default_rng(seed)
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
    w = np.ones(n) / n
    if alpha_cap is not None:
        # start balanced
        w[:na] = 1.0/(3*na); w[na:na+nb] = 1.0/(3*nb); w[na+nb:] = 1.0/(3*nc)

    def eval_state(A, w):
        val, x = exact_min_half_small(A, w) if n <= 12 else fast_min_half(A, w, 25, rng)
        if alpha_cap is not None:
            al = max_indep_weight_small(A, w)
            if al > alpha_cap:
                return val - 0.5 * (al - alpha_cap), val, al, x
            return val, val, al, x
        return val, val, 0.0, x

    score, val, al, x = eval_state(A, w)
    best_score, best_val, best_al, best_A, best_w = score, val, al, A.copy(), w.copy()

    for step in range(steps):
        T = 0.002 * (0.05 ** (step / steps))
        if rng.random() < 0.45:
            # Edge mutation: pick a missing cross-part edge (i,j), add it, remove conflicting edges to common neighbors, then complete maximal
            non_edges = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
            if not non_edges:
                continue
            i, j = non_edges[rng.integers(len(non_edges))]
            A2 = A.copy()
            A2[i, j] = A2[j, i] = 1
            # break all triangles involving (i,j)
            common = np.where((A2[i] == 1) & (A2[j] == 1))[0]
            for k in common:
                if rng.random() < 0.5:
                    A2[i, k] = A2[k, i] = 0
                else:
                    A2[j, k] = A2[k, j] = 0
            A2 = complete_maximal(A2, part, rng)
            w2 = w
        else:
            # Weight mutation: either subgradient step or random Dirichlet perturbation
            A2 = A
            if rng.random() < 0.5:
                # shift weight between two vertices
                i, j = rng.choice(n, size=2, replace=False)
                delta = rng.uniform(-0.04, 0.04) * (1.0 - 0.7 * step / steps)
                w2 = w.copy()
                delta = min(delta, w2[j])
                delta = max(delta, -w2[i])
                w2[i] += delta
                w2[j] -= delta
            else:
                # push down active vertices in x
                w2 = w.copy()
                active = x > 1e-6
                noise = rng.normal(scale=0.015 * (1.0 - 0.7 * step / steps), size=n)
                w2 = np.maximum(0.0, w2 + noise - 0.01 * active)
                if w2.sum() <= 0:
                    continue
                w2 /= w2.sum()
        sc2, v2, al2, x2 = eval_state(A2, w2)
        if sc2 >= score or rng.random() < np.exp((sc2 - score) / max(T, 1e-9)):
            A, w, score, val, al, x = A2, w2, sc2, v2, al2, x2
            if sc2 > best_score:
                best_score, best_val, best_al, best_A, best_w = sc2, v2, al2, A2.copy(), w2.copy()

    # Exact verification if n <= 12
    exact_v, _ = exact_min_half_small(best_A, best_w) if n <= 12 else fast_min_half(best_A, best_w, 150, rng)
    exact_al = max_indep_weight_small(best_A, best_w)
    e_dens = 0.5 * float(best_w @ (best_A @ best_w))
    c_sizes = [best_w[:na].sum(), best_w[na:na+nb].sum(), best_w[na+nb:].sum()]
    return exact_v, exact_al, e_dens, c_sizes, best_A, best_w

if __name__ == "__main__":
    print("=== Unconstrained SA search over 3-colorable TF weighted graphs ===")
    for (na, nb, nc) in [(3,3,3), (4,3,3), (4,4,4), (5,4,3)]:
        best_v = 0
        for seed in range(5):
            v, al, ed, cs, bA, bw = sa_search(na, nb, nc, alpha_cap=None, steps=600, seed=seed)
            if v > best_v:
                best_v = v
                info = (v, al, ed, cs, bw)
        v, al, ed, cs, bw = info
        print(f"({na},{nb},{nc}) unconstrained: max min_half={v:.6f}, alpha={al:.4f}, e={ed:.5f}, classes={np.round(cs,3)}")

    print("\n=== Constrained alpha <= 0.38 SA search over 3-colorable TF weighted graphs ===")
    for (na, nb, nc) in [(4,4,4), (5,4,3), (4,3,3)]:
        best_v = 0
        for seed in range(6):
            v, al, ed, cs, bA, bw = sa_search(na, nb, nc, alpha_cap=0.38, steps=700, seed=100+seed)
            if al <= 0.385 and v > best_v:
                best_v = v
                info = (v, al, ed, cs, bA, bw)
        v, al, ed, cs, bA, bw = info
        print(f"({na},{nb},{nc}) alpha<=0.38: max min_half={v:.6f}, alpha={al:.4f}, e={ed:.5f}, classes={np.round(cs,3)}")
        print(f"   weights={np.round(bw, 3)}")
