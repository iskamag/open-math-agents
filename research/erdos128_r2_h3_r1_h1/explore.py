import itertools
import numpy as np

def min_half_edges_exact_unweighted(adj):
    """Exact min edges in a floor(n/2)-subset for small n <= 20."""
    n = len(adj)
    k = n // 2
    # bitmask adj
    masks = [0] * n
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                masks[i] |= (1 << j)
    best = 10**9
    best_S = None
    for comb in itertools.combinations(range(n), k):
        m = 0
        for v in comb:
            m |= (1 << v)
        e = 0
        for v in comb:
            e += (masks[v] & m).bit_count()
        e //= 2
        if e < best:
            best = e
            best_S = comb
    return best, best_S

def clebsch_graph():
    # Folded 5-cube: vertices are 0..15 representing x in F_2^4 (with 5th bit 0)
    # Adj iff popcount(x^y) == 1 or popcount(x^y) == 4
    n = 16
    adj = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(n):
            d = (i ^ j).bit_count()
            if d == 1 or d == 4:
                adj[i, j] = 1
    return adj

def petersen_graph():
    verts = list(itertools.combinations(range(5), 2))
    n = len(verts)
    adj = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(n):
            if set(verts[i]).isdisjoint(verts[j]):
                adj[i, j] = 1
    return adj

def c5_graph():
    n = 5
    adj = np.zeros((n, n), dtype=int)
    for i in range(n):
        adj[i, (i+1)%5] = 1
        adj[i, (i-1)%5] = 1
    return adj

def grotzsch_graph():
    # C5: 0..4, shadows 5..9, apex 10
    n = 11
    adj = np.zeros((n, n), dtype=int)
    for i in range(5):
        adj[i, (i+1)%5] = adj[(i+1)%5, i] = 1
        adj[i+5, (i+1)%5] = adj[(i+1)%5, i+5] = 1
        adj[i+5, (i-1)%5] = adj[(i-1)%5, i+5] = 1
        adj[i+5, 10] = adj[10, i+5] = 1
    return adj

def is_triangle_free(adj):
    A = np.array(adj, dtype=int)
    return int(np.trace(A @ A @ A)) == 0

def chromatic_le_3(adj):
    n = len(adj)
    colors = [-1] * n
    def bt(v):
        if v == n:
            return True
        used = {colors[u] for u in range(v) if adj[v][u]}
        for c in range(3):
            if c not in used:
                colors[v] = c
                if bt(v + 1):
                    return True
                colors[v] = -1
        return False
    return bt(0), colors

for name, G in [("C5", c5_graph()), ("Petersen", petersen_graph()), ("Grotzsch", grotzsch_graph()), ("Clebsch", clebsch_graph())]:
    n = len(G)
    e = G.sum() // 2
    tf = is_triangle_free(G)
    c3, _ = chromatic_le_3(G)
    best, best_S = min_half_edges_exact_unweighted(G)
    print(f"{name}: n={n}, e={e}, e/n^2={e/n**2:.5f}, TF={tf}, 3-col={c3}, min_half_e={best} (ratio={best/n**2:.6f}, vs 0.02) S={best_S}")

# Also test continuous weighted min_half for Petersen and C5 and perturbations!
def continuous_min_half(adj, w, n_restarts=40, rng=None):
    """Compute min_{0<=x<=w, sum x = 0.5} 0.5 * x^T A x using multi-start Frank-Wolfe + greedy + active-set."""
    if rng is None:
        rng = np.random.default_rng(42)
    A = np.array(adj, dtype=float)
    n = len(w)
    best = 1e9
    best_x = None

    # Helper: greedy feasible x maximizing/minimizing linear c^T x s.t. 0<=x<=w, sum x = 0.5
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

    # Start from random directions and all maximal independent sets (if small)
    starts = []
    # Uniform
    starts.append(w * 0.5)
    for _ in range(n_restarts):
        g = rng.normal(size=n)
        starts.append(lmo(g))
    # Also start from each vertex neighborhood (which is an independent set)
    for v in range(n):
        g = np.ones(n)
        for u in range(n):
            if A[v, u] > 0:
                g[u] = -1.0
        starts.append(lmo(g))

    for x0 in starts:
        x = x0.copy()
        for it in range(120):
            grad = A @ x
            s = lmo(grad)
            d = s - x
            # Exact line search on 0.5 (x + t d)^T A (x + t d) for t in [0, 1]
            # f'(t) = (A x)^T d + t (d^T A d)
            a = d @ (A @ d)
            b = grad @ d
            if b >= -1e-14:
                break
            if a <= 1e-14:
                t = 1.0
            else:
                t = min(1.0, max(0.0, -b / a))
            x = x + t * d
        val = 0.5 * (x @ (A @ x))
        if val < best:
            best = val
            best_x = x.copy()
    return best, best_x

# Check Petersen and C5 weighted
for name, G in [("C5", c5_graph()), ("Petersen", petersen_graph()), ("Clebsch", clebsch_graph())]:
    n = len(G)
    w = np.ones(n) / n
    val, x = continuous_min_half(G, w, n_restarts=100)
    print(f"Continuous uniform {name}: val={val:.8f}, x={np.round(x, 4)}")
