import itertools
import numpy as np

def is_triangle_free(A):
    # A is 0/1 symmetric int matrix
    A2 = A @ A
    return int(np.sum(A2 * A)) == 0

def chromatic_le_3(A):
    n = len(A)
    colors = [-1] * n
    # order by degree desc
    order = np.argsort(-A.sum(axis=1))
    def bt(idx):
        if idx == n:
            return True
        v = order[idx]
        used = {colors[u] for u in range(n) if A[v, u] and colors[u] != -1}
        for c in range(3):
            if c not in used:
                colors[v] = c
                if bt(idx + 1):
                    return True
                colors[v] = -1
        return False
    return bt(0), colors

def continuous_min_half(A, w, n_restarts=50, rng=None):
    """Upper bound on min_{0<=x<=w, sum x = 0.5} 0.5 * x^T A x."""
    if rng is None:
        rng = np.random.default_rng(0)
    A = A.astype(float)
    n = len(w)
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
    # Neighborhood starts (independent sets!)
    for v in range(n):
        g = np.ones(n)
        g[A[v] > 0.5] = -1.0
        starts.append(lmo(g))
    # Random starts
    for _ in range(n_restarts):
        starts.append(lmo(rng.normal(size=n)))

    for x0 in starts:
        x = x0.copy()
        for _ in range(80):
            grad = A @ x
            s = lmo(grad)
            d = s - x
            b = float(grad @ d)
            if b >= -1e-13:
                break
            a = float(d @ (A @ d))
            t = 1.0 if a <= 1e-13 else min(1.0, max(0.0, -b / a))
            x += t * d
        val = 0.5 * float(x @ (A @ x))
        if val < best:
            best = val
            best_x = x.copy()
    return best, best_x

def andrasfai(k):
    n = 3 * k - 1
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for d in range(1, n):
            if d % 3 == 1:
                A[i, (i + d) % n] = 1
    return A

def gen_petersen(m, k):
    n = 2 * m
    A = np.zeros((n, n), dtype=int)
    for i in range(m):
        A[i, (i+1)%m] = A[(i+1)%m, i] = 1
        A[i, m+i] = A[m+i, i] = 1
        A[m+i, m+(i+k)%m] = A[m+(i+k)%m, m+i] = 1
    return A

def circulant(n, S):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in S:
            A[i, (i+s)%n] = A[(i+s)%n, i] = 1
    return A

def max_3col_tf_random(n_a, n_b, n_c, rng):
    """Build a maximal 3-colorable TF graph on parts A, B, C by random greedy edge addition."""
    n = n_a + n_b + n_c
    A = np.zeros((n, n), dtype=int)
    part = [0]*n_a + [1]*n_b + [2]*n_c
    pairs = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j]]
    rng.shuffle(pairs)
    for i, j in pairs:
        # check if i and j share a neighbor
        if np.dot(A[i], A[j]) == 0:
            A[i, j] = A[j, i] = 1
    return A

print("=== Classic 3-colorable TF graphs ===")
for k in range(2, 10):
    G = andrasfai(k)
    n = len(G)
    w = np.ones(n) / n
    val, _ = continuous_min_half(G, w, n_restarts=80)
    c3, _ = chromatic_le_3(G) if n <= 20 else (True, None)
    print(f"Andrasfai A_{k} (n={n}, deg={G.sum(axis=1)[0]}, e/n^2={G.sum()/(2*n*n):.5f}, 3col={c3}): min_half={val:.6f}")

for m, k in [(5, 2), (7, 2), (7, 3), (8, 3), (9, 2), (9, 4), (10, 3), (11, 2), (11, 3), (11, 4), (13, 5)]:
    G = gen_petersen(m, k)
    if is_triangle_free(G):
        n = len(G)
        w = np.ones(n) / n
        val, _ = continuous_min_half(G, w, n_restarts=60)
        c3, _ = chromatic_le_3(G) if n <= 22 else (None, None)
        if val >= 0.015:
            print(f"GP({m},{k}) (n={n}, e/n^2={G.sum()/(2*n*n):.5f}, 3col={c3}): min_half={val:.6f}")

print("\n=== Random maximal 3-colorable TF graphs (uniform weights) ===")
rng = np.random.default_rng(123)
best_overall = 0.0
best_info = None
for (na, nb, nc) in [(3,3,3), (4,3,3), (4,4,2), (4,4,4), (5,4,3), (5,5,5), (6,5,5), (6,6,6), (8,6,6), (8,8,4), (10,10,10)]:
    best_s = 0.0
    for trial in range(150):
        G = max_3col_tf_random(na, nb, nc, rng)
        n = len(G)
        w = np.ones(n) / n
        val, _ = continuous_min_half(G, w, n_restarts=30, rng=rng)
        if val > best_s:
            best_s = val
        if val > best_overall:
            best_overall = val
            best_info = ((na, nb, nc), G.copy())
    print(f"Parts ({na},{nb},{nc}): max min_half over 150 random maximal TF = {best_s:.6f}")

print(f"\nBest random uniform overall: {best_overall:.6f}")

# Now optimize BOTH graph edges (via local swap) and weights w using subgradient ascent on min_half!
def optimize_weights(A, steps=300, rng=None):
    if rng is None:
        rng = np.random.default_rng(7)
    n = len(A)
    w = np.ones(n) / n
    best_val = 0.0
    best_w = w.copy()
    for step in range(steps):
        val, x = continuous_min_half(A, w, n_restarts=30, rng=rng)
        if val > best_val:
            best_val = val
            best_w = w.copy()
        # Subgradient of min_{0<=x<=w, sum x=0.5} 0.5 x^T A x wrt w:
        # By envelope theorem, d/dw_i = -lambda_i where lambda_i = max(0, mu - (Ax)_i) for active upper bound x_i = w_i
        # Actually, vertices with x_i = w_i are "helping keep x^T A x small"; decreasing their w_i increases min_half!
        # More accurately: dual of linear step has multiplier on x_i <= w_i equal to max(0, mu - (Ax)_i), where mu is threshold.
        grad_x = A @ x
        # Estimate threshold mu as max of grad_x over i with x_i < w_i - 1e-6 (or min over x_i > 1e-6)
        in_x = x > 1e-5
        not_full = x < w - 1e-5
        if np.any(in_x & not_full):
            mu = float(np.median(grad_x[in_x & not_full]))
        else:
            # boundary between full and empty
            full_vals = grad_x[x >= w - 1e-5]
            empty_vals = grad_x[x <= 1e-5]
            mu = 0.5 * (float(np.max(full_vals)) + float(np.min(empty_vals))) if len(full_vals) and len(empty_vals) else float(np.mean(grad_x))
        # Increase w where x_i = 0 (or grad_x > mu), decrease where x_i = w_i and grad_x < mu
        subg = np.where(x >= w - 1e-5, grad_x - mu, 0.0) # <= 0, so moving in +subg decreases w_i on cheap full vertices!
        # Wait: envelope theorem: L(x, w, lam, mu) = 0.5 x^T A x + mu(0.5 - sum x) + sum lam_i (x_i - w_i), lam_i >= 0
        # Stationarity: (Ax)_i - mu + lam_i = 0 => lam_i = max(0, mu - (Ax)_i).
        # dV/dw_i = -lam_i <= 0! Wait: that's <= 0, projected onto sum w = 1 gives +(-lam_i + mean(lam))!
        lam = np.where(x >= w - 1e-4, np.maximum(0.0, mu - grad_x), 0.0)
        g = -lam
        g = g - np.mean(g)
        lr = 0.08 / (1.0 + 0.02 * step)
        w = w + lr * g
        # Project onto simplex
        u = np.sort(w)[::-1]
        cssv = np.cumsum(u) - 1.0
        ind = np.arange(1, n + 1)
        cond = u - cssv / ind > 0
        rho = ind[cond][-1]
        theta = cssv[cond][-1] / float(rho)
        w = np.maximum(w - theta, 0.0)
    # Final thorough check on best_w
    final_val, _ = continuous_min_half(A, best_w, n_restarts=150, rng=rng)
    return final_val, best_w

print("\n=== Weight optimization on Andrasfai A_3, A_4, A_5 & random maximal 3-col TF ===")
for name, G in [("A_3 (n=8)", andrasfai(3)), ("A_4 (n=11)", andrasfai(4)), ("A_5 (n=14)", andrasfai(5)), ("GP(7,2)", gen_petersen(7,2)), ("GP(9,2)", gen_petersen(9,2))]:
    val, bw = optimize_weights(G, steps=150, rng=rng)
    print(f"Weighted {name}: best min_half={val:.6f}, nonzero weights={np.round(bw[bw>1e-3], 3)}")

for idx in range(15):
    na, nb, nc = 4, 4, 4
    G = max_3col_tf_random(na, nb, nc, rng)
    val, bw = optimize_weights(G, steps=120, rng=rng)
    if val > 0.0195:
        print(f"Random (4,4,4) #{idx}: weighted min_half={val:.6f}, e/n^2={0.5*bw@G@bw:.5f}, bw={np.round(bw,3)}")
    elif idx < 5:
        print(f"Random (4,4,4) #{idx}: weighted min_half={val:.6f}")
