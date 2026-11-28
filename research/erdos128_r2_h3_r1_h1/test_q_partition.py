import numpy as np

def eval_q_bounds(A, w, part):
    """Evaluate purely algebraic (NO SORTING!) bounds using q(x) = c(u,x)/d(u) and F1_avg."""
    n = len(w)
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]
    deg = A @ w

    # 1. Pure F1_avg (uniform 2-color)
    f1_avg = 1e9
    for i in range(3):
        for j in range(3):
            if i == j: continue
            if W[i] <= 0.5 and W[i] + W[j] >= 0.5 and W[j] > 1e-12:
                eij = float((w * C[i]) @ (A @ (w * C[j])))
                f1_avg = min(f1_avg, (0.5 - W[i]) / W[j] * eij)

    # 2. 4-line bound (uniform)
    four_line = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        ejk = float((w * C[j]) @ (A @ (w * C[k])))
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            du = float(deg[u])
            if du < 0.5 - 1e-12 and 1.0 - W[i] - du > 1e-12:
                four_line = min(four_line, ejk * (0.5 - du) / (1.0 - W[i] - du))

    # 3. Algebraic q(x) = c(u, x) / d(u) fractional partition (NO SORTING!)
    q_min_xy = 1e9      # min over u of min(e(Y_q), e(X_q))
    q_half_sum = 1e9    # min over u of 0.5 * (e(Y_q) + e(X_q))
    q_avg_sum = 1e9     # class-averaged 0.5*(e(Y_q)+e(X_q)) (check if averaging over u works!)
    q_min_plus_b0c0 = 1e9

    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        if W[i] <= 1e-12: continue
        u_vals_sum = 0.0
        u_w_sum = 0.0
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            du = float(deg[u])
            if du <= 1e-12 or du >= 0.5 - 1e-12: continue
            nu = A[u] > 0.5
            B0 = C[j] & (~nu); C0 = C[k] & (~nu)
            eB0C0 = float((w * B0) @ (A @ (w * C0)))
            wB0 = float(np.sum(w[B0])); wC0 = float(np.sum(w[C0]))

            ku = 0.5 - du
            if W[i] < ku - 1e-12:
                # |B0 U C0| > 0.5! Use uniform B0+C0' or C0+B0'
                if wB0 <= 0.5 and wC0 > 1e-12:
                    v = (0.5 - wB0) / wC0 * eB0C0
                    q_min_plus_b0c0 = min(q_min_plus_b0c0, v)
                if wC0 <= 0.5 and wB0 > 1e-12:
                    v = (0.5 - wC0) / wB0 * eB0C0
                    q_min_plus_b0c0 = min(q_min_plus_b0c0, v)
                continue

            # Compute q(x) = c(u, x) / du on C[i]
            idx = np.where(C[i])[0]
            wx = w[idx]
            cx = (A[idx] @ (w * nu))
            dx = deg[idx]
            qx = np.clip(cx / du, 0.0, 1.0)
            S1 = float(np.sum(wx * qx))
            a_minus_k = W[i] - ku

            if W[i] - S1 >= ku - 1e-12 and W[i] - S1 > 1e-12:
                pY = (ku / (W[i] - S1)) * (1.0 - qx)
                pX = 1.0 - pY
            elif S1 > 1e-12:
                pX = (a_minus_k / S1) * qx
                pY = 1.0 - pX
            else:
                pY = np.full_like(qx, ku / W[i])
                pX = 1.0 - pY

            eY = float(np.sum(wx * pY * cx))
            eX = eB0C0 + float(np.sum(wx * pX * (dx - cx)))
            q_min_xy = min(q_min_xy, eY, eX)
            q_min_plus_b0c0 = min(q_min_plus_b0c0, eY, eX)
            hs = 0.5 * (eY + eX)
            q_half_sum = min(q_half_sum, hs)
            u_vals_sum += w[u] * hs
            u_w_sum += w[u]
        if u_w_sum > 0.99 * W[i]:
            q_avg_sum = min(q_avg_sum, u_vals_sum / u_w_sum)

    # 4. Also test UNSCALED linear combination: what about q_alt(x) = c(u,x) / max(d(u), d(x)) or d(x)?
    # Actually let's check q_min_xy combined with f1_avg and four_line!
    return {
        "f1_avg": f1_avg,
        "4L": four_line,
        "q_min": q_min_plus_b0c0,
        "q_hsum": q_half_sum,
        "q_avg": q_avg_sum,
        "f1a+q_min": min(f1_avg, q_min_plus_b0c0),
        "f1a+q_hsum": min(f1_avg, q_half_sum),
        "f1a+4L+q_min": min(f1_avg, four_line, q_min_plus_b0c0),
        "f1a+4L+q_avg": min(f1_avg, four_line, q_avg_sum),
    }

def complete_maximal(A, part, rng):
    n = len(part)
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if np.dot(A[i], A[j]) == 0:
            A[i, j] = A[j, i] = 1
    return A

def attack(key, sizes=(5,5,5), seeds=6, steps=1200, alpha_cap=0.40):
    na, nb, nc = sizes
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_val = -1.0
    best_st = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 211 + n * 13 + hash(key) % 991)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def get_sc(A, w):
            d = eval_q_bounds(A, w, part)
            v = d[key]
            C = [np.asarray(part) == c for c in range(3)]
            mc = max(float(np.sum(w[C[c]])) for c in range(3))
            md = float(np.max(A @ w))
            pen = max(0.0, mc - alpha_cap) + max(0.0, md - alpha_cap)
            return v - 0.5 * pen, v, max(mc, md)
        sc, v, p = get_sc(A, w)
        if p <= alpha_cap + 1e-3 and v > best_val:
            best_val = v; best_st = (A.copy(), w.copy())
        for step in range(steps):
            T = 0.0025 * (0.01 ** (step / steps))
            r = rng.random()
            if r < 0.4:
                non_edges = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
                if not non_edges: continue
                i, j = non_edges[rng.integers(len(non_edges))]
                A2 = A.copy(); A2[i, j] = A2[j, i] = 1
                common = np.where((A2[i] == 1) & (A2[j] == 1))[0]
                for k in common:
                    if rng.random() < 0.5: A2[i, k] = A2[k, i] = 0
                    else: A2[j, k] = A2[k, j] = 0
                A2 = complete_maximal(A2, part, rng)
                w2 = w
            else:
                A2 = A; w2 = w.copy()
                i, j = rng.choice(n, size=2, replace=False)
                delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.75 * step / steps)
                delta = max(-w2[i], min(w2[j], delta))
                w2[i] += delta; w2[j] -= delta
            sc2, v2, p2 = get_sc(A2, w2)
            if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                A, w, sc, v = A2, w2, sc2, v2
                if p2 <= alpha_cap + 1e-3 and v2 > best_val:
                    best_val = v2; best_st = (A2.copy(), w2.copy())
    bA, bw = best_st
    d = eval_q_bounds(bA, bw, part)
    ed = 0.5 * float(bw @ (bA @ bw))
    cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
    md = float(np.max(bA @ bw))
    print(f"Attack {key:14s} {sizes} cap={alpha_cap}: max={best_val:.6f} | e={ed:.5f} md={md:.3f} cls={np.round(cs,3)} | f1a={d['f1_avg']:.5f} 4L={d['4L']:.5f} q_min={d['q_min']:.5f} q_hsum={d['q_hsum']:.5f} q_avg={d['q_avg']:.5f}")

if __name__ == "__main__":
    # Sanity check Petersen & C5
    import itertools
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    from diagnose_F3 import color3
    p_col = color3(P)
    print("Petersen:", eval_q_bounds(P, np.ones(10)/10, p_col))
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    print("C5:      ", eval_q_bounds(C5, np.ones(5)/5, color3(C5)))

    for key in ["f1a+q_min", "f1a+q_hsum", "f1a+4L+q_min", "f1a+4L+q_avg"]:
        attack(key, (5,5,5), seeds=6, steps=1200, alpha_cap=0.40)
    for key in ["f1a+q_min", "f1a+4L+q_min", "f1a+4L+q_avg"]:
        attack(key, (6,6,6), seeds=5, steps=1000, alpha_cap=0.399)
