import numpy as np
from test_q_partition import eval_q_bounds, complete_maximal
from diagnose_F3 import eval_detailed

def eval_combo(A, w, part):
    dq = eval_q_bounds(A, w, part)
    dd = eval_detailed(A, w, part)
    return {
        "F1_avg+q": min(dq["f1_avg"], dq["q_min"]),
        "F1_sort+q": min(dd["F1"], dq["q_min"]),
        "F1_avg+XY_sort": min(dq["f1_avg"], dd["Y_u"], dd["X_u"], dd["B0C0"]),
        "F1_sort+XY_sort": dd["F1+XY"],
        "F1_sort+Y+X": dd["F1+Y+X"],
        "details": (dq, dd),
    }

def attack(key, sizes=(5,5,5), seeds=6, steps=1000, alpha_cap=0.40):
    na, nb, nc = sizes
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_val = -1.0
    best_st = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 313 + n * 19 + hash(key) % 997)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def get_sc(A, w):
            c = eval_combo(A, w, part)
            v = c[key]
            C = [np.asarray(part) == k for k in range(3)]
            mc = max(float(np.sum(w[C[k]])) for k in range(3))
            md = float(np.max(A @ w))
            pen = max(0.0, mc - alpha_cap) + max(0.0, md - alpha_cap)
            return v - 0.5 * pen, v, max(mc, md)
        sc, v, p = get_sc(A, w)
        if p <= alpha_cap + 1e-3 and v > best_val:
            best_val = v; best_st = (A.copy(), w.copy())
        for step in range(steps):
            T = 0.0025 * (0.01 ** (step / steps))
            if rng.random() < 0.4:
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
    c = eval_combo(bA, bw, part)
    dq, dd = c["details"]
    ed = 0.5 * float(bw @ (bA @ bw))
    cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
    # Compute D2 (max-cut deficit) on bA, bw (exact for n<=15 via bitmask)
    masks = np.arange(1 << (n - 1))
    # quick exact D2 for n=15 -> 16384 masks
    best_d2 = 1e9
    for b in range(1 << (n - 1)):
        s = np.array([(b >> i) & 1 for i in range(n - 1)] + [0], dtype=float)
        # uncut = 0.5 * (w*s)^T A (w*s) + 0.5 * (w*(1-s))^T A (w*(1-s))
        # wait: faster via vectorized? Let's skip loop if n > 12, do random + local 2-opt for D2
        break
    # Fast local-search upper bound on D2
    rng2 = np.random.default_rng(0)
    best_d2 = 1e9
    for _ in range(40):
        s = rng2.integers(0, 2, size=n).astype(float)
        for _ in range(30):
            ws = bw * s; w1 = bw * (1 - s)
            # flip vertex i?
            g = bA @ (bw * (2 * s - 1))
            # gain in cut from flipping s_i: if s_i=1, flip reduces uncut if g_i > 0
            delta = (2 * s - 1) * g
            k = int(np.argmax(delta))
            if delta[k] <= 1e-12: break
            s[k] = 1.0 - s[k]
        ws = bw * s; w1 = bw * (1 - s)
        d2 = 0.5 * float(ws @ (bA @ ws) + w1 @ (bA @ w1))
        if d2 < best_d2: best_d2 = d2

    print(f"Key={key:16s}: max={best_val:.6f} | F1a+q={c['F1_avg+q']:.5f} F1s+q={c['F1_sort+q']:.5f} F1a+XYs={c['F1_avg+XY_sort']:.5f} F1s+XYs={c['F1_sort+XY_sort']:.5f} | e={ed:.5f} D2<={best_d2:.5f} cls={np.round(cs,3)}")
    return bA, bw

if __name__ == "__main__":
    for key in ["F1_avg+q", "F1_sort+q", "F1_avg+XY_sort", "F1_sort+XY_sort"]:
        attack(key, (5,5,5), seeds=5, steps=900, alpha_cap=0.40)
