import numpy as np
from test_q_partition import complete_maximal
from diagnose_F3 import eval_detailed, andrasfai, color3

def fractional_power_bound(weights, values, cap, rem, power=1):
    """Purely polynomial (NO SORTING!) upper bound on min_{0<=p<=w, sum p = rem} sum p_i * val_i,
    using p_i proportional to (cap - val_i)^power (clipped/linearly interpolated with w_i if needed)."""
    w = np.asarray(weights, dtype=float)
    v = np.asarray(values, dtype=float)
    W = float(np.sum(w))
    if rem <= 1e-14:
        return 0.0
    if W < rem - 1e-12:
        return 1e9
    # score s_i = ((cap - v_i) / cap)^power in [0, 1]
    if cap <= 1e-12:
        return (rem / W) * float(np.sum(w * v))
    s = np.clip((cap - v) / cap, 0.0, 1.0) ** power
    S = float(np.sum(w * s))
    if S >= rem - 1e-12 and S > 1e-12:
        p = w * (rem / S) * s
    elif W - S > 1e-12:
        # interpolate between s and 1: p_i = w_i * (s_i + t*(1 - s_i))
        t = (rem - S) / (W - S)
        p = w * (s + t * (1.0 - s))
    else:
        p = w * (rem / W)
    return float(np.sum(p * v))

def eval_poly_bounds(A, w, part, power=2):
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]
    deg = A @ w

    # 1. Polynomial F1 (using (W[i] - d_{Ci}(v))^power on Cj)
    f1_p = 1e9
    for i in range(3):
        for j in range(3):
            if i == j: continue
            if W[i] <= 0.5 and W[i] + W[j] >= 0.5:
                idx = np.where(C[j])[0]
                d_in = A[idx] @ (w * C[i])
                val = fractional_power_bound(w[idx], d_in, W[i], 0.5 - W[i], power=power)
                f1_p = min(f1_p, val)

    # 2. Polynomial Y_u and X_u (using (du - c(u,x))^power for Y_u and c(u,x)^power for X_u)
    xy_p = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        idx = np.where(C[i])[0]
        wx = w[idx]; dx = deg[idx]
        for u in idx:
            if w[u] <= 1e-9: continue
            du = float(deg[u])
            if du <= 1e-12 or du >= 0.5 - 1e-12: continue
            nu = A[u] > 0.5
            B0 = C[j] & (~nu); C0 = C[k] & (~nu)
            eB0C0 = float((w * B0) @ (A @ (w * C0)))
            ku = 0.5 - du
            if W[i] >= ku - 1e-12:
                cx = A[idx] @ (w * nu)
                # Y_u: minimize sum p_x c_x, cap = du
                vy = fractional_power_bound(wx, cx, du, ku, power=power)
                # X_u: minimize sum p_x (dx - cx), cap = max(dx) or 0.5? Actually dx - cx <= du? No, <= max(dx) <= 0.4!
                # Better: weight by (cx / du)^power! That corresponds to cap=du with values (du - cx), wait:
                # just use cap = 0.4 on (dx - cx), OR use 1 - s where s = (cx/du)^power!
                s = np.clip(cx / du, 0.0, 1.0) ** power
                S = float(np.sum(wx * s))
                remX = W[i] - ku
                if S >= remX - 1e-12 and S > 1e-12:
                    pX = wx * (remX / S) * s
                elif W[i] - S > 1e-12:
                    t = (remX - S) / (W[i] - S)
                    pX = wx * (s + t * (1.0 - s))
                else:
                    pX = wx * (remX / W[i])
                vx = eB0C0 + float(np.sum(pX * (dx - cx)))
                xy_p = min(xy_p, vy, vx)
    return min(f1_p, xy_p), f1_p, xy_p

if __name__ == "__main__":
    import itertools
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    for name, G in [("C5", C5), ("Petersen", P), ("A_3", andrasfai(3)), ("A_4", andrasfai(4)), ("A_5", andrasfai(5))]:
        n = len(G); w = np.ones(n)/n; part = color3(G)
        p1 = eval_poly_bounds(G, w, part, power=1)
        p2 = eval_poly_bounds(G, w, part, power=2)
        p3 = eval_poly_bounds(G, w, part, power=3)
        print(f"{name:8s}: pow1={p1[0]:.5f} (f1={p1[1]:.5f}, xy={p1[2]:.5f}) | pow2={p2[0]:.5f} (f1={p2[1]:.5f}, xy={p2[2]:.5f}) | pow3={p3[0]:.5f}")

    # Adversarial SA on pow1, pow2, pow3 (ALL ZERO-SORTING POLYNOMIAL BOUNDS!)
    for pw in [1, 2, 3]:
        na, nb, nc = 5, 5, 5; n = 15
        part = [0]*na + [1]*nb + [2]*nc
        best_v = -1.0; best_st = None
        for seed in range(6):
            rng = np.random.default_rng(seed * 601 + pw * 37)
            A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
            w = np.ones(n) / n
            def get_sc(A, w):
                v, f1p, xyp = eval_poly_bounds(A, w, part, power=pw)
                C = [np.asarray(part) == k for k in range(3)]
                mc = max(float(np.sum(w[C[k]])) for k in range(3))
                md = float(np.max(A @ w))
                pen = max(0.0, mc - 0.40) + max(0.0, md - 0.40)
                return v - 0.5 * pen, v, max(mc, md)
            sc, v, p = get_sc(A, w)
            if p <= 0.401 and v > best_v: best_v = v; best_st = (A.copy(), w.copy())
            for step in range(900):
                T = 0.0025 * (0.01 ** (step / 900))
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
                    delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.75 * step / 900)
                    delta = max(-w2[i], min(w2[j], delta))
                    w2[i] += delta; w2[j] -= delta
                sc2, v2, p2 = get_sc(A2, w2)
                if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                    A, w, sc, v = A2, w2, sc2, v2
                    if p2 <= 0.401 and v2 > best_v: best_v = v2; best_st = (A2.copy(), w2.copy())
        bA, bw = best_st
        v, f1p, xyp = eval_poly_bounds(bA, bw, part, power=pw)
        dd = eval_detailed(bA, bw, part)
        ed = 0.5 * float(bw @ (bA @ bw))
        cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
        print(f"Attack pow={pw} (5,5,5): max={best_v:.6f} (f1={f1p:.5f}, xy={xyp:.5f}) | sorted F1+Y+X={dd['F1+Y+X']:.5f} | e={ed:.5f} cls={np.round(cs,3)}")
