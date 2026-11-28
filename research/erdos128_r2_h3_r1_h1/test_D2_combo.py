import numpy as np
from test_q_partition import eval_q_bounds, complete_maximal
from diagnose_F3 import eval_detailed, andrasfai, color3

def eval_d2_single_vertex(A, w, part):
    """Upper bound on D_2(G) using ONLY elementary explicit bipartitions:
    1) (Ci U Cj, Ck) -> uncut = e(Ci, Cj)
    2) (V \ N(v), N(v)) -> uncut = e(V \ N(v))
    3) Single-vertex greedy split for u in Ci: e(B0, C0) + sum_{x in Ci} min(c(u,x), d(x)-c(u,x))
    4) Quadratic relaxation of (3): e(B0, C0) + sum_{x in Ci} 2*c(u,x)*(d(x)-c(u,x))/d(x)
    """
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    deg = A @ w
    e_tot = 0.5 * float(w @ deg)

    d2_color = 1e9
    d2_nv = 1e9
    d2_split = 1e9
    d2_split_quad = 1e9

    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        ejk = float((w * C[j]) @ (A @ (w * C[k])))
        d2_color = min(d2_color, ejk)
        idx = np.where(C[i])[0]
        wx = w[idx]; dx = deg[idx]
        for u in idx:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            # V \ N(u)
            e_vn = e_tot - float(np.sum((w * nu) * deg))
            d2_nv = min(d2_nv, e_vn)
            B0 = C[j] & (~nu); C0 = C[k] & (~nu)
            eB0C0 = float((w * B0) @ (A @ (w * C0)))
            cx = A[idx] @ (w * nu)
            val_s = eB0C0 + float(np.sum(wx * np.minimum(cx, dx - cx)))
            d2_split = min(d2_split, val_s)
            safe_dx = np.where(dx > 1e-12, dx, 1.0)
            val_q = eB0C0 + float(np.sum(wx * np.where(dx > 1e-12, 2.0 * cx * (dx - cx) / safe_dx, 0.0)))
            d2_split_quad = min(d2_split_quad, val_q)

    return {
        "d2_color": d2_color,
        "d2_nv": d2_nv,
        "d2_split": d2_split,
        "d2_quad": d2_split_quad,
        "d2_elem": min(d2_color, d2_nv, d2_split),
        "d2_elem_q": min(d2_color, d2_nv, d2_split_quad),
    }

def check_classic():
    import itertools
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    for name, G in [("C5", C5), ("Petersen", P), ("A_3", andrasfai(3)), ("A_4", andrasfai(4)), ("A_5", andrasfai(5))]:
        n = len(G); w = np.ones(n)/n; part = color3(G)
        d2 = eval_d2_single_vertex(G, w, part)
        dq = eval_q_bounds(G, w, part)
        dd = eval_detailed(G, w, part)
        print(f"{name:8s}: d2_elem={d2['d2_elem']:.5f} (col={d2['d2_color']:.5f} nv={d2['d2_nv']:.5f} spl={d2['d2_split']:.5f} quad={d2['d2_quad']:.5f}) | f1a={dq['f1_avg']:.5f} 4L={dq['4L']:.5f} F1s={dd['F1']:.5f} q_min={dq['q_min']:.5f}")

def attack_with_d2(target_mode, sizes=(5,5,5), seeds=8, steps=1200, alpha_cap=0.399, d2_min=0.0296, use_quad_d2=False):
    na, nb, nc = sizes
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_val = -1.0
    best_st = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 401 + n * 23 + hash(target_mode) % 997)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def get_sc(A, w):
            d2 = eval_d2_single_vertex(A, w, part)
            dq = eval_q_bounds(A, w, part)
            dd = eval_detailed(A, w, part)
            d2v = d2["d2_elem_q"] if use_quad_d2 else d2["d2_elem"]
            if target_mode == "f1a":
                v = dq["f1_avg"]
            elif target_mode == "f1a+4L":
                v = min(dq["f1_avg"], dq["4L"])
            elif target_mode == "f1a+4L+q":
                v = min(dq["f1_avg"], dq["4L"], dq["q_min"])
            elif target_mode == "f1s":
                v = dd["F1"]
            elif target_mode == "f1s+4L":
                v = min(dd["F1"], dq["4L"])
            elif target_mode == "max_d2":
                v = d2v
            C = [np.asarray(part) == k for k in range(3)]
            mc = max(float(np.sum(w[C[k]])) for k in range(3))
            md = float(np.max(A @ w))
            e_tot = 0.5 * float(w @ (A @ w))
            pen = max(0.0, mc - alpha_cap) + max(0.0, md - alpha_cap) + max(0.0, e_tot - 0.199998)
            if target_mode != "max_d2":
                pen += 2.0 * max(0.0, d2_min - d2v)
            feas = (mc <= alpha_cap + 1e-3 and md <= alpha_cap + 1e-3 and e_tot <= 0.2001 and (target_mode == "max_d2" or d2v >= d2_min - 5e-4))
            return v - 0.8 * pen, v, feas
        sc, v, feas = get_sc(A, w)
        if feas and v > best_val:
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
            sc2, v2, f2 = get_sc(A2, w2)
            if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                A, w, sc, v = A2, w2, sc2, v2
                if f2 and v2 > best_val:
                    best_val = v2; best_st = (A2.copy(), w2.copy())
    if best_st is None:
        print(f"Mode={target_mode:10s} (quad={use_quad_d2}): NO FEASIBLE GRAPH FOUND!")
        return
    bA, bw = best_st
    d2 = eval_d2_single_vertex(bA, bw, part)
    dq = eval_q_bounds(bA, bw, part)
    dd = eval_detailed(bA, bw, part)
    ed = 0.5 * float(bw @ (bA @ bw))
    cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
    md = float(np.max(bA @ bw))
    print(f"Mode={target_mode:10s} (q={int(use_quad_d2)}) {sizes}: max={best_val:.6f} | d2={d2['d2_elem']:.5f} (spl={d2['d2_split']:.5f} q={d2['d2_quad']:.5f}) | f1a={dq['f1_avg']:.5f} 4L={dq['4L']:.5f} F1s={dd['F1']:.5f} qm={dq['q_min']:.5f} | e={ed:.5f} md={md:.3f} cls={np.round(cs,3)}")

if __name__ == "__main__":
    check_classic()
    print("\n=== Attacking with D2_elem >= 0.0296, alpha_cap = 0.399 ===")
    for mode in ["f1a", "f1a+4L", "f1a+4L+q", "f1s", "f1s+4L"]:
        attack_with_d2(mode, (5,5,5), seeds=6, steps=1200, alpha_cap=0.399, d2_min=0.0296, use_quad_d2=False)
    print("\n=== Attacking with D2_quad >= 0.0296 (PURELY QUADRATIC, ZERO SORTING/MIN!) ===")
    for mode in ["f1a+4L", "f1a+4L+q"]:
        attack_with_d2(mode, (5,5,5), seeds=6, steps=1200, alpha_cap=0.399, d2_min=0.0296, use_quad_d2=True)
