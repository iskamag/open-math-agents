import numpy as np
from opt_3col import exact_min_half_small, fast_min_half, max_indep_weight_small
from test_q_partition import complete_maximal
from diagnose_F3 import eval_detailed

def fast_d2_ub(A, w, rng):
    r"""Good upper bound on D_2(G) using exact color-cuts, V\N(v), single-vertex splits, and 2-opt local search."""
    n = len(w)
    A = A.astype(float)
    deg = A @ w
    e_tot = 0.5 * float(w @ deg)
    best = e_tot
    # V \ N(v)
    for v in range(n):
        if w[v] <= 1e-9: continue
        nu = A[v] > 0.5
        best = min(best, e_tot - float(np.sum((w * nu) * deg)))
    # Local 2-opt from 30 random starts
    for _ in range(30):
        s = rng.integers(0, 2, size=n).astype(float)
        for _ in range(25):
            g = A @ (w * (2.0 * s - 1.0))
            delta = (2.0 * s - 1.0) * g
            k = int(np.argmax(delta))
            if delta[k] <= 1e-12: break
            s[k] = 1.0 - s[k]
        ws = w * s; w1 = w * (1.0 - s)
        d2 = 0.5 * float(ws @ (A @ ws) + w1 @ (A @ w1))
        if d2 < best: best = d2
    return best

def print_graph_summary(label, A, w, part):
    n = len(w)
    # Filter active vertices (w > 1e-3)
    act = [i for i in range(n) if w[i] > 1e-3]
    A_act = A[np.ix_(act, act)]
    w_act = w[act]
    p_act = [part[i] for i in act]
    # Merge twins in same class
    groups = []
    used = [False]*len(act)
    for i in range(len(act)):
        if used[i]: continue
        grp = [i]
        used[i] = True
        for j in range(i+1, len(act)):
            if not used[j] and p_act[i] == p_act[j] and np.array_equal(A_act[i], A_act[j]):
                grp.append(j)
                used[j] = True
        groups.append(grp)
    m = len(groups)
    Am = np.zeros((m, m), dtype=int)
    wm = np.array([sum(w_act[j] for j in g) for g in groups])
    pm = [p_act[g[0]] for g in groups]
    for i in range(m):
        for j in range(m):
            Am[i, j] = A_act[groups[i][0], groups[j][0]]
    # Sort by class then weight desc
    order = sorted(range(m), key=lambda i: (pm[i], -wm[i]))
    Am = Am[np.ix_(order, order)]
    wm = wm[order]
    pm = [pm[i] for i in order]

    e_dens = 0.5 * float(wm @ (Am @ wm))
    deg = Am @ wm
    rng = np.random.default_rng(0)
    d2 = fast_d2_ub(Am, wm, rng)
    al = max_indep_weight_small(Am, wm) if m <= 16 else -1.0
    ex_min, ex_x = exact_min_half_small(Am, wm) if m <= 14 else fast_min_half(Am, wm, 80, rng)
    dd = eval_detailed(Am, wm, pm)
    cls = [sum(wm[i] for i in range(m) if pm[i] == c) for c in range(3)]
    print(f"\n=== {label} (reduced m={m} twin-classes) ===")
    print(f"exact_min={ex_min:.6f} | F1+Y+X={dd['F1+Y+X']:.6f} (F1={dd['F1']:.5f}, Y={dd['Y_u']:.5f}, X={dd['X_u']:.5f}, F2={dd['F2']:.5f})")
    print(f"e={e_dens:.5f}, alpha={al:.4f}, D2<={d2:.5f}, min_d={deg.min():.4f}, max_d={deg.max():.4f}, classes={np.round(cls,4)}")
    for i in range(m):
        nbrs = [j for j in range(m) if Am[i, j]]
        print(f"  v{i:2d} (C{pm[i]}, w={wm[i]:.4f}, d={deg[i]:.4f}, x*={ex_x[i]:.4f}): nbrs={nbrs}")

def search_H1_closest(sizes=(4,4,4), alpha_cap=0.39, d2_min=0.0296, target="exact", seeds=8, steps=1000):
    na, nb, nc = sizes
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_v = -1.0
    best_st = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 701 + n * 31 + int(alpha_cap*1000))
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def eval_fn(A, w):
            if target == "exact":
                v, _ = exact_min_half_small(A, w) if n <= 12 else fast_min_half(A, w, 25, rng)
            else:
                v = eval_detailed(A, w, part)["F1+Y+X"]
            C = [np.asarray(part) == c for c in range(3)]
            mc = max(float(np.sum(w[C[c]])) for c in range(3))
            deg = A @ w
            md = float(np.max(deg))
            mind = float(np.min(deg[w > 1e-4])) if np.any(w > 1e-4) else 0.0
            e_tot = 0.5 * float(w @ deg)
            pen = max(0.0, mc - alpha_cap) + max(0.0, md - alpha_cap) + max(0.0, e_tot - 0.199998)
            if d2_min > 0:
                d2 = fast_d2_ub(A, w, rng)
                pen += 2.0 * max(0.0, d2_min - d2)
                pen += max(0.0, mind - 1.0/3.0)
                feas = (mc <= alpha_cap + 1e-3 and md <= alpha_cap + 1e-3 and d2 >= d2_min - 5e-4 and mind <= 1.0/3.0 + 1e-3)
            else:
                feas = (mc <= alpha_cap + 1e-3 and md <= alpha_cap + 1e-3)
            return v - 0.6 * pen, v, feas
        sc, v, feas = eval_fn(A, w)
        if feas and v > best_v: best_v = v; best_st = (A.copy(), w.copy())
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
            sc2, v2, f2 = eval_fn(A2, w2)
            if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                A, w, sc, v = A2, w2, sc2, v2
                if f2 and v2 > best_v: best_v = v2; best_st = (A2.copy(), w2.copy())
    return best_v, best_st

if __name__ == "__main__":
    # 1. Hardest H1-feasible graph (exact min_half) on (4,4,4) with alpha <= 0.39, D2 >= 0.0296, min_d <= 1/3
    v, st = search_H1_closest((4,4,4), alpha_cap=0.39, d2_min=0.0296, target="exact", seeds=8, steps=900)
    if st: print_graph_summary("H1-feasible (4,4,4) exact max min_half", st[0], st[1], [0]*4+[1]*4+[2]*4)

    # 2. Hardest F1+Y+X graph on (5,5,5) with alpha <= 0.39, D2 >= 0.0296, min_d <= 1/3
    v, st = search_H1_closest((5,5,5), alpha_cap=0.39, d2_min=0.0296, target="F1+Y+X", seeds=6, steps=900)
    if st: print_graph_summary("H1-feasible (5,5,5) F1+Y+X max", st[0], st[1], [0]*5+[1]*5+[2]*5)

    # 3. Sweep alpha_cap for F1+Y+X unconstrained D2 on (4,4,4)
    for cap in [0.399, 0.38, 0.36, 0.34]:
        v, st = search_H1_closest((4,4,4), alpha_cap=cap, d2_min=0.0, target="F1+Y+X", seeds=6, steps=800)
        if st:
            A, w = st; part = [0]*4+[1]*4+[2]*4
            ex, _ = exact_min_half_small(A, w)
            al = max_indep_weight_small(A, w)
            ed = 0.5 * float(w @ (A @ w))
            print(f"Sweep cap={cap:.3f}: max(F1+Y+X)={v:.6f}, exact_min={ex:.6f}, true_alpha={al:.4f}, e={ed:.5f}")
