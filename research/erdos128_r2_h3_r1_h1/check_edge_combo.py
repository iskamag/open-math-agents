import numpy as np
from test_q_partition import eval_q_bounds, complete_maximal
from inspect_extremal import eval_nbhd_f1
from test_edge_split import eval_edge_split
from diagnose_F3 import eval_detailed
from opt_3col import exact_min_half_small

def eval_all_nosort(A, w, part):
    dq = eval_q_bounds(A, w, part)
    en, tn = eval_nbhd_f1(A, w, part)
    bh, bhs, bd2 = eval_edge_split(A, w, part)
    return min(dq["f1_avg"], dq["4L"], en, dq["q_min"], bh), {
        "f1a": dq["f1_avg"], "4L": dq["4L"], "en": en, "qm": dq["q_min"], "edge": bh
    }

if __name__ == "__main__":
    # 1. Adversarial attack on ALL ZERO-SORTING combined: min(f1_avg, 4L, exact_nbhd, q_min, edge_nosort)!
    for sizes in [(4,4,4), (5,5,5)]:
        na, nb, nc = sizes; n = na+nb+nc
        part = [0]*na + [1]*nb + [2]*nc
        best_v = -1.0; best_st = None
        for seed in range(6):
            rng = np.random.default_rng(seed * 907 + n * 53)
            A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
            w = np.ones(n) / n
            def get_sc(A, w):
                v, _ = eval_all_nosort(A, w, part)
                C = [np.asarray(part) == k for k in range(3)]
                mc = max(float(np.sum(w[C[k]])) for k in range(3))
                md = float(np.max(A @ w))
                pen = max(0.0, mc - 0.40) + max(0.0, md - 0.40)
                return v - 0.5 * pen, v, max(mc, md)
            sc, v, p = get_sc(A, w)
            if p <= 0.401 and v > best_v: best_v = v; best_st = (A.copy(), w.copy())
            for step in range(800):
                T = 0.0025 * (0.01 ** (step / 800))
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
                    delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.75 * step / 800)
                    delta = max(-w2[i], min(w2[j], delta))
                    w2[i] += delta; w2[j] -= delta
                sc2, v2, p2 = get_sc(A2, w2)
                if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                    A, w, sc, v = A2, w2, sc2, v2
                    if p2 <= 0.401 and v2 > best_v: best_v = v2; best_st = (A2.copy(), w2.copy())
        bA, bw = best_st
        v, det = eval_all_nosort(bA, bw, part)
        dd = eval_detailed(bA, bw, part)
        ed = 0.5 * float(bw @ (bA @ bw))
        cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
        print(f"ALL-NOSORT {sizes}: max={best_v:.6f} | det={ {k: round(val,5) for k,val in det.items()} } | F1+XY={dd['F1+XY']:.5f} e={ed:.5f} cls={np.round(cs,3)}")

    # 2. Check max exact min_half vs e_cap for 3-colorable TF graphs on (4,4,4) (with alpha <= 0.40)!
    print("\n=== Max exact min_half vs e_cap on (4,4,4) ===")
    for e_cap in [0.13, 0.14, 0.149, 0.155]:
        na, nb, nc = 4, 4, 4; n = 12; part = [0]*4+[1]*4+[2]*4
        best_v = -1.0
        for seed in range(5):
            rng = np.random.default_rng(seed * 1009 + int(e_cap*1000))
            A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
            w = np.ones(n) / n
            def get_sc2(A, w):
                v, _ = exact_min_half_small(A, w)
                ed = 0.5 * float(w @ (A @ w))
                pen = 2.0 * max(0.0, ed - e_cap)
                return v - pen, v, ed
            sc, v, ed = get_sc2(A, w)
            if ed <= e_cap + 1e-3 and v > best_v: best_v = v
            for step in range(700):
                T = 0.002 * (0.01 ** (step / 700))
                if rng.random() < 0.4:
                    # Allow BOTH edge addition AND edge deletion (since we want e <= e_cap!)
                    i, j = rng.choice(n, size=2, replace=False)
                    if part[i] == part[j]: continue
                    A2 = A.copy()
                    if A2[i, j] == 1:
                        A2[i, j] = A2[j, i] = 0
                    else:
                        if np.dot(A2[i], A2[j]) == 0:
                            A2[i, j] = A2[j, i] = 1
                        else: continue
                    w2 = w
                else:
                    A2 = A; w2 = w.copy()
                    i, j = rng.choice(n, size=2, replace=False)
                    delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.7 * step / 700)
                    delta = max(-w2[i], min(w2[j], delta))
                    w2[i] += delta; w2[j] -= delta
                sc2, v2, ed2 = get_sc2(A2, w2)
                if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                    A, w, sc, v = A2, w2, sc2, v2
                    if ed2 <= e_cap + 1e-3 and v2 > best_v: best_v = v2
        print(f"e <= {e_cap:.3f}: max exact min_half = {best_v:.6f}")
