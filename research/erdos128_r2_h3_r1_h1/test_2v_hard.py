import numpy as np
from test_q_partition import complete_maximal
from check_edge_combo import eval_all_nosort
from probe_doors import eval_two_vertex_nbhd
from diagnose_F3 import eval_detailed

def run_attack(mode, sizes, seeds=8, steps=1000, alpha_cap=0.40):
    na, nb, nc = sizes; n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_v = -1.0; best_st = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 1511 + n * 71 + hash(mode) % 997)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def get_sc(A, w):
            v1, det = eval_all_nosort(A, w, part)
            v2 = eval_two_vertex_nbhd(A, w, part)
            if mode == "2v_only":
                v = v2
            elif mode == "f1a+2v":
                v = min(det["f1a"], v2)
            elif mode == "f1a+edge+2v":
                v = min(det["f1a"], det["edge"], v2)
            elif mode == "all_nosort+2v":
                v = min(v1, v2)
            C = [np.asarray(part) == k for k in range(3)]
            mc = max(float(np.sum(w[C[k]])) for k in range(3))
            md = float(np.max(A @ w))
            pen = max(0.0, mc - alpha_cap) + max(0.0, md - alpha_cap)
            return v - 0.5 * pen, v, max(mc, md)
        sc, v, p = get_sc(A, w)
        if p <= alpha_cap + 1e-3 and v > best_v: best_v = v; best_st = (A.copy(), w.copy())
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
                if p2 <= alpha_cap + 1e-3 and v2 > best_v: best_v = v2; best_st = (A2.copy(), w2.copy())
    bA, bw = best_st
    v1, det = eval_all_nosort(bA, bw, part)
    v2 = eval_two_vertex_nbhd(bA, bw, part)
    dd = eval_detailed(bA, bw, part)
    ed = 0.5 * float(bw @ (bA @ bw))
    cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
    print(f"Mode={mode:14s} {sizes} cap={alpha_cap}: max={best_v:.6f} | v2={v2:.5f} edge={det['edge']:.5f} en={det['en']:.5f} qm={det['qm']:.5f} f1a={det['f1a']:.5f} | F1+XY={dd['F1+XY']:.5f} e={ed:.5f} cls={np.round(cs,3)}")

if __name__ == "__main__":
    for mode in ["2v_only", "f1a+2v", "f1a+edge+2v", "all_nosort+2v"]:
        run_attack(mode, (5,5,5), seeds=6, steps=900, alpha_cap=0.40)
    run_attack("all_nosort+2v", (6,6,6), seeds=6, steps=900, alpha_cap=0.40)
    run_attack("all_nosort+2v", (6,6,6), seeds=6, steps=900, alpha_cap=0.39)
