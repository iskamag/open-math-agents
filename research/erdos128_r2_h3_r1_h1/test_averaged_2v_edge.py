import itertools
import numpy as np
from test_q_partition import complete_maximal
from diagnose_F3 import andrasfai, color3

def eval_averaged_edge_2v(A, w, part):
    """Test EXPECTATIONS (averages, NOT min over u,v!) of:
    1) F1_avg: min over the 6 ordered color pairs (i, j) of (0.5 - Wi)/Wj * e(Ci, Cj)
    2) avg_edge[k]: for each color pair (i,j) with third color k, weighted average over ALL edges uv in E(Ci, Cj)
       of the best uniform 0.5-subset from (S1(uv), S2(uv)) (and also SEPARATELY a SINGLE-rule version!)
    3) avg_2v[i]: for each color class Ci, weighted average over ALL pairs (u, u') in Ci x Ci (both with and without u=u'!)
       of the uniform 0.5-subset from N(u) U N(u')!
    """
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]

    f1_avg = 1e9
    for i in range(3):
        for j in range(3):
            if i == j: continue
            if W[i] <= 0.5 and W[i] + W[j] >= 0.5 and W[j] > 1e-12:
                eij = float((w * C[i]) @ (A @ (w * C[j])))
                f1_avg = min(f1_avg, (0.5 - W[i]) / W[j] * eij)

    # 2) Average over edges uv in E(Ci, Cj)
    avg_edge_all = 0.0; w_edge_all = 0.0
    avg_edge_by_pair = []
    # Also single-rule edge: when |S1|<=0.5 and |S2|<=0.5, take 0.5*(v1+v2) splitting C0 uniformly;
    # when |S1|>0.5, shrink B0 uniformly; when |S2|>0.5, shrink A0 uniformly!
    avg_edge_single_all = 0.0
    for k in range(3):
        i, j = [c for c in range(3) if c != k]
        idx_i = np.where(C[i])[0]; idx_j = np.where(C[j])[0]
        num = 0.0; den = 0.0; num_s = 0.0
        for u in idx_i:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            B1 = C[j] & nu; B0 = C[j] & (~nu)
            Cu = C[k] & nu
            for v in idx_j:
                if w[v] <= 1e-9 or A[u, v] < 0.5: continue
                nv = A[v] > 0.5
                A1 = C[i] & nv; A0 = C[i] & (~nv)
                Cv = C[k] & nv
                C0 = C[k] & (~nu) & (~nv)
                wA1 = float(np.sum(w[A1])); wA0 = W[i] - wA1
                wB1 = float(np.sum(w[B1])); wB0 = W[j] - wB1
                wCu = float(np.sum(w[Cu])); wCv = float(np.sum(w[Cv]))
                wC0 = W[k] - wCu - wCv
                wS1 = wA1 + wB0 + wCv; wS2 = wA0 + wB1 + wCu
                eA1B0 = float((w * A1) @ (A @ (w * B0)))
                eB0Cv = float((w * B0) @ (A @ (w * Cv)))
                eA0B1 = float((w * A0) @ (A @ (w * B1)))
                eA0Cu = float((w * A0) @ (A @ (w * Cu)))
                eS1 = eA1B0 + eB0Cv; eS2 = eA0B1 + eA0Cu

                best_uv = 1e9
                single_uv = 1e9
                if wS1 <= 0.5 + 1e-12 and wS2 <= 0.5 + 1e-12:
                    if wC0 > 1e-12:
                        p1 = (0.5 - wS1) / wC0; p2 = (0.5 - wS2) / wC0
                        eC0_S1 = float((w * C0) @ (A @ (w * (A1 | B0))))
                        eC0_S2 = float((w * C0) @ (A @ (w * (A0 | B1))))
                        v1 = eS1 + p1 * eC0_S1; v2 = eS2 + p2 * eC0_S2
                    else:
                        v1, v2 = eS1, eS2
                    best_uv = min(best_uv, v1, v2)
                    single_uv = 0.5 * (v1 + v2)
                if wS1 >= 0.5 - 1e-12:
                    ex = wS1 - 0.5
                    if wB0 >= ex and wB0 > 1e-12:
                        val = ((wB0 - ex) / wB0) * eS1
                        best_uv = min(best_uv, val)
                        single_uv = min(single_uv, val)
                    else:
                        best_uv = 0.0; single_uv = 0.0
                    if wA1 >= ex and wA1 > 1e-12: best_uv = min(best_uv, ((wA1 - ex)/wA1)*eA1B0 + eB0Cv)
                    if wCv >= ex and wCv > 1e-12: best_uv = min(best_uv, eA1B0 + ((wCv - ex)/wCv)*eB0Cv)
                if wS2 >= 0.5 - 1e-12:
                    ex = wS2 - 0.5
                    if wA0 >= ex and wA0 > 1e-12:
                        val = ((wA0 - ex) / wA0) * eS2
                        best_uv = min(best_uv, val)
                        single_uv = min(single_uv, val)
                    else:
                        best_uv = 0.0; single_uv = 0.0
                    if wB1 >= ex and wB1 > 1e-12: best_uv = min(best_uv, ((wB1 - ex)/wB1)*eA0B1 + eA0Cu)
                    if wCu >= ex and wCu > 1e-12: best_uv = min(best_uv, eA0B1 + ((wCu - ex)/wCu)*eA0Cu)
                if wS2 <= 0.5 + 1e-12:
                    rem = 0.5 - wS2
                    if wA1 >= rem - 1e-12 and wA1 > 1e-12:
                        best_uv = min(best_uv, eS2 + (rem/wA1)*float((w*A1)@(A@(w*(B1|Cu)))))
                if wS1 <= 0.5 + 1e-12:
                    rem = 0.5 - wS1
                    if wB1 >= rem - 1e-12 and wB1 > 1e-12:
                        best_uv = min(best_uv, eS1 + (rem/wB1)*float((w*B1)@(A@(w*(A1|Cv)))))

                wt = w[u] * w[v]
                num += wt * best_uv; num_s += wt * single_uv; den += wt
        if den > 1e-12:
            avg_edge_by_pair.append(num / den)
            avg_edge_all += num; avg_edge_single_all += num_s; w_edge_all += den

    avg_edge_minpair = min(avg_edge_by_pair) if avg_edge_by_pair else 1e9
    avg_edge_tot = avg_edge_all / w_edge_all if w_edge_all > 1e-12 else 1e9
    avg_edge_single = avg_edge_single_all / w_edge_all if w_edge_all > 1e-12 else 1e9

    # 3) Average over same-color pairs (u, v) in Ci x Ci (including u=v, which is pure graphon integral!)
    avg_2v_by_class = []
    avg_2v_single_by_class = []
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        idx = np.where(C[i])[0]
        num = 0.0; num_s = 0.0; den = 0.0
        for u in idx:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            for v in idx:
                if w[v] <= 1e-9: continue
                nv = A[v] > 0.5
                U = nu | nv
                wU = float(np.sum(w[U]))
                Bu = C[j] & nu & (~nv); Bv = C[j] & nv & (~nu)
                Cu = C[k] & nu & (~nv); Cv = C[k] & nv & (~nu)
                e1 = float((w * Bu) @ (A @ (w * Cv)))
                e2 = float((w * Bv) @ (A @ (w * Cu)))
                eU = e1 + e2
                best_uv = 1e9; single_uv = 1e9
                if wU >= 0.5 - 1e-12:
                    ex = wU - 0.5
                    wBu = float(np.sum(w[Bu])); wBv = float(np.sum(w[Bv]))
                    wCu = float(np.sum(w[Cu])); wCv = float(np.sum(w[Cv]))
                    # Single rule: shrink B' = Bu U Bv or C' = Cu U Cv uniformly!
                    s_opts = []
                    if wBu + wBv >= ex and wBu + wBv > 1e-12: s_opts.append(((wBu + wBv - ex)/(wBu + wBv)) * eU)
                    else: s_opts.append(0.0)
                    if wCu + wCv >= ex and wCu + wCv > 1e-12: s_opts.append(((wCu + wCv - ex)/(wCu + wCv)) * eU)
                    else: s_opts.append(0.0)
                    single_uv = min(s_opts)
                    best_uv = single_uv
                    if wBu >= ex and wBu > 1e-12: best_uv = min(best_uv, ((wBu - ex)/wBu)*e1 + e2)
                    if wCv >= ex and wCv > 1e-12: best_uv = min(best_uv, ((wCv - ex)/wCv)*e1 + e2)
                    if wBv >= ex and wBv > 1e-12: best_uv = min(best_uv, e1 + ((wBv - ex)/wBv)*e2)
                    if wCu >= ex and wCu > 1e-12: best_uv = min(best_uv, e1 + ((wCu - ex)/wCu)*e2)
                else:
                    rem = 0.5 - wU
                    Bj_rem = C[j] & (~U); Ck_rem = C[k] & (~U)
                    wBj = float(np.sum(w[Bj_rem])); wCk = float(np.sum(w[Ck_rem]))
                    if wBj >= rem - 1e-12 and wBj > 1e-12:
                        val = eU + (rem / wBj) * float((w * Bj_rem) @ (A @ (w * (C[k] & U))))
                        best_uv = min(best_uv, val); single_uv = min(single_uv, val)
                    if wCk >= rem - 1e-12 and wCk > 1e-12:
                        val = eU + (rem / wCk) * float((w * Ck_rem) @ (A @ (w * (C[j] & U))))
                        best_uv = min(best_uv, val); single_uv = min(single_uv, val)
                    if W[i] >= rem - 1e-12 and W[i] > 1e-12:
                        val = eU + (rem / W[i]) * float((w * C[i]) @ (A @ (w * U)))
                        best_uv = min(best_uv, val)
                wt = w[u] * w[v]
                num += wt * best_uv; num_s += wt * single_uv; den += wt
        if den > 1e-12:
            avg_2v_by_class.append(num / den)
            avg_2v_single_by_class.append(num_s / den)

    avg_2v_mincls = min(avg_2v_by_class) if avg_2v_by_class else 1e9
    avg_2v_single = min(avg_2v_single_by_class) if avg_2v_single_by_class else 1e9
    return {
        "f1a": f1_avg,
        "avg_edge_pair": avg_edge_minpair,
        "avg_edge_tot": avg_edge_tot,
        "avg_edge_single": avg_edge_single,
        "avg_2v_cls": avg_2v_mincls,
        "avg_2v_single": avg_2v_single,
        "combo_avg": min(f1_avg, avg_edge_minpair, avg_2v_mincls),
        "combo_single": min(f1_avg, avg_edge_single, avg_2v_single),
    }

if __name__ == "__main__":
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    for name, G in [("C5", C5), ("Petersen", P), ("A_3", andrasfai(3)), ("A_4", andrasfai(4)), ("A_5", andrasfai(5))]:
        n = len(G); w = np.ones(n)/n; part = color3(G)
        d = eval_averaged_edge_2v(G, w, part)
        print(f"{name:8s}: combo_avg={d['combo_avg']:.5f} combo_single={d['combo_single']:.5f} | f1a={d['f1a']:.5f} edge_p={d['avg_edge_pair']:.5f} edge_s={d['avg_edge_single']:.5f} 2v_c={d['avg_2v_cls']:.5f} 2v_s={d['avg_2v_single']:.5f}")

    # Adversarial SA on combo_avg and combo_single!
    for key in ["combo_avg", "combo_single"]:
        na, nb, nc = 5, 5, 5; n = 15; part = [0]*5+[1]*5+[2]*5
        best_v = -1.0; best_st = None
        for seed in range(6):
            rng = np.random.default_rng(seed * 1709 + hash(key) % 997)
            A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
            w = np.ones(n) / n
            def get_sc(A, w):
                d = eval_averaged_edge_2v(A, w, part)
                v = d[key]
                C = [np.asarray(part) == k for k in range(3)]
                mc = max(float(np.sum(w[C[k]])) for k in range(3))
                md = float(np.max(A @ w))
                pen = max(0.0, mc - 0.40) + max(0.0, md - 0.40)
                return v - 0.5 * pen, v, max(mc, md)
            sc, v, p = get_sc(A, w)
            if p <= 0.401 and v > best_v: best_v = v; best_st = (A.copy(), w.copy())
            for step in range(700):
                T = 0.0025 * (0.01 ** (step / 700))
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
                    delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.75 * step / 700)
                    delta = max(-w2[i], min(w2[j], delta))
                    w2[i] += delta; w2[j] -= delta
                sc2, v2, p2 = get_sc(A2, w2)
                if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                    A, w, sc, v = A2, w2, sc2, v2
                    if p2 <= 0.401 and v2 > best_v: best_v = v2; best_st = (A2.copy(), w2.copy())
        bA, bw = best_st
        d = eval_averaged_edge_2v(bA, bw, part)
        ed = 0.5 * float(bw @ (bA @ bw))
        cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
        print(f"Attack {key:12s} (5,5,5): max={best_v:.6f} | f1a={d['f1a']:.5f} edge_p={d['avg_edge_pair']:.5f} edge_s={d['avg_edge_single']:.5f} 2v_c={d['avg_2v_cls']:.5f} 2v_s={d['avg_2v_single']:.5f} | e={ed:.5f} cls={np.round(cs,3)}")
