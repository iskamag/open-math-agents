import itertools
import numpy as np
from test_q_partition import complete_maximal
from check_edge_combo import eval_all_nosort
from diagnose_F3 import eval_detailed, andrasfai, color3

def eval_two_vertex_nbhd(A, w, part):
    r"""Test N(u) U N(u') for all u, u' in the same color class C_i (ZERO SORTING!).
    Note N(u) U N(u') lies inside C_j U C_k (bipartite!).
    - If |N(u) U N(u')| >= 0.5: trim uniformly from (B \cap N(u)\N(u')) or (C \cap ...) or all of N(u) U N(u')!
      Specifically, N(u) U N(u') = (N(u) cap N(u')) [isolated!] U (B_u \ B_u') U (B_u' \ B_u) U (C_u \ C_u') U (C_u' \ C_u)!
      Even simpler: N(u) U N(u') is bipartite with parts B' = (N(u) U N(u')) cap C_j and C' = (N(u) U N(u')) cap C_k;
      trimming uniformly from B' scales ALL edges by (|B'|-ex)/|B'|, or from B_u\B_u' scales only e(B_u\B_u', C_u'\C_u)!
    - If |N(u) U N(u')| < 0.5: extend uniformly from C_j \ B' or C_k \ C' or C_i!
    """
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]
    best = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        idx = np.where(C[i])[0]
        for a_idx in range(len(idx)):
            u = idx[a_idx]
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            for b_idx in range(a_idx + 1, len(idx)):
                v = idx[b_idx]
                if w[v] <= 1e-9: continue
                nv = A[v] > 0.5
                U = nu | nv
                wU = float(np.sum(w[U]))
                # Split U into 4 non-isolated parts + isolated I = nu & nv
                Bu = C[j] & nu & (~nv); Bv = C[j] & nv & (~nu)
                Cu = C[k] & nu & (~nv); Cv = C[k] & nv & (~nu)
                e1 = float((w * Bu) @ (A @ (w * Cv)))
                e2 = float((w * Bv) @ (A @ (w * Cu)))
                eU = e1 + e2
                if wU >= 0.5 - 1e-12:
                    ex = wU - 0.5
                    # Trim from Bu (scales e1)
                    wBu = float(np.sum(w[Bu])); wBv = float(np.sum(w[Bv]))
                    wCu = float(np.sum(w[Cu])); wCv = float(np.sum(w[Cv]))
                    if wBu >= ex and wBu > 1e-12: best = min(best, ((wBu - ex)/wBu)*e1 + e2)
                    if wCv >= ex and wCv > 1e-12: best = min(best, ((wCv - ex)/wCv)*e1 + e2)
                    if wBv >= ex and wBv > 1e-12: best = min(best, e1 + ((wBv - ex)/wBv)*e2)
                    if wCu >= ex and wCu > 1e-12: best = min(best, e1 + ((wCu - ex)/wCu)*e2)
                    # Trim from Bu U Bv (scales BOTH e1 and e2 proportionally!)
                    if wBu + wBv >= ex and wBu + wBv > 1e-12:
                        best = min(best, ((wBu + wBv - ex)/(wBu + wBv)) * eU)
                    if wCu + wCv >= ex and wCu + wCv > 1e-12:
                        best = min(best, ((wCu + wCv - ex)/(wCu + wCv)) * eU)
                    # Or delete ALL of Bu (if wBu <= ex) then trim from Bv, etc.
                    if wU - wBu - wBv >= 0.5 - 1e-12: best = 0.0
                    if wU - wCu - wCv >= 0.5 - 1e-12: best = 0.0
                    # Delete all of one of (Bu, Cv) if smaller than ex, then trim from (Bv, Cu)
                    for (w_a, e_a, w_b, e_b) in [(wBu, e1, wBv, e2), (wBu, e1, wCu, e2), (wCv, e1, wBv, e2), (wCv, e1, wCu, e2),
                                                 (wBv, e2, wBu, e1), (wBv, e2, wCv, e1), (wCu, e2, wBu, e1), (wCu, e2, wCv, e1)]:
                        if w_a < ex and w_a + w_b >= ex - 1e-12 and w_b > 1e-12:
                            best = min(best, ((w_b - (ex - w_a)) / w_b) * e_b)
                else:
                    rem = 0.5 - wU
                    # Extend uniformly from C_j \ U, C_k \ U, or C_i
                    Bj_rem = C[j] & (~U); Ck_rem = C[k] & (~U)
                    wBj = float(np.sum(w[Bj_rem])); wCk = float(np.sum(w[Ck_rem]))
                    if wBj >= rem - 1e-12 and wBj > 1e-12:
                        e_add = float((w * Bj_rem) @ (A @ (w * (C[k] & U))))
                        best = min(best, eU + (rem / wBj) * e_add)
                    if wCk >= rem - 1e-12 and wCk > 1e-12:
                        e_add = float((w * Ck_rem) @ (A @ (w * (C[j] & U))))
                        best = min(best, eU + (rem / wCk) * e_add)
                    if W[i] >= rem - 1e-12 and W[i] > 1e-12:
                        e_add = float((w * C[i]) @ (A @ (w * U)))
                        best = min(best, eU + (rem / W[i]) * e_add)
    return best

def count_3col_tf(N):
    """Count non-isomorphic 3-colored TF graphs on N vertices (fixing colors 0,1,2 AND mod S3)."""
    # Partition N into (a, b, c) with a+b+c = N
    # Canonicalize by brute-force permutations within each color class (fast for N <= 5!)
    total_fixed = 0
    total_s3 = 0
    for a in range(N + 1):
        for b in range(N - a + 1):
            c = N - a - b
            part = [0]*a + [1]*b + [2]*c
            cross = [(i, j) for i in range(N) for j in range(i+1, N) if part[i] != part[j]]
            seen = set()
            # permutations preserving color classes
            pA = list(itertools.permutations(range(0, a)))
            pB = list(itertools.permutations(range(a, a+b)))
            pC = list(itertools.permutations(range(a+b, N)))
            perms = [pa + pb + pc for pa in pA for pb in pB for pc in pC]
            for mask in range(1 << len(cross)):
                # build adj
                adj = [[0]*N for _ in range(N)]
                for idx_e, (i, j) in enumerate(cross):
                    if (mask >> idx_e) & 1:
                        adj[i][j] = adj[j][i] = 1
                # check TF
                tf = True
                for i in range(0, a):
                    for j in range(a, a+b):
                        if adj[i][j]:
                            for k in range(a+b, N):
                                if adj[i][k] and adj[j][k]:
                                    tf = False; break
                            if not tf: break
                    if not tf: break
                if not tf: continue
                # canonical bitstring
                best_code = None
                for p in perms:
                    code = 0
                    bit = 0
                    for i, j in cross:
                        if adj[p[i]][p[j]]:
                            code |= (1 << bit)
                        bit += 1
                    if best_code is None or code < best_code:
                        best_code = code
                seen.add(best_code)
            total_fixed += len(seen)
            if a >= b >= c:
                # approx S3 count (overcounts slightly when a=b or b=c)
                total_s3 += len(seen)
    return total_fixed, total_s3

if __name__ == "__main__":
    for N in [3, 4, 5]:
        tf_fix, tf_s3 = count_3col_tf(N)
        print(f"3-colored TF graphs on N={N} vertices: fixed-color={tf_fix}, ordered-(a>=b>=c)={tf_s3}")

    # Test two_vertex_nbhd on classic graphs and SA attack on min(ALL_NOSORT, two_vertex_nbhd)!
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    for name, G in [("C5", C5), ("Petersen", P), ("A_3", andrasfai(3)), ("A_4", andrasfai(4))]:
        n = len(G); w = np.ones(n)/n; part = color3(G)
        v2 = eval_two_vertex_nbhd(G, w, part)
        print(f"{name:8s}: two_vertex_nbhd={v2:.5f}")

    # Quick SA attack on min(ALL_NOSORT, two_vertex_nbhd) on (5,5,5)
    na, nb, nc = 5, 5, 5; n = 15; part = [0]*5+[1]*5+[2]*5
    best_v = -1.0; best_st = None
    for seed in range(5):
        rng = np.random.default_rng(seed * 1237 + 7)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def get_sc(A, w):
            v1, _ = eval_all_nosort(A, w, part)
            v2 = eval_two_vertex_nbhd(A, w, part)
            v = min(v1, v2)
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
    v1, det = eval_all_nosort(bA, bw, part)
    v2 = eval_two_vertex_nbhd(bA, bw, part)
    dd = eval_detailed(bA, bw, part)
    print(f"Attack ALL_NOSORT+2VNBHD (5,5,5): max={best_v:.6f} | v2={v2:.5f} det={ {k: round(val,5) for k,val in det.items()} } | F1+XY={dd['F1+XY']:.5f}")
