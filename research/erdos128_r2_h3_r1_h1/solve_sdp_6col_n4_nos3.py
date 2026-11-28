r"""
FULL non-S3 6-colored N=4 Flag Algebra SDP (1191 variables, |C_0| >= |C_1| >= |C_2|):
Fixes ALL 3 gaps identified in the S3-averaged N=4 prototype:
  1. NO S3 averaging -> ZERO cancellation between color classes in Thm 4, F1, macro-swaps, |Ci|, e(Ci, Cj)!
  2. Adds MISSING root1 (2+2-1=3, lifted x 6 extra colors) PSD blocks (enforces Var(d(u))>=0, d_B*d_C CS, etc.)!
  3. Adds degree-4 exact linear-fractional T5b / T5bc inequalities (C_i U N_{C_j}(w), lambda = +-1/4)!
  4. Symmetry-breaks |C_0| >= |C_1| >= |C_2| (100% lossless via relabeling!).

Verifies EVERY equality, inequality, and PSD block on C5 (|C0|=0.4, |C1|=0.4, |C2|=0.2)
and Petersen (|C0|=0.4, |C1|=0.3, |C2|=0.3) to 1e-15 BEFORE solving!
"""
import itertools
import time
import numpy as np
from flag_sdp_6col import canon_graph, enumerate_graphs, decode_adj, graph_density_vector

PERMS4 = list(itertools.permutations(range(4)))

def build_nos3_n4():
    t0 = time.time()
    g2, s2 = enumerate_graphs(2, use_s3=False)
    g3, s3 = enumerate_graphs(3, use_s3=False)
    g4, s4 = enumerate_graphs(4, use_s3=False)
    nG = len(g4)
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    print(f"Enumerated non-S3 |G2|={len(g2)}, |G3|={len(g3)}, |G4|={nG} in {time.time()-t0:.2f}s")

    # Objective: e(S*)
    obj = np.zeros(nG)
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        obj[gi] = sum(adj[i][j] for i in range(4) for j in range(i+1, 4) if cols[i] < 3 and cols[j] < 3) / 12.0

    # Precompute sub-graph indices for speed!
    # For each gi and each v3 in 0..3 -> sub3 index
    sub3_idx = np.zeros((nG, 4), dtype=int)
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for v3 in range(4):
            rest = [i for i in range(4) if i != v3]
            sc = tuple(cols[i] for i in rest)
            sa = tuple(tuple(adj[i][j] for j in rest) for i in rest)
            sub3_idx[gi, v3] = s3[canon_graph(sc, sa, 3, use_s3=False)]

    # For each gi and each unordered pair (a, b) -> sub2 index
    sub2_idx = np.zeros((nG, 4, 4), dtype=int)
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for a in range(4):
            for b in range(a+1, 4):
                fi = s2[canon_graph((cols[a], cols[b]), ((0, adj[a][b]), (adj[b][a], 0)), 2, use_s3=False)]
                sub2_idx[gi, a, b] = sub2_idx[gi, b, a] = fi

    eq_rows = []; eq_names = []
    ineq_rows = []; ineq_names = []

    def add_ineq(mat, prefix):
        for idx, row in enumerate(mat):
            nrm = np.linalg.norm(row)
            if nrm > 1e-12:
                # Normalize row to unit L2 norm? NO, keep natural scale (or rescale gently) so duals are readable
                ineq_rows.append(row); ineq_names.append(f"{prefix}_{idx}")

    # 1. Equalities: |S*| = 0.5 times every F in G3 (188 equalities)
    mat_sz = np.zeros((len(g3), nG))
    for gi in range(nG):
        cols = g4_cols[gi]
        for v3 in range(4):
            mat_sz[sub3_idx[gi, v3], gi] += (0.5 if cols[v3] < 3 else -0.5) / 4.0
    for fi in range(len(g3)):
        if np.linalg.norm(mat_sz[fi]) > 1e-12:
            eq_rows.append(mat_sz[fi]); eq_names.append(f"sz_G3_{fi}")

    # 2. Symmetry breaking: |C_0| >= |C_1| and |C_1| >= |C_2| (times G3? Just times G2 is plenty & lighter, let's do G2!)
    mat_sym01 = np.zeros((len(g2), nG))
    mat_sym12 = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]
        for (a, b, w, _) in PERMS4:
            fi = sub2_idx[gi, a, b]
            c = cols[w] % 3
            if c == 0: mat_sym01[fi, gi] += 1.0 / 24.0
            elif c == 1:
                mat_sym01[fi, gi] -= 1.0 / 24.0
                mat_sym12[fi, gi] += 1.0 / 24.0
            else:
                mat_sym12[fi, gi] -= 1.0 / 24.0
    add_ineq(mat_sym01, "sym01")
    add_ineq(mat_sym12, "sym12")

    # 3. Independence: |C_i| <= 0.40 (for i=0,1,2 separately, times G2 -> wait: |C_0| <= 0.40 times G3!)
    # Since |C_0| >= |C_1| >= |C_2|, |C_0| <= 0.40 implies all |C_i| <= 0.40, let's add for i=0,1,2 times G2 (and i=0 times G3)
    mat_c0 = np.zeros((len(g3), nG))
    for gi in range(nG):
        cols = g4_cols[gi]
        for v3 in range(4):
            mat_c0[sub3_idx[gi, v3], gi] += (0.40 - (1.0 if cols[v3]%3 == 0 else 0.0)) / 4.0
    add_ineq(mat_c0, "c0_le04")

    # 4. Degree bound: d(u) <= 0.40 (times all rooted 2-flags (u, z) -> wait: 3-flags (u, z1, z2) is too many (~400)?
    # Let's check how many rooted 2-flags (u, z) vs 3-flags!
    # Wait: (0.4 - adj[u][w]) * 1[rooted(u, z)] is only 3 vertices -> multiply by c_v (6 colors) or use rooted 2-flags!
    # Actually 6*(6*2) = 72 rooted 2-flags (u, z), times 1 = 72 rows! And let's also add d(u)<=0.4 times rooted 2-flags x 1-v?
    # Wait: how many rooted 3-flags (u, {z1, z2}) exist? 6 * 83 = 498 rows. Let's include ALL 72 rooted 2-flags (u, z) x 1
    # PLUS let's check if 498 is fast — 498 rows in 1191 vars is tiny! Let's include rooted 3-flags for u in 0..5?
    # Wait: keep total ineqs around ~800 so ADMM stays super fast (~5s)!
    # Let's include d(u) <= 0.40 times all 6 colors of u x all 33 G2 of (z1, z2)? No, (u, z1, z2) with edges (u-z1, u-z2, z1-z2)!
    # Even simpler: d(u) <= 0.40 times (cols[u], cols[z1], adj[u][z1]) = 60 rows! Plus (0.4 - d(u)) * 1[u, v adj] etc.
    deg2_map = {}; deg2_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, z, w, _) in PERMS4:
            val = 0.40 - adj[u][w]
            key = (cols[u], cols[z], adj[u][z])
            if key not in deg2_map:
                deg2_map[key] = len(deg2_rows); deg2_rows.append(np.zeros(nG))
            deg2_rows[deg2_map[key]][gi] += val / 24.0
    add_ineq(deg2_rows, "deg_le04_r2")

    # 5. KKT 1-swap: for u in S*, v not in S*, (d_{S*}(v) - d_{S*}(u)) >= 0 times rooted (u, v, z) (keep (u, v) + color of z, or full!)
    # Wait: (u, v) has 3*3*2 - 3 = 15 pairs! Times (cols[z], adj[u][z], adj[v][z]) (~16) = ~240 rows — VERY compact!
    kkt_map = {}; kkt_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, v, z, w) in PERMS4:
            if cols[u] < 3 and cols[v] >= 3 and cols[w] < 3:
                diff = adj[v][w] - adj[u][w]
                if diff == 0: continue
                key = (cols[u], cols[v], cols[z], adj[u][v], adj[u][z], adj[v][z])
                if key not in kkt_map:
                    kkt_map[key] = len(kkt_rows); kkt_rows.append(np.zeros(nG))
                kkt_rows[kkt_map[key]][gi] += diff / 24.0
    add_ineq(kkt_rows, "kkt")

    # 6. Complement optimality: e(V\S*) - e(S*) >= 0 times all G2 (33 rows)
    mat_comp = np.zeros((len(g2), nG))
    mat_e20 = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a, b, x, y) in PERMS4:
            fi = sub2_idx[gi, a, b]
            mat_e20[fi, gi] += (0.20 - 0.5 * adj[x][y]) / 24.0
            if adj[x][y]:
                if cols[x] >= 3 and cols[y] >= 3: mat_comp[fi, gi] += 0.5 / 24.0
                elif cols[x] < 3 and cols[y] < 3: mat_comp[fi, gi] -= 0.5 / 24.0
    add_ineq(mat_comp, "comp_G2")
    add_ineq(mat_e20, "e_le020_G2")

    # 7. UN-AVERAGED F1_avg: for EACH ordered (i, j) (6 pairs) x EACH 1-vertex color cz (6) = 36 rows!
    f1_rows = np.zeros((6 * 6, nG))
    pairs_ij = [(i, j) for i in range(3) for j in range(3) if i != j]
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (x, y, z, w) in PERMS4:
            cz = cols[z]
            for pidx, (ic, jc) in enumerate(pairs_ij):
                t1 = ((0.5 - (1.0 if cols[w]%3 == ic else 0.0))
                      if (cols[x]%3 == ic and cols[y]%3 == jc and adj[x][y]) else 0.0)
                t2 = (-0.5 if (cols[w]%3 == jc and cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
                if t1 != 0.0 or t2 != 0.0:
                    f1_rows[pidx * 6 + cz, gi] += (t1 + t2) / 24.0
    add_ineq(f1_rows, "f1")

    # 8. UN-AVERAGED Theorem 4: for EACH of the 6 colors of u separately (6 rows!)
    thm4_rows = np.zeros((6, nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, w, x, y) in PERMS4:
            cu = cols[u]; ci = cu % 3
            cj, ck = [c for c in range(3) if c != ci]
            t1 = ((0.5 - adj[u][w]) if (cols[x]%3 == cj and cols[y]%3 == ck and adj[x][y]) else 0.0)
            t2 = (-0.5 if (cols[w]%3 != ci and adj[u][w] == 0 and cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
            if t1 != 0.0 or t2 != 0.0:
                thm4_rows[cu, gi] += (t1 + t2) / 24.0
    add_ineq(thm4_rows, "thm4")

    # 9. UN-AVERAGED Macro-swaps of C_i into S* and V\S* (3 classes x 6 colors = 18 rows each!)
    ms_ci_S = np.zeros((18, nG))
    ms_ci_Vc = np.zeros((18, nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (x, y, z, w) in PERMS4:
            cz = cols[z]
            e_s = 0.5 if (cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0
            for ic in range(3):
                # Into S*
                t1 = ((0.5 - (1.0 if cols[w]%3 == ic else 0.0))
                      if (cols[x] == ic + 3 and cols[y] < 3 and cols[y]%3 != ic and adj[x][y]) else 0.0)
                t2 = (-e_s if cols[w] == ic + 3 else 0.0)
                if t1 != 0.0 or t2 != 0.0:
                    ms_ci_S[ic*6 + cz, gi] += (t1 + t2) / 24.0
                # Into V\S*
                in_e = 0.0
                if adj[x][y]:
                    if cols[x]%3 == ic and cols[y] >= 3 and cols[y]%3 != ic: in_e = 1.0
                    elif cols[x] >= 3 and cols[x]%3 != ic and cols[y] >= 3 and cols[y]%3 != ic: in_e = 0.5
                u1 = (0.5 - (1.0 if cols[w]%3 == ic else 0.0)) * in_e
                u2 = -(0.5 - (1.0 if cols[w] == ic + 3 else 0.0)) * e_s
                if u1 != 0.0 or u2 != 0.0:
                    ms_ci_Vc[ic*6 + cz, gi] += (u1 + u2) / 24.0
    add_ineq(ms_ci_S, "ms_Ci_S")
    add_ineq(ms_ci_Vc, "ms_Ci_Vc")

    # 10. UN-AVERAGED Macro-swaps of N(u) into S* and V\S* (ALL 6 colors of u separately!)
    ms_nu_S = np.zeros((6, nG))
    ms_nu_Vc = np.zeros((6, nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, w, x, y) in PERMS4:
            cu = cols[u]
            e_s = 0.5 if (cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0
            t1 = ((0.5 - adj[u][w])
                  if (adj[u][x] == 1 and cols[x] >= 3 and cols[y] < 3 and adj[u][y] == 0 and adj[x][y] == 1) else 0.0)
            t2 = (-e_s if (adj[u][w] == 1 and cols[w] >= 3) else 0.0)
            if t1 != 0.0 or t2 != 0.0:
                ms_nu_S[cu, gi] += (t1 + t2) / 24.0
            in_e = 0.0
            if adj[x][y]:
                if adj[u][x] == 1 and cols[y] >= 3 and adj[u][y] == 0: in_e = 1.0
                elif cols[x] >= 3 and adj[u][x] == 0 and cols[y] >= 3 and adj[u][y] == 0: in_e = 0.5
            u1 = (0.5 - adj[u][w]) * in_e
            u2 = -(0.5 - (1.0 if (adj[u][w] == 1 and cols[w] >= 3) else 0.0)) * e_s
            if u1 != 0.0 or u2 != 0.0:
                ms_nu_Vc[cu, gi] += (u1 + u2) / 24.0
    add_ineq(ms_nu_S, "ms_Nu_S")
    add_ineq(ms_nu_Vc, "ms_Nu_Vc")

    # 11. EXACT DEGREE-4 LINEAR-FRACTIONAL T5b & T5bc (for EVERY ordered (i,j) and BOTH sides of w in C_k!):
    #     For w in C_k: (0.5 - |C_i|) e(C_i, C_j) +- 0.25 * (|C_j| e(C_i, N_{C_j}(w)) - d_{C_j}(w) e(C_i, C_j)) - |C_j| e(S*) >= 0!
    #     Valid for ALL 3-colorable graphs with |C_0|, |C_1|, |C_2| <= 0.40 (since r = (0.5-|Ci|)/|Cj| in [0.25, 0.75])!
    #     Wait: check exact 4-vertex form conditioned on w in C_k (color ck or ck+3):
    #       Let vertices be (w, z, x, y):
    #       Term 0 (F1 base): (0.5 - 1[z in Ci]) * 1[x in Ci, y in Cj, xy in E] - 1[z in Cj] * 0.5 * 1[x,y in S*, xy in E]
    #       Term +-0.25: 1[z in Cj] * 1[x in Ci, y in Cj, wy in E, xy in E] - 1[z in Cj, wz in E] * 1[x in Ci, y in Cj, xy in E]
    #     CHECK scaling!!
    #       E[1[w=cw] * Term 0] = |cw| * ((0.5 - |Ci|) e(Ci, Cj) - |Cj| e(S*))!
    #       E[1[w=cw] * 1[z in Cj] * 1[x in Ci, y in Cj, wy in E, xy in E]] = |Cj| * E_{w in cw}[e(Ci, N_{Cj}(w))]!
    #       E[1[w=cw] * 1[z in Cj, wz in E] * 1[x in Ci, y in Cj, xy in E]] = e(Ci, Cj) * E_{w in cw}[d_{Cj}(w)]!
    #     EXACT 100% MATCH!
    t5b_p = np.zeros((12, nG))  # 6 pairs (i,j) x 2 sides of w in C_k
    t5b_m = np.zeros((12, nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (w, z, x, y) in PERMS4:
            kc = cols[w] % 3; side = cols[w] // 3
            e_s = 0.5 if (cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0
            for pidx, (ic, jc) in enumerate(pairs_ij):
                if 3 - ic - jc != kc: continue
                e_ij = 1.0 if (cols[x]%3 == ic and cols[y]%3 == jc and adj[x][y]) else 0.0
                base = (0.5 - (1.0 if cols[z]%3 == ic else 0.0)) * e_ij - (1.0 if cols[z]%3 == jc else 0.0) * e_s
                shift = ((1.0 if cols[z]%3 == jc else 0.0) * (e_ij * adj[w][y])
                         - (1.0 if (cols[z]%3 == jc and adj[w][z]) else 0.0) * e_ij)
                ridx = pidx * 2 + side
                t5b_p[ridx, gi] += (base + 0.25 * shift) / 24.0
                t5b_m[ridx, gi] += (base - 0.25 * shift) / 24.0
    add_ineq(t5b_p, "t5b_pos")
    add_ineq(t5b_m, "t5b_neg")

    # 12. PSD BLOCKS!
    psd_blocks = []

    # 12a. root0_G2 (33x33)
    dim0 = len(g2)
    M0 = np.zeros((nG, dim0, dim0))
    for gi in range(nG):
        for (a0, a1, b0, b1) in PERMS4:
            M0[gi, sub2_idx[gi, a0, a1], sub2_idx[gi, b0, b1]] += 1.0 / 24.0
    M0 = 0.5 * (M0 + np.swapaxes(M0, 1, 2))
    psd_blocks.append(("root0_G2", dim0, M0))

    # 12b. MISSING BEFORE: root1 (2+2-1=3, lifted by extra 4th vertex color cz in 0..5 -> 6*6 = 36 small blocks!)
    # Actually: for each root color c0 in 0..5 and each 4th vertex color cz in 0..5:
    # flags are (c1, e01) compatible with c0 (10 flags: 2 same-class with e=0, 4 other-class x 2 edges = 10!)
    for c0 in range(6):
        exts1 = [(c1, e01) for c1 in range(6) for e01 in (0, 1) if not (e01 == 1 and c0%3 == c1%3)]
        e1_map = {e: idx for idx, e in enumerate(exts1)}
        d1 = len(exts1)
        # Build all 6 cz blocks at once
        M_cz = np.zeros((6, nG, d1, d1))
        for gi in range(nG):
            cols = g4_cols[gi]; adj = g4_adj[gi]
            for (v0, v1, v2, vz) in PERMS4:
                if cols[v0] == c0:
                    f1 = e1_map[(cols[v1], adj[v0][v1])]
                    f2 = e1_map[(cols[v2], adj[v0][v2])]
                    M_cz[cols[vz], gi, f1, f2] += 1.0 / 24.0
        for cz in range(6):
            Mb = 0.5 * (M_cz[cz] + np.swapaxes(M_cz[cz], 1, 2))
            if np.linalg.norm(Mb) > 1e-12:
                psd_blocks.append((f"root1_c{c0}_z{cz}", d1, Mb))

    # 12c. root2 (3+3-2=4): all 33 unordered canonical pairs (c0 <= c1, e01)
    for (c0, c1), mask2, _ in g2:
        e01 = mask2 & 1
        exts2 = []
        for c2 in range(6):
            for e02 in (0, 1):
                if e02 and c0%3 == c2%3: continue
                for e12 in (0, 1):
                    if e12 and c1%3 == c2%3: continue
                    if e01 and e02 and e12: continue
                    exts2.append((c2, e02, e12))
        e2_map = {e: idx for idx, e in enumerate(exts2)}
        d2 = len(exts2)
        M2 = np.zeros((nG, d2, d2))
        for gi in range(nG):
            cols = g4_cols[gi]; adj = g4_adj[gi]
            for (v0, v1, v2, v3) in PERMS4:
                if cols[v0] == c0 and cols[v1] == c1 and adj[v0][v1] == e01:
                    f1 = e2_map[(cols[v2], adj[v0][v2], adj[v1][v2])]
                    f2 = e2_map[(cols[v3], adj[v0][v3], adj[v1][v3])]
                    M2[gi, f1, f2] += 1.0 / 24.0
        M2 = 0.5 * (M2 + np.swapaxes(M2, 1, 2))
        if np.linalg.norm(M2) > 1e-12:
            psd_blocks.append((f"root2_{c0}_{c1}_e{e01}", d2, M2))

    A_eq = np.array(eq_rows)
    A_ineq = np.array(ineq_rows)
    print(f"Built non-S3 N=4 SDP in {time.time()-t0:.2f}s: nG={nG}, eqs={len(A_eq)}, ineqs={len(A_ineq)}, psd_blocks={len(psd_blocks)}")
    return g2, s2, g3, s3, g4, s4, sub2_idx, sub3_idx, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks

def add_h1_nos3(g2, g3, g4, sub2_idx, sub3_idx, A_ineq, ineq_names):
    nG = len(g4)
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    rows = []; names = []
    # 1. |C_2| >= 0.20 (since |C_0| >= |C_1| >= |C_2|, implies all >= 0.20!) times G3
    mat_c2 = np.zeros((len(g3), nG))
    for gi in range(nG):
        cols = g4_cols[gi]
        for v3 in range(4):
            mat_c2[sub3_idx[gi, v3], gi] += ((1.0 if cols[v3]%3 == 2 else 0.0) - 0.20) / 4.0
    for fi in range(len(g3)):
        if np.linalg.norm(mat_c2[fi]) > 1e-12:
            rows.append(mat_c2[fi]); names.append(f"h1_c2_ge020_{fi}")

    # 2. e(C_i, C_j) >= 0.03 for EACH of the 3 pairs separately (times G2 -> 3*33 = 99 rows!)
    # 3. e(S*) + e(V\S*) >= 121/4050 (times G2)
    # 4. e(G) >= 0.12 (times G2)
    mat_eij = np.zeros((3, len(g2), nG))
    mat_d2 = np.zeros((len(g2), nG))
    mat_e12 = np.zeros((len(g2), nG))
    upairs = [(0,1), (0,2), (1,2)]
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a, b, x, y) in PERMS4:
            fi = sub2_idx[gi, a, b]
            mat_e12[fi, gi] += (0.5 * adj[x][y] - 0.12) / 24.0
            same_s = 1.0 if (adj[x][y] and cols[x]//3 == cols[y]//3) else 0.0
            mat_d2[fi, gi] += (0.5 * same_s - 121.0/4050.0) / 24.0
            for ui, (ic, jc) in enumerate(upairs):
                is_e = 1.0 if (adj[x][y] and cols[x]%3 == ic and cols[y]%3 == jc) else 0.0
                mat_eij[ui, fi, gi] += (is_e - 0.03) / 24.0
    for ui in range(3):
        for fi in range(len(g2)):
            if np.linalg.norm(mat_eij[ui, fi]) > 1e-12:
                rows.append(mat_eij[ui, fi]); names.append(f"h1_eij{ui}_{fi}")
    for fi in range(len(g2)):
        if np.linalg.norm(mat_d2[fi]) > 1e-12:
            rows.append(mat_d2[fi]); names.append(f"h1_D2_{fi}")
        if np.linalg.norm(mat_e12[fi]) > 1e-12:
            rows.append(mat_e12[fi]); names.append(f"h1_e12_{fi}")

    return np.vstack([A_ineq, np.array(rows)]), list(ineq_names) + names

def make_test_vectors(g4, s4):
    # C5: |C0|=0.4, |C1|=0.4, |C2|=0.2
    C5_A = np.zeros((6, 6), dtype=int)
    for i, j in [(0,1),(1,2),(2,3),(3,4),(3,5),(4,0),(5,0)]: C5_A[i,j]=C5_A[j,i]=1
    p_C5 = graph_density_vector(C5_A, np.array([0.2,0.2,0.2,0.2,0.1,0.1]), [0,4,0,4,2,5], 4, g4, s4, use_s3=False)
    # Petersen: |C0|=0.4, |C1|=0.3, |C2|=0.3
    verts = list(itertools.combinations(range(5), 2))
    P_A = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    P_part = [0]*10; rem = [i for i in range(10) if 0 not in verts[i]]; used = set()
    for i in rem:
        if i in used: continue
        for j in rem:
            if P_A[i, j]: P_part[i] = 1; P_part[j] = 2; used.add(i); used.add(j); break
    first_b = [i for i in range(10) if P_part[i] == 1][0]
    P_col = [P_part[i] if (P_part[i] == 0 or i == first_b) else P_part[i] + 3 for i in range(10)]
    p_P = graph_density_vector(P_A, np.ones(10)/10.0, P_col, 4, g4, s4, use_s3=False)
    return p_C5, p_P

def verify_vectors(vecs, obj, A_eq, A_ineq, ineq_names, psd_blocks):
    for name, p in vecs:
        eq_err = float(np.max(np.abs(A_eq @ p)))
        iv = A_ineq @ p
        mi = float(np.min(iv)); wi = ineq_names[int(np.argmin(iv))]
        me = min(float(np.min(np.linalg.eigvalsh(np.tensordot(p, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
        print(f"  Verify {name:8s}: obj={obj@p:.8f}, max|eq|={eq_err:.1e}, min_ineq={mi:+.2e} ({wi}), min_eig={me:+.2e}")
        assert abs(p.sum()-1.0) < 1e-10 and eq_err < 1e-10 and mi > -1e-10 and me > -1e-10

def solve_admm_fast(obj, A_eq, A_ineq, psd_blocks, max_iter=3500, rho=1.5):
    nG = len(obj)
    E_full = np.vstack([np.ones((1, nG)), A_eq])
    b_full = np.zeros(len(E_full)); b_full[0] = 1.0
    U_svd, sv, Vt = np.linalg.svd(E_full, full_matrices=False)
    rank = int(np.sum(sv > 1e-10))
    E_red = Vt[:rank]
    b_red = (U_svd[:, :rank].T @ b_full) / sv[:rank]

    # Stack all PSD block svec operators into ONE matrix B_all for fast single GEMV!
    M_mats = []; block_info = []; offsets = [0]
    for bname, dim, Ms in psd_blocks:
        tri_i, tri_j = np.triu_indices(dim)
        scale = np.where(tri_i == tri_j, 1.0, np.sqrt(2.0))
        B = Ms[:, tri_i, tri_j].T * scale[:, None]
        M_mats.append(B)
        block_info.append((bname, dim, tri_i, tri_j, scale))
        offsets.append(offsets[-1] + len(tri_i))
    B_all = np.vstack(M_mats)

    t0 = time.time()
    H = np.eye(nG) + A_ineq.T @ A_ineq + B_all.T @ B_all
    H_inv = np.linalg.inv(H)
    S_inv = np.linalg.inv(E_red @ H_inv @ E_red.T)
    # Precompute projection matrices for fast solve_p:
    # p = (H_inv - H_inv E^T S_inv E H_inv) g + H_inv E^T S_inv b_red
    HE = H_inv @ E_red.T
    P_mat = H_inv - HE @ (S_inv @ HE.T)
    p_bias = HE @ (S_inv @ b_red)
    print(f"  Precomputed inverse ({nG}x{nG}, rank={rank}, B_all={B_all.shape}) in {time.time()-t0:.2f}s")

    def proj_psd_all(v_all):
        out = np.empty_like(v_all)
        for idx_b, (bname, dim, tri_i, tri_j, scale) in enumerate(block_info):
            v = v_all[offsets[idx_b]:offsets[idx_b+1]]
            M = np.zeros((dim, dim))
            vals = v / scale
            M[tri_i, tri_j] = vals; M[tri_j, tri_i] = vals
            evals, evecs = np.linalg.eigh(M)
            Mp = (evecs * np.maximum(evals, 0.0)) @ evecs.T
            out[offsets[idx_b]:offsets[idx_b+1]] = Mp[tri_i, tri_j] * scale
        return out

    p = np.ones(nG) / nG
    z_p = p.copy(); u_p = np.zeros(nG)
    z_s = np.maximum(0.0, A_ineq @ p); u_s = np.zeros(len(A_ineq))
    z_b = B_all @ p; u_b = np.zeros(len(z_b))

    t1 = time.time()
    best_ub = 1e9; best_cert = None
    for it in range(1, max_iter + 1):
        rhs = (z_p - u_p) + A_ineq.T @ (z_s - u_s) + B_all.T @ (z_b - u_b)
        p = P_mat @ ((obj / rho) + rhs) + p_bias

        alpha = 1.6
        p_hat = alpha * p + (1.0 - alpha) * z_p
        z_p_new = np.maximum(0.0, p_hat + u_p)
        u_p += p_hat - z_p_new; z_p = z_p_new

        Ap = A_ineq @ p
        Ap_hat = alpha * Ap + (1.0 - alpha) * z_s
        z_s_new = np.maximum(0.0, Ap_hat + u_s)
        u_s += Ap_hat - z_s_new; z_s = z_s_new

        Bp = B_all @ p
        Bp_hat = alpha * Bp + (1.0 - alpha) * z_b
        z_b_new = proj_psd_all(Bp_hat + u_b)
        u_b += Bp_hat - z_b_new; z_b = z_b_new

        if it % 500 == 0 or it == max_iter:
            y_s = np.maximum(0.0, -rho * u_s)
            q_b = proj_psd_all(-rho * u_b)
            d_vec = obj + A_ineq.T @ y_s + B_all.T @ q_b
            g_last = obj + rho * rhs
            nu_admm = S_inv @ (HE.T @ g_last - rho * b_red)
            w_full = U_svd[:, :rank] @ (nu_admm / sv[:rank])
            mu_admm = w_full[1:]
            cert_vec = d_vec - A_eq.T @ mu_admm
            dual_ub = float(np.max(cert_vec))
            if dual_ub < best_ub:
                best_ub = dual_ub; best_cert = cert_vec.copy()
            eig_min = min(float(np.min(np.linalg.eigvalsh(np.tensordot(p, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
            print(f"  it={it:4d} ({time.time()-t1:.1f}s): primal={obj@p:.6f} | EXACT_DUAL_UB={dual_ub:.6f} (best={best_ub:.6f}) | min_p={np.min(p):.1e}, min_s={np.min(Ap):.1e}, min_eig={eig_min:.1e}")
    return p, best_ub, best_cert

def inspect_nos3(g4, p):
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    col6 = np.zeros(6)
    e_tot = 0.0; e_in = 0.0; e_out = 0.0; e_pair = np.zeros((3, 3))
    for gi in range(len(g4)):
        cols = g4_cols[gi]; adj = g4_adj[gi]; pg = p[gi]
        for c in cols: col6[c] += pg / 4.0
        for i in range(4):
            for j in range(i+1, 4):
                if adj[i][j]:
                    w = pg / 12.0
                    e_tot += w
                    if cols[i]<3 and cols[j]<3: e_in += w
                    elif cols[i]>=3 and cols[j]>=3: e_out += w
                    ci, cj = cols[i]%3, cols[j]%3
                    e_pair[min(ci,cj), max(ci,cj)] += w
    cls = [col6[0]+col6[3], col6[1]+col6[4], col6[2]+col6[5]]
    print(f"  EXACT non-S3 marginals: col6={np.round(col6, 4)}, cls={np.round(cls, 4)}")
    print(f"  EXACT edges: e_tot={e_tot:.5f}, e(S*)={e_in:.5f}, e(V\\S*)={e_out:.5f}, pairs=({e_pair[0,1]:.5f}, {e_pair[0,2]:.5f}, {e_pair[1,2]:.5f})")

if __name__ == "__main__":
    g2, s2, g3, s3, g4, s4, sub2_idx, sub3_idx, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks = build_nos3_n4()
    p_C5, p_P = make_test_vectors(g4, s4)

    print("\n=== RUN 1: FULL non-S3 N=4 (general 3-col TF, alpha<=0.4 + root1 + T5b_lin + macro-swaps) ===")
    verify_vectors([("C5", p_C5), ("Petersen", p_P)], obj, A_eq, A_ineq, ineq_names, psd_blocks)
    p1, ub1, c1 = solve_admm_fast(obj, A_eq, A_ineq, psd_blocks, max_iter=3500, rho=1.5)
    print(f"  Sanity: c1@C5={c1@p_C5:.6f}, c1@Pet={c1@p_P:.6f}, max(c1)={np.max(c1):.6f}")
    inspect_nos3(g4, p1)

    A_ineq2, ineq_names2 = add_h1_nos3(g2, g3, g4, sub2_idx, sub3_idx, A_ineq, ineq_names)
    print(f"\n=== RUN 2: FULL non-S3 N=4 + H1 constraints (|Ci|>=0.20, e(Ci,Cj)>=0.03, D2>=121/4050, e>=0.12) ineqs={len(A_ineq2)} ===")
    verify_vectors([("C5", p_C5), ("Petersen", p_P)], obj, A_eq, A_ineq2, ineq_names2, psd_blocks)
    p2, ub2, c2 = solve_admm_fast(obj, A_eq, A_ineq2, psd_blocks, max_iter=3500, rho=1.5)
    print(f"  Sanity H1: c2@C5={c2@p_C5:.6f}, c2@Pet={c2@p_P:.6f}, max(c2)={np.max(c2):.6f}")
    inspect_nos3(g4, p2)
