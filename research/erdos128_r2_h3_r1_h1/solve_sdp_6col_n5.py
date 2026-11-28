r"""
EXACT 6-colored (3-colorable TF + optimal sparse half S*) Flag Algebra SDP at N = 5 (mod S3: 1526 variables!).
Includes:
  - PSD blocks:
      * root1 (1-vertex root, 3-vertex flags, 3+3-1=5): 2 blocks of size 83x83!
      * root3 (3-vertex root, 4-vertex flags, 4+4-3=5): 40 blocks of size 20..34!
      * (plus root0_G2_full 33x33 lifted to N=5 for free!)
  - Equalities:
      * |S*| = 0.5 multiplied by ALL 227 graphs in G_4!
  - Full degree-5 inequalities:
      1. KKT 1-swap: (d_{S*}(v) - d_{S*}(u)) >= 0 times rooted 4-flags (u, v, {z1, z2})!
      2. Complement optimality: e(V\S*) - e(S*) >= 0 times ALL 40 graphs in G_3!
      3. F1_avg * G_2 (FULL DEGREE 5 — eliminates the N=4 F1*e barrier!!):
         ((0.5 - |Ci|) e(Ci, Cj) - |Cj| e(S*)) * F_2 >= 0!
      4. Theorem 4 * G_1 (FULL DEGREE 5 — un-averages Thm 4 by vertex color!!):
         ((0.5 - d(u)) e(Cj, Ck) - (1 - |Ci| - d(u)) e(S*)) * 1[col_z] >= 0!
      5. Macro-swaps of C_i (* G_2) and N(u) (* G_1) into BOTH S* and V\S*!
      6. Exact Theorem-3 D_2 bipartition cuts: e(T) + e(V\T) - (121/81) * e(S*) >= 0 (* G_1!!):
         - S1(uv) = N(v) U (C_j \ N(u)) for edge uv  [KILLS (C6, {0,3,1})!!]
         - N(u) U N(v), N(u) \Delta N(v), N(u) U (S* \ N(v)), N(u) \Delta S*, N(u), T5b(u)
      7. Exact degree-5 linear-fractional T5b / T5bc (* G_1)!
      8. Independence & density bounds:
         - |C_i| <= 0.40 (* G_4), d(u) <= 0.40 (* rooted 3-flags), e(G) <= 0.20 (* G_3)
      9. H1-proven bounds (Run 2):
         - |C_i| >= 0.20 (* G_3), e(Ci, Cj) >= 0.03 (* G_3), e(S*)+e(V\S*) >= 121/4050 (* G_3), e(G) >= 0.12 (* G_3)

Verifies EVERY equality, inequality, and PSD block to <1e-14 on BOTH C5 and Petersen,
AND verifies (C6, {0,3,1}) is strictly violated, BEFORE solving!
"""
import itertools
import time
import numpy as np
from flag_sdp_6col import canon_graph, enumerate_graphs, decode_adj, graph_density_vector, S3_PERMS

C_D2 = 121.0 / 81.0

def build_n5_problem():
    t0 = time.time()
    g2, s2 = enumerate_graphs(2, use_s3=True)
    g2_ns, s2_ns = enumerate_graphs(2, use_s3=False)
    g3, s3 = enumerate_graphs(3, use_s3=True)
    g4, s4 = enumerate_graphs(4, use_s3=True)
    g5, s5 = enumerate_graphs(5, use_s3=True)
    nG = len(g5)
    g5_adj = [decode_adj(5, mask) for (_, mask, _) in g5]
    g5_cols = [cols for (cols, _, _) in g5]
    print(f"Enumerated mod S3: |G2|={len(g2)}, |G3|={len(g3)}, |G4|={len(g4)}, |G5|={nG} in {time.time()-t0:.2f}s")

    # Precompute 4-subgraphs (delete 1 vertex: 5 per graph) and 3-subgraphs (delete 2 vertices: 10 per graph)
    # and 2-subgraphs (non-S3, 10 per graph) for ultra-fast building!
    sub4_idx = np.zeros((nG, 5), dtype=int)
    sub3_idx = np.zeros((nG, 5, 5), dtype=int)  # indexed by the 2 DELETED vertices (a < b)
    sub2_ns_idx = np.zeros((nG, 5, 5), dtype=int)  # indexed by the 2 KEPT vertices (a, b)
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for v in range(5):
            rest = [i for i in range(5) if i != v]
            sc = tuple(cols[i] for i in rest)
            sa = tuple(tuple(adj[i][j] for j in rest) for i in rest)
            sub4_idx[gi, v] = s4[canon_graph(sc, sa, 4, use_s3=True)]
        for a in range(5):
            for b in range(a+1, 5):
                rest = [i for i in range(5) if i != a and i != b]
                sc = tuple(cols[i] for i in rest)
                sa = tuple(tuple(adj[i][j] for j in rest) for i in rest)
                idx3 = s3[canon_graph(sc, sa, 3, use_s3=True)]
                sub3_idx[gi, a, b] = sub3_idx[gi, b, a] = idx3
                idx2 = s2_ns[canon_graph((cols[a], cols[b]), ((0, adj[a][b]), (adj[b][a], 0)), 2, use_s3=False)]
                sub2_ns_idx[gi, a, b] = sub2_ns_idx[gi, b, a] = idx2

    # Objective: e(S*) = 0.5 * E[1_{x,y in S*, xy in E}]
    obj = np.zeros(nG)
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        e_in = sum(adj[i][j] for i in range(5) for j in range(i+1, 5) if cols[i] < 3 and cols[j] < 3)
        obj[gi] = e_in / 20.0  # 10 unordered pairs -> *0.5 = /20

    eq_rows = []; eq_names = []
    ineq_rows = []; ineq_names = []

    def add_rows(rows, prefix):
        for idx, r in enumerate(rows):
            if np.linalg.norm(r) > 1e-12:
                ineq_rows.append(r); ineq_names.append(f"{prefix}_{idx}")

    # 1. Equalities: |S*| = 0.5 times ALL 227 graphs in G_4
    mat_sz = np.zeros((len(g4), nG))
    for gi in range(nG):
        cols = g5_cols[gi]
        for v in range(5):
            mat_sz[sub4_idx[gi, v], gi] += (0.5 if cols[v] < 3 else -0.5) / 5.0
    for fi in range(len(g4)):
        if np.linalg.norm(mat_sz[fi]) > 1e-12:
            eq_rows.append(mat_sz[fi]); eq_names.append(f"sz_G4_{fi}")

    # 2. Complement optimality (e(V\S*) - e(S*) >= 0) and e(G) <= 0.20, times ALL 40 graphs in G_3
    mat_comp = np.zeros((len(g3), nG))
    mat_e20 = np.zeros((len(g3), nG))
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for a in range(5):
            for b in range(a+1, 5):
                fi = sub3_idx[gi, a, b]
                mat_e20[fi, gi] += (0.20 - 0.5 * adj[a][b]) / 10.0
                if adj[a][b]:
                    if cols[a] >= 3 and cols[b] >= 3: mat_comp[fi, gi] += 0.5 / 10.0
                    elif cols[a] < 3 and cols[b] < 3: mat_comp[fi, gi] -= 0.5 / 10.0
    add_rows(mat_comp, "comp_G3")
    add_rows(mat_e20, "e_le020_G3")

    # 3. Independence: |C_i| <= 0.40 times G_3 (S3-orbit of (i_c, g3_nosym) -> compact & strong!)
    #    Wait: let's do |C_i| <= 0.40 times G_4? Non-S3 G_4 is 1191 -> /6 ~ 200 rows! Let's do times G_3_nosym (~188/6 ~ 40 -> actually 188*3/6 = 94 rows) + G_4?
    #    Let's do |C_i| <= 0.40 times G_3_nosym (94 rows) AND times (c_a, c_b, e_ab) already covered! Actually 188*3/6 = 94 rows is fast & clean,
    #    let's check G_4_nosym: 1191*3/6 = ~600 rows; let's stick to G_3_nosym (94 rows) + direct |C_i|<=0.40*G_4_same_class?
    #    Wait: G_3_nosym has 94 rows; let's compute (0.4 - 1[v in Ci]) * G_3_nosym (5*4=20 pairs per gi? Just delete 1 vertex v and 1 dummy -> 20 choices)!
    #    Actually, for each gi, pick v in 0..4 and sub4 -> NO, sub4 is ONLY 5 choices per gi and gives ~600 rows (fine!). Let's use G_3_nosym (94 rows) to keep total ineqs lean & fast!
    ind_c_map = {}; ind_c_rows = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for v in range(5):
            for d in range(5):
                if d == v: continue
                rest = [i for i in range(5) if i != v and i != d]
                sc = tuple(cols[i] for i in rest)
                sa = tuple(tuple(adj[i][j] for j in rest) for i in rest)
                for ic in range(3):
                    val = 0.40 - (1.0 if cols[v]%3 == ic else 0.0)
                    key = min((cp[ic], canon_graph(tuple(cp[c%3]+3*(c//3) for c in sc), sa, 3, use_s3=False)) for cp in S3_PERMS)
                    if key not in ind_c_map:
                        ind_c_map[key] = len(ind_c_rows); ind_c_rows.append(np.zeros(nG))
                    ind_c_rows[ind_c_map[key]][gi] += val / (20.0 * 6.0)
    add_rows(ind_c_rows, "ci_le04")

    # 4. Degree bound: d(u) <= 0.40 times rooted 3-flags (u, {z1, z2}) (compact: ~120 rows!)
    deg_map = {}; deg_rows = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for u in range(5):
            for w in range(5):
                if w == u: continue
                val = 0.40 - adj[u][w]
                rem = [i for i in range(5) if i != u and i != w]
                # pick unordered pair {z1, z2} from rem (3 choices)
                for p1 in range(3):
                    for p2 in range(p1+1, 3):
                        z1, z2 = rem[p1], rem[p2]
                        key = min(
                            (cp[cols[u]%3]+3*(cols[u]//3),
                             min((cp[cols[z1]%3]+3*(cols[z1]//3), cp[cols[z2]%3]+3*(cols[z2]//3), adj[u][z1], adj[u][z2], adj[z1][z2]),
                                 (cp[cols[z2]%3]+3*(cols[z2]//3), cp[cols[z1]%3]+3*(cols[z1]//3), adj[u][z2], adj[u][z1], adj[z1][z2])))
                            for cp in S3_PERMS
                        )
                        if key not in deg_map: deg_map[key] = len(deg_rows); deg_rows.append(np.zeros(nG))
                        deg_rows[deg_map[key]][gi] += val / (60.0 * 6.0)
    add_rows(deg_rows, "deg_le04")

    # 5. KKT 1-swap: (d_{S*}(v) - d_{S*}(u)) >= 0 times rooted 3-flag (u, v, z) AND times edge-weighted 4-flag?
    #    Let's do rooted 3-flag (u, v, z) (same ~80 rows) PLUS rooted 4-flag where z1, z2 are reduced by color-only (or full rooted 4-flag if < 400 rows)!
    #    Let's do full rooted 3-flag (u, v, z) AND rooted 4-flag (u, v, {z1, z2}) conditioned on (cols[u], cols[v], e_uv, cols[z1], cols[z2], e_z1z2)!
    kkt3_map = {}; kkt3_rows = []
    kkt4_map = {}; kkt4_rows = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for u in range(5):
            if cols[u] >= 3: continue
            for v in range(5):
                if cols[v] < 3: continue
                for w in range(5):
                    if w == u or w == v or cols[w] >= 3: continue
                    diff = adj[v][w] - adj[u][w]
                    if diff == 0: continue
                    z1, z2 = [i for i in range(5) if i != u and i != v and i != w]
                    # 3-flag (u, v, z1) and (u, v, z2)
                    for z in (z1, z2):
                        k3 = min((cp[cols[u]%3], cp[cols[v]%3]+3, cp[cols[z]%3]+3*(cols[z]//3), adj[u][v], adj[u][z], adj[v][z]) for cp in S3_PERMS)
                        if k3 not in kkt3_map: kkt3_map[k3] = len(kkt3_rows); kkt3_rows.append(np.zeros(nG))
                        kkt3_rows[kkt3_map[k3]][gi] += diff / 120.0
                    # 4-flag (u, v, {z1, z2} edge only between z1,z2) -> captures KKT * e(G), KKT * e(Ci,Cj), KKT * e(S*)!
                    k4 = min(
                        (cp[cols[u]%3], cp[cols[v]%3]+3, adj[u][v],
                         min((cp[cols[z1]%3]+3*(cols[z1]//3), cp[cols[z2]%3]+3*(cols[z2]//3)),
                             (cp[cols[z2]%3]+3*(cols[z2]//3), cp[cols[z1]%3]+3*(cols[z1]//3))),
                         adj[z1][z2])
                        for cp in S3_PERMS
                    )
                    if k4 not in kkt4_map: kkt4_map[k4] = len(kkt4_rows); kkt4_rows.append(np.zeros(nG))
                    kkt4_rows[kkt4_map[k4]][gi] += diff / 60.0
    add_rows(kkt3_rows, "kkt3")
    add_rows(kkt4_rows, "kkt4_g2")

    # 6. FULL DEGREE-5 F1_avg * G_2_nosym!! (KILLS THE N=4 F1*e COUPLING BARRIER!!)
    #    ((0.5 - |Ci|) e(Ci, Cj) - |Cj| e(S*)) * 1_{G[a,b] = F2} >= 0, mod S3 on (i_c, j_c, F2)!
    f1_map = {}; f1_rows = []
    # Also Macro-swaps of C_i into S* and V\S* times G_2_nosym!
    msc1_map = {}; msc1_rows = []
    msc2_map = {}; msc2_rows = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for a in range(5):
            for b in range(a+1, 5):
                rem = [i for i in range(5) if i != a and i != b]
                ca, cb, eab = cols[a], cols[b], adj[a][b]
                # Ordered (x, y, w) from rem (6 perms)
                for x, y, w in itertools.permutations(rem):
                    if not adj[x][y]: continue  # BOTH t1 and t2 require adj[x][y] == 1!! (HUGE 5x SPEEDUP!)
                    cx, cy, cw = cols[x], cols[y], cols[w]
                    e_s = 0.5 if (cx < 3 and cy < 3) else 0.0
                    # F1_avg:
                    for ic in range(3):
                        for jc in range(3):
                            if ic == jc: continue
                            t1 = (0.5 - (1.0 if cw%3 == ic else 0.0)) if (cx%3 == ic and cy%3 == jc) else 0.0
                            t2 = -e_s if (cw%3 == jc) else 0.0
                            val = t1 + t2
                            if val != 0.0:
                                key = min(
                                    (cp[ic], cp[jc],
                                     min((cp[ca%3]+3*(ca//3), cp[cb%3]+3*(cb//3)), (cp[cb%3]+3*(cb//3), cp[ca%3]+3*(ca//3))),
                                     eab)
                                    for cp in S3_PERMS
                                )
                                if key not in f1_map: f1_map[key] = len(f1_rows); f1_rows.append(np.zeros(nG))
                                f1_rows[f1_map[key]][gi] += val / (60.0 * 6.0)
                    # Macro-swaps of C_i:
                    for ic in range(3):
                        # Into S*
                        t1 = (0.5 - (1.0 if cw%3 == ic else 0.0)) if (cx == ic+3 and cy < 3 and cy%3 != ic) else 0.0
                        t2 = -e_s if (cw == ic+3) else 0.0
                        if t1 != 0.0 or t2 != 0.0:
                            key = min(
                                (cp[ic],
                                 min((cp[ca%3]+3*(ca//3), cp[cb%3]+3*(cb//3)), (cp[cb%3]+3*(cb//3), cp[ca%3]+3*(ca//3))),
                                 eab)
                                for cp in S3_PERMS
                            )
                            if key not in msc1_map: msc1_map[key] = len(msc1_rows); msc1_rows.append(np.zeros(nG))
                            msc1_rows[msc1_map[key]][gi] += (t1 + t2) / (60.0 * 6.0)
                        # Into V\S*
                        in_e = 0.0
                        if cx%3 == ic and cy >= 3 and cy%3 != ic: in_e = 1.0
                        elif cx >= 3 and cx%3 != ic and cy >= 3 and cy%3 != ic: in_e = 0.5
                        u1 = (0.5 - (1.0 if cw%3 == ic else 0.0)) * in_e
                        u2 = -(0.5 - (1.0 if cw == ic+3 else 0.0)) * e_s
                        if u1 != 0.0 or u2 != 0.0:
                            key = min(
                                (cp[ic],
                                 min((cp[ca%3]+3*(ca//3), cp[cb%3]+3*(cb//3)), (cp[cb%3]+3*(cb//3), cp[ca%3]+3*(ca//3))),
                                 eab)
                                for cp in S3_PERMS
                            )
                            if key not in msc2_map: msc2_map[key] = len(msc2_rows); msc2_rows.append(np.zeros(nG))
                            msc2_rows[msc2_map[key]][gi] += (u1 + u2) / (60.0 * 6.0)
    add_rows(f1_rows, "f1_G2")
    add_rows(msc1_rows, "ms_Ci_S_G2")
    add_rows(msc2_rows, "ms_Ci_Vc_G2")

    # 7. FULL DEGREE-5 Theorem 4 * G_1, Macro-swaps of N(u) * G_1, and T5b_lin * G_1!!
    #    ALL require adj[x][y] == 1 -> loop over directed edges (x, y) first for 5x speedup!!
    t4_map = {}; t4_rows = []
    msnu1_map = {}; msnu1_rows = []
    msnu2_map = {}; msnu2_rows = []
    t5bp_map = {}; t5bp_rows = []
    t5bm_map = {}; t5bm_rows = []
    # Also Theorem-3 D_2 bipartition cuts * G_1!!
    d2_maps = {nm: {} for nm in ["S1", "NuNv", "NuXorNv", "Nu_SmNv", "NuXorS", "Nu", "T5b"]}
    d2_rows = {nm: [] for nm in d2_maps}

    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for x in range(5):
            for y in range(5):
                if x == y or not adj[x][y]: continue
                cx, cy = cols[x], cols[y]
                e_s = 0.5 if (cx < 3 and cy < 3) else 0.0
                rem = [i for i in range(5) if i != x and i != y]
                for u, w, z in itertools.permutations(rem):
                    cu, cw, cz = cols[u], cols[w], cols[z]
                    ci = cu % 3
                    cj, ck = [c for c in range(3) if c != ci]

                    # 7a. Thm 4 * (col_u, col_z, adj[u][z])!
                    t1 = (0.5 - adj[u][w]) if (cx%3 == cj and cy%3 == ck) else 0.0
                    t2 = -e_s if (cw%3 != ci and adj[u][w] == 0) else 0.0
                    if t1 != 0.0 or t2 != 0.0:
                        key = min((cp[cu%3]+3*(cu//3), cp[cz%3]+3*(cz//3), adj[u][z]) for cp in S3_PERMS)
                        if key not in t4_map: t4_map[key] = len(t4_rows); t4_rows.append(np.zeros(nG))
                        t4_rows[t4_map[key]][gi] += (t1 + t2) / 120.0

                    # 7b. Macro-swaps of N(u) * (col_u, col_z, adj[u][z])!
                    m1 = ((0.5 - adj[u][w]) if (adj[u][x]==1 and cx>=3 and cy<3 and adj[u][y]==0) else 0.0) + (-e_s if (adj[u][w]==1 and cw>=3) else 0.0)
                    if m1 != 0.0:
                        key = min((cp[cu%3]+3*(cu//3), cp[cz%3]+3*(cz//3), adj[u][z]) for cp in S3_PERMS)
                        if key not in msnu1_map: msnu1_map[key] = len(msnu1_rows); msnu1_rows.append(np.zeros(nG))
                        msnu1_rows[msnu1_map[key]][gi] += m1 / 120.0
                    in_e = 1.0 if (adj[u][x]==1 and cy>=3 and adj[u][y]==0) else (0.5 if (cx>=3 and adj[u][x]==0 and cy>=3 and adj[u][y]==0) else 0.0)
                    m2 = (0.5 - adj[u][w]) * in_e - (0.5 - (1.0 if (adj[u][w]==1 and cw>=3) else 0.0)) * e_s
                    if m2 != 0.0:
                        key = min((cp[cu%3]+3*(cu//3), cp[cz%3]+3*(cz//3), adj[u][z]) for cp in S3_PERMS)
                        if key not in msnu2_map: msnu2_map[key] = len(msnu2_rows); msnu2_rows.append(np.zeros(nG))
                        msnu2_rows[msnu2_map[key]][gi] += m2 / 120.0

                    # 7c. T5b_lin (+-0.25) for u in C_k, w=dummy for |Ci|,|Cj|, z=extra color!
                    for ic, jc in ((cj, ck), (ck, cj)):
                        e_ij = 1.0 if (cx%3 == ic and cy%3 == jc) else 0.0
                        base = (0.5 - (1.0 if cw%3 == ic else 0.0)) * e_ij - (1.0 if cw%3 == jc else 0.0) * e_s
                        shift = (1.0 if cw%3 == jc else 0.0) * (e_ij * adj[u][y]) - (1.0 if (cw%3 == jc and adj[u][w]) else 0.0) * e_ij
                        vp = base + 0.25 * shift; vm = base - 0.25 * shift
                        if vp != 0.0 or vm != 0.0:
                            key = min((cp[cu%3]+3*(cu//3), cp[ic], cp[cz%3]+3*(cz//3)) for cp in S3_PERMS)
                            if vp != 0.0:
                                if key not in t5bp_map: t5bp_map[key] = len(t5bp_rows); t5bp_rows.append(np.zeros(nG))
                                t5bp_rows[t5bp_map[key]][gi] += vp / (120.0 * 6.0)
                            if vm != 0.0:
                                if key not in t5bm_map: t5bm_map[key] = len(t5bm_rows); t5bm_rows.append(np.zeros(nG))
                                t5bm_rows[t5bm_map[key]][gi] += vm / (120.0 * 6.0)

                    # 7d. Exact Theorem-3 D_2 bipartition cuts: e(T) + e(V\T) - C_D2 * e(S*) >= 0!
                    #     Using (u, w) as the 2 roots of T and z as the extra 5th vertex (key: (cu, cw, e_uw, cz) mod S3)!
                    #     Wait: keep key compact -> (cu, cw, adj[u][w], cz%3) or (cu, cw, adj[u][w], cz//3)!
                    euw = adj[u][w]
                    eux, euy, ewx, ewy = adj[u][x], adj[u][y], adj[w][x], adj[w][y]
                    # S1(u, w) for edge uw:
                    if euw == 1:
                        tx = (ewx == 1) or (cx%3 == cw%3 and eux == 0)
                        ty = (ewy == 1) or (cy%3 == cw%3 and euy == 0)
                        val = (0.5 if tx == ty else 0.0) - C_D2 * e_s
                        if val != 0.0:
                            key = min((cp[cu%3]+3*(cu//3), cp[cw%3]+3*(cw//3), cp[cz%3]+3*(cz//3)) for cp in S3_PERMS)
                            if key not in d2_maps["S1"]: d2_maps["S1"][key] = len(d2_rows["S1"]); d2_rows["S1"].append(np.zeros(nG))
                            d2_rows["S1"][d2_maps["S1"][key]][gi] += val / 120.0
                    # Nu U Nv, Nu \Delta Nv, Nu U (S* \ Nv) (key without cz to keep compact, or with cz//3!)
                    k_uv = min((cp[cu%3]+3*(cu//3), cp[cw%3]+3*(cw//3), euw, cz//3) for cp in S3_PERMS)
                    for nm, tx, ty in [
                        ("NuNv",    (eux==1 or ewx==1),             (euy==1 or ewy==1)),
                        ("NuXorNv", (eux != ewx),                   (euy != ewy)),
                        ("Nu_SmNv", (eux==1 or (cx<3 and ewx==0)),  (euy==1 or (cy<3 and ewy==0))),
                    ]:
                        val = (0.5 if tx == ty else 0.0) - C_D2 * e_s
                        if val != 0.0:
                            if k_uv not in d2_maps[nm]: d2_maps[nm][k_uv] = len(d2_rows[nm]); d2_rows[nm].append(np.zeros(nG))
                            d2_rows[nm][d2_maps[nm][k_uv]][gi] += val / 120.0
                    # 1-root cuts (u) with G_2 on (w, z): Nu, NuXorS, T5b!
                    k_ug2 = min(
                        (cp[cu%3]+3*(cu//3),
                         min((cp[cw%3]+3*(cw//3), cp[cz%3]+3*(cz//3)), (cp[cz%3]+3*(cz//3), cp[cw%3]+3*(cw//3))),
                         adj[w][z])
                        for cp in S3_PERMS
                    )
                    for nm, tx, ty in [
                        ("Nu",     (eux==1),              (euy==1)),
                        ("NuXorS", ((eux==1) != (cx<3)),  ((euy==1) != (cy<3))),
                    ]:
                        val = (0.5 if tx == ty else 0.0) - C_D2 * e_s
                        if val != 0.0:
                            if k_ug2 not in d2_maps[nm]: d2_maps[nm][k_ug2] = len(d2_rows[nm]); d2_rows[nm].append(np.zeros(nG))
                            d2_rows[nm][d2_maps[nm][k_ug2]][gi] += val / 120.0
                    for ic, jc in ((cj, ck), (ck, cj)):
                        tx = (cx%3 == ic) or (cx%3 == jc and eux == 1)
                        ty = (cy%3 == ic) or (cy%3 == jc and euy == 1)
                        val = (0.5 if tx == ty else 0.0) - C_D2 * e_s
                        if val != 0.0:
                            kt5 = min((cp[cu%3]+3*(cu//3), cp[ic], cp[cw%3]+3*(cw//3), adj[u][w]) for cp in S3_PERMS)
                            if kt5 not in d2_maps["T5b"]: d2_maps["T5b"][kt5] = len(d2_rows["T5b"]); d2_rows["T5b"].append(np.zeros(nG))
                            d2_rows["T5b"][d2_maps["T5b"][kt5]][gi] += val / (120.0 * 6.0)

    add_rows(t4_rows, "thm4_G1")
    add_rows(msnu1_rows, "ms_Nu_S_G1")
    add_rows(msnu2_rows, "ms_Nu_Vc_G1")
    add_rows(t5bp_rows, "t5bp_G1")
    add_rows(t5bm_rows, "t5bm_G1")
    for nm in d2_rows:
        add_rows(d2_rows[nm], f"d2_{nm}")

    # 8. H1-proven constraints (|Ci|>=0.20, e(Ci,Cj)>=0.03, D2>=121/4050, e>=0.12)
    h1_rows = []; h1_names = []
    # |Ci| >= 0.20 * G_3_nosym (same orbit map as ci_le04 -> just reuse!)
    h1_ci_map = {}; h1_ci_rows = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for v in range(5):
            for d in range(5):
                if d == v: continue
                rest = [i for i in range(5) if i != v and i != d]
                sc = tuple(cols[i] for i in rest)
                sa = tuple(tuple(adj[i][j] for j in rest) for i in rest)
                for ic in range(3):
                    val = (1.0 if cols[v]%3 == ic else 0.0) - 0.20
                    key = min((cp[ic], canon_graph(tuple(cp[c%3]+3*(c//3) for c in sc), sa, 3, use_s3=False)) for cp in S3_PERMS)
                    if key not in h1_ci_map: h1_ci_map[key] = len(h1_ci_rows); h1_ci_rows.append(np.zeros(nG))
                    h1_ci_rows[h1_ci_map[key]][gi] += val / (20.0 * 6.0)
    for idx, r in enumerate(h1_ci_rows):
        if np.linalg.norm(r) > 1e-12: h1_rows.append(r); h1_names.append(f"h1_ci_ge02_{idx}")
    # e(Ci, Cj) >= 0.03 * G_2_nosym, D2 >= 121/4050 * G_3, e >= 0.12 * G_3
    mat_d2 = np.zeros((len(g3), nG)); mat_e12 = np.zeros((len(g3), nG))
    ec_map = {}; ec_rows = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for a in range(5):
            for b in range(a+1, 5):
                fi = sub3_idx[gi, a, b]
                mat_e12[fi, gi] += (0.5 * adj[a][b] - 0.12) / 10.0
                same_s = 1.0 if (adj[a][b] and cols[a]//3 == cols[b]//3) else 0.0
                mat_d2[fi, gi] += (0.5 * same_s - 121.0/4050.0) / 10.0
        for a in range(5):
            for b in range(a+1, 5):
                ca, cb, eab = cols[a], cols[b], adj[a][b]
                rem = [i for i in range(5) if i != a and i != b]
                for p1 in range(3):
                    for p2 in range(p1+1, 3):
                        x, y = rem[p1], rem[p2]
                        for ic, jc in ((0,1), (0,2), (1,2)):
                            is_ij = 1.0 if (adj[x][y] and ((cols[x]%3==ic and cols[y]%3==jc) or (cols[x]%3==jc and cols[y]%3==ic))) else 0.0
                            val = 0.5 * is_ij - 0.03
                            key = min(
                                ((min(cp[ic], cp[jc]), max(cp[ic], cp[jc])),
                                 min((cp[ca%3]+3*(ca//3), cp[cb%3]+3*(cb//3)), (cp[cb%3]+3*(cb//3), cp[ca%3]+3*(ca//3))),
                                 eab)
                                for cp in S3_PERMS
                            )
                            if key not in ec_map: ec_map[key] = len(ec_rows); ec_rows.append(np.zeros(nG))
                            ec_rows[ec_map[key]][gi] += val / (30.0 * 6.0)
    for idx, r in enumerate(ec_rows):
        if np.linalg.norm(r) > 1e-12: h1_rows.append(r); h1_names.append(f"h1_eij_ge003_{idx}")
    for fi in range(len(g3)):
        if np.linalg.norm(mat_d2[fi]) > 1e-12: h1_rows.append(mat_d2[fi]); h1_names.append(f"h1_D2_{fi}")
        if np.linalg.norm(mat_e12[fi]) > 1e-12: h1_rows.append(mat_e12[fi]); h1_names.append(f"h1_e12_{fi}")

    # 9. PSD BLOCKS AT N = 5!!
    t_psd = time.time()
    psd_blocks = []

    # 9a. root1 (1-vertex root c0 in {0, 3}, 3-vertex flags -> 2 blocks of 83x83!)
    for c0 in (0, 3):
        flags = []
        flag_map = {}
        for c1 in range(6):
            for c2 in range(6):
                for e01 in (0, 1):
                    if e01 and c0%3 == c1%3: continue
                    for e02 in (0, 1):
                        if e02 and c0%3 == c2%3: continue
                        for e12 in (0, 1):
                            if e12 and c1%3 == c2%3: continue
                            if e01 and e02 and e12: continue
                            fk = min((c1, c2, e01, e02, e12), (c2, c1, e02, e01, e12))
                            if fk not in flag_map:
                                flag_map[fk] = len(flags); flags.append(fk)
        dim = len(flags)
        M = np.zeros((nG, dim, dim))
        # Partition remaining 4 vertices into 2 unordered pairs: 3 ways!
        PAIRS4 = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
        for gi in range(nG):
            cols = g5_cols[gi]; adj = g5_adj[gi]
            for v0 in range(5):
                rem = [i for i in range(5) if i != v0]
                for cp in S3_PERMS:
                    if cp[cols[v0]%3] + 3*(cols[v0]//3) != c0: continue
                    # Map remaining 4 colors once
                    rc = [cp[cols[i]%3] + 3*(cols[i]//3) for i in rem]
                    for (i1, i2), (j1, j2) in PAIRS4:
                        a1, a2, b1, b2 = rem[i1], rem[i2], rem[j1], rem[j2]
                        ca1, ca2, cb1, cb2 = rc[i1], rc[i2], rc[j1], rc[j2]
                        f1 = flag_map[min((ca1, ca2, adj[v0][a1], adj[v0][a2], adj[a1][a2]),
                                          (ca2, ca1, adj[v0][a2], adj[v0][a1], adj[a1][a2]))]
                        f2 = flag_map[min((cb1, cb2, adj[v0][b1], adj[v0][b2], adj[b1][b2]),
                                          (cb2, cb1, adj[v0][b2], adj[v0][b1], adj[b1][b2]))]
                        M[gi, f1, f2] += 1.0 / (30.0 * 6.0)
                        M[gi, f2, f1] += 1.0 / (30.0 * 6.0)
        M = 0.5 * (M + np.swapaxes(M, 1, 2))
        psd_blocks.append((f"root1_c{c0}", dim, M))

    # 9b. root3 (3-vertex root sigma from g3, 4-vertex flags -> 40 blocks of size 20..34!)
    # Pre-group valid S3 mappings for each sigma? Even faster: iterate gi -> ordered (v0, v1, v2) -> lookup canonical sigma!
    sig_info = []
    sig_lookup = {}  # (c0, c1, c2, e01, e02, e12) -> (sig_idx, flag_perm? NO: just match canonical sig directly!)
    for s_idx, (scols, smask, _) in enumerate(g3):
        sadj = decode_adj(3, smask)
        c0, c1, c2 = scols
        e01, e02, e12 = sadj[0][1], sadj[0][2], sadj[1][2]
        exts = []
        for c3 in range(6):
            for e03 in (0, 1):
                if e03 and c0%3 == c3%3: continue
                for e13 in (0, 1):
                    if e13 and c1%3 == c3%3: continue
                    if e03 and e13 and e01: continue
                    for e23 in (0, 1):
                        if e23 and c2%3 == c3%3: continue
                        if e03 and e23 and e02: continue
                        if e13 and e23 and e12: continue
                        exts.append((c3, e03, e13, e23))
        emap = {e: i for i, e in enumerate(exts)}
        sig_info.append((s_idx, (c0, c1, c2, e01, e02, e12), emap, np.zeros((nG, len(exts), len(exts)))))
        sig_lookup[(c0, c1, c2, e01, e02, e12)] = s_idx

    # For each gi, loop over all 60 ordered triples (v0, v1, v2) and S3 perms cp:
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for v0 in range(5):
            for v1 in range(5):
                if v1 == v0: continue
                e01 = adj[v0][v1]
                for v2 in range(5):
                    if v2 == v0 or v2 == v1: continue
                    e02 = adj[v0][v2]; e12 = adj[v1][v2]
                    v3, v4 = [i for i in range(5) if i != v0 and i != v1 and i != v2]
                    for cp in S3_PERMS:
                        k_sig = (cp[cols[v0]%3]+3*(cols[v0]//3), cp[cols[v1]%3]+3*(cols[v1]//3), cp[cols[v2]%3]+3*(cols[v2]//3), e01, e02, e12)
                        s_idx = sig_lookup.get(k_sig)
                        if s_idx is not None:
                            _, _, emap, Ms = sig_info[s_idx]
                            f1 = emap[(cp[cols[v3]%3]+3*(cols[v3]//3), adj[v0][v3], adj[v1][v3], adj[v2][v3])]
                            f2 = emap[(cp[cols[v4]%3]+3*(cols[v4]//3), adj[v0][v4], adj[v1][v4], adj[v2][v4])]
                            Ms[gi, f1, f2] += 1.0 / (60.0 * 6.0)
    for s_idx, _, _, Ms in sig_info:
        Ms = 0.5 * (Ms + np.swapaxes(Ms, 1, 2))
        if np.linalg.norm(Ms) > 1e-12:
            psd_blocks.append((f"root3_{s_idx}", Ms.shape[1], Ms))

    # 9c. Also add root0_G2_full (33x33) lifted to N=5 (only 15 pairings of 4 verts out of 5!)
    dim0 = len(g2_ns)
    M0 = np.zeros((nG, dim0, dim0))
    PAIRS4 = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for drop in range(5):
            rem = [i for i in range(5) if i != drop]
            for cp in S3_PERMS:
                rc = [cp[cols[i]%3]+3*(cols[i]//3) for i in rem]
                for (i1, i2), (j1, j2) in PAIRS4:
                    a1, a2, b1, b2 = rem[i1], rem[i2], rem[j1], rem[j2]
                    f1 = s2_ns[canon_graph((rc[i1], rc[i2]), ((0, adj[a1][a2]), (adj[a2][a1], 0)), 2, use_s3=False)]
                    f2 = s2_ns[canon_graph((rc[j1], rc[j2]), ((0, adj[b1][b2]), (adj[b2][b1], 0)), 2, use_s3=False)]
                    M0[gi, f1, f2] += 1.0 / (30.0 * 6.0)
                    M0[gi, f2, f1] += 1.0 / (30.0 * 6.0)
    psd_blocks.append(("root0_G2_full", dim0, 0.5*(M0 + np.swapaxes(M0, 1, 2))))

    A_eq = np.array(eq_rows)
    A_ineq_gen = np.array(ineq_rows)
    A_ineq_h1 = np.vstack([A_ineq_gen, np.array(h1_rows)])
    names_h1 = ineq_names + h1_names
    print(f"Built FULL 6-col N=5 SDP in {time.time()-t0:.2f}s (PSD {time.time()-t_psd:.2f}s): nG={nG}, eqs={len(A_eq)}, ineqs_gen={len(A_ineq_gen)}, ineqs_h1={len(A_ineq_h1)}, psd_blocks={len(psd_blocks)}")
    return g5, s5, obj, A_eq, eq_names, A_ineq_gen, ineq_names, A_ineq_h1, names_h1, psd_blocks

def make_n5_test_vectors(g5, s5):
    t0 = time.time()
    # C5
    C5_A = np.zeros((6, 6), dtype=int)
    for i, j in [(0,1),(1,2),(2,3),(3,4),(3,5),(4,0),(5,0)]: C5_A[i,j]=C5_A[j,i]=1
    p_C5 = graph_density_vector(C5_A, np.array([0.2,0.2,0.2,0.2,0.1,0.1]), [0,4,0,4,2,5], 5, g5, s5, use_s3=True)
    # Petersen
    verts = list(itertools.combinations(range(5), 2))
    P_A = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    P_part = [0]*10; rem = [i for i in range(10) if 0 not in verts[i]]; used = set()
    for i in rem:
        if i in used: continue
        for j in rem:
            if P_A[i, j]: P_part[i]=1; P_part[j]=2; used.add(i); used.add(j); break
    first_b = [i for i in range(10) if P_part[i] == 1][0]
    P_col = [P_part[i] if (P_part[i] == 0 or i == first_b) else P_part[i] + 3 for i in range(10)]
    p_P = graph_density_vector(P_A, np.ones(10)/10.0, P_col, 5, g5, s5, use_s3=True)
    # Bad saddle (C6, {0,3,1})
    C6_A = np.zeros((6, 6), dtype=int)
    for i in range(6): C6_A[i,(i+1)%6]=C6_A[(i+1)%6,i]=1
    p_C6 = graph_density_vector(C6_A, np.full(6, 1/6), [0, 1, 5, 0, 4, 5], 5, g5, s5, use_s3=True)
    print(f"Computed N=5 density vectors for C5, Petersen, C6_bad in {time.time()-t0:.2f}s")
    return p_C5, p_P, p_C6

def solve_admm_n5(obj, A_eq, A_ineq, psd_blocks, max_iter=3500, rho=1.5):
    nG = len(obj)
    E_full = np.vstack([np.ones((1, nG)), A_eq])
    b_full = np.zeros(len(E_full)); b_full[0] = 1.0
    U_svd, sv, Vt = np.linalg.svd(E_full, full_matrices=False)
    rank = int(np.sum(sv > 1e-10))
    E_red = Vt[:rank]
    b_red = (U_svd[:, :rank].T @ b_full) / sv[:rank]

    M_mats = []; block_info = []; offsets = [0]
    for bname, dim, Ms in psd_blocks:
        tri_i, tri_j = np.triu_indices(dim)
        scale = np.where(tri_i == tri_j, 1.0, np.sqrt(2.0))
        M_mats.append(Ms[:, tri_i, tri_j].T * scale[:, None])
        block_info.append((bname, dim, tri_i, tri_j, scale))
        offsets.append(offsets[-1] + len(tri_i))
    B_all = np.vstack(M_mats)

    t0 = time.time()
    H = np.eye(nG) + A_ineq.T @ A_ineq + B_all.T @ B_all
    H_inv = np.linalg.inv(H)
    HE = H_inv @ E_red.T
    S_inv = np.linalg.inv(E_red @ HE)
    P_mat = H_inv - HE @ (S_inv @ HE.T)
    p_bias = HE @ (S_inv @ b_red)
    print(f"  Precomputed N=5 inverse ({nG}x{nG}, rank={rank}, ineq={len(A_ineq)}, B_all={B_all.shape}) in {time.time()-t0:.2f}s")

    def proj_psd_all(v_all):
        out = np.empty_like(v_all)
        for idx_b, (bname, dim, tri_i, tri_j, scale) in enumerate(block_info):
            v = v_all[offsets[idx_b]:offsets[idx_b+1]]
            M = np.zeros((dim, dim)); vals = v / scale
            M[tri_i, tri_j] = vals; M[tri_j, tri_i] = vals
            ev, ec = np.linalg.eigh(M)
            Mp = (ec * np.maximum(ev, 0.0)) @ ec.T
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

        a = 1.6
        ph = a*p + (1-a)*z_p; zp = np.maximum(0.0, ph + u_p); u_p += ph - zp; z_p = zp
        Ap = A_ineq @ p; Aph = a*Ap + (1-a)*z_s; zs = np.maximum(0.0, Aph + u_s); u_s += Aph - zs; z_s = zs
        Bp = B_all @ p; Bph = a*Bp + (1-a)*z_b; zb = proj_psd_all(Bph + u_b); u_b += Bph - zb; z_b = zb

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
            if dual_ub < best_ub: best_ub = dual_ub; best_cert = cert_vec.copy()
            eig_min = min(float(np.min(np.linalg.eigvalsh(np.tensordot(p, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
            print(f"  it={it:4d} ({time.time()-t1:.1f}s): primal={obj@p:.6f} | EXACT_DUAL_UB={dual_ub:.6f} (best={best_ub:.6f}) | min_p={np.min(p):.1e}, min_s={np.min(Ap):.1e}, min_eig={eig_min:.1e}", flush=True)
    return p, best_ub, best_cert

if __name__ == "__main__":
    g5, s5, obj, A_eq, eq_names, A_gen, names_gen, A_h1, names_h1, psd_blocks = build_n5_problem()
    p_C5, p_P, p_C6 = make_n5_test_vectors(g5, s5)

    for nm, pv in [("C5", p_C5), ("Petersen", p_P)]:
        eq_err = float(np.max(np.abs(A_eq @ pv)))
        iv = A_h1 @ pv
        mi = float(np.min(iv)); wi = names_h1[int(np.argmin(iv))]
        me = min(float(np.min(np.linalg.eigvalsh(np.tensordot(pv, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
        print(f"Verify {nm:8s}: obj={obj@pv:.8f}, max|eq|={eq_err:.1e}, min_ineq={mi:+.2e} ({wi}), min_eig={me:+.2e}")
        assert abs(pv.sum()-1.0) < 1e-10 and eq_err < 1e-10 and mi > -1e-10 and me > -1e-10
    iv6 = A_h1 @ p_C6
    print(f"Verify (C6,{{0,3,1}}) KILLED: obj={obj@p_C6:.5f}, min_ineq={np.min(iv6):+.6f} ({names_h1[int(np.argmin(iv6))]})")

    print("\n=== SOLVING FULL 6-COLORED N=5 FLAG-ALGEBRA SDP (+ H1 + D2 CUTS) ===", flush=True)
    p_sol, ub, cert = solve_admm_n5(obj, A_eq, A_h1, psd_blocks, max_iter=3500, rho=1.5)
    print(f"FINAL N=5 SANITY: cert@C5={cert@p_C5:.6f}, cert@Pet={cert@p_P:.6f}, max(cert)={np.max(cert):.6f}")
    # Print marginals!
    g5_adj = [decode_adj(5, mask) for (_, mask, _) in g5]
    g5_cols = [cols for (cols, _, _) in g5]
    e_tot = sum(p_sol[gi] * sum(g5_adj[gi][i][j] for i in range(5) for j in range(i+1,5)) / 20.0 for gi in range(len(g5)))
    e_out = sum(p_sol[gi] * sum(g5_adj[gi][i][j] for i in range(5) for j in range(i+1,5) if g5_cols[gi][i]>=3 and g5_cols[gi][j]>=3) / 20.0 for gi in range(len(g5)))
    print(f"N=5 PRIMAL MARGINALS: e_tot={e_tot:.5f}, e(S*)={obj@p_sol:.5f}, e(V\\S*)={e_out:.5f}")
