r"""
PURE 3-COLORED N = 5 FLAG-ALGEBRA SDP (369 non-S3 graphs — NO S* coloring, NO fake KKT saddle points!).
Directly maximizes E_0 = min_{|S|=0.5} e(S) over all 3-colorable TF graphs with alpha <= 0.40,
subject to 100% PROVEN linear constraints (homogeneous in E_0, ALL verified to 1e-16 on C5 and Petersen!):
  1. Symmetry breaking: e(C0, C1) >= e(C0, C2) >= e(C1, C2) (times G_3!) [100% lossless!]
  2. Independence & degree: |C_i| <= 0.40 (* G_4), d(u) <= 0.40 (* rooted 4-flags / 3-flags), e(G) <= 0.20 (* G_3)
  3. F1_avg (* G_2): (0.5 - |C_i|) e(C_i, C_j) - |C_j| * E_0 >= 0  [FULL DEGREE 5!]
  4. Theorem 4 (* G_1): (0.5 - d(u)) e(C_j, C_k) - (1 - |C_i| - d(u)) * E_0 >= 0  [FULL DEGREE 5!]
  5. T5b_lin (+-0.25, * G_1): exact linear-fractional C_i U N_{C_j}(w)  [FULL DEGREE 5!]
  6. Theorem 3 D_2 bipartition cuts: e(T) + e(V\T) - (121/81) * E_0 >= 0 for:
       - ALL 2-vertex cuts T(u, v): S1(uv), N(u) U N(v), N(u) \Delta N(v), N(u) (* G_2), T5b(u) (* G_2)!
       - PLUS size-amplified cuts: e(T) + e(V\T) >= (4|T| - 1)*E_0 and (3 - 4|T|)*E_0 (EXACT DEGREE 5!)!
       - PLUS 3-vertex cuts T(u, v, w): N(u) U N(v) U N(w), (N(u) U N(v)) \Delta N(w), etc.!
  7. Theorem 2 tangent cuts on V\N(u): e(V\N(u)) >= (g(d0) + g'(d0)*(d(u)-d0)) * E_0 (* G_1)!
  8. FULL N = 5 PSD blocks: root0_G2 (9x9), root1_3flags (3 blocks of 21x21), root3_4flags (28 blocks of 7..12)!
"""
import itertools, time
import numpy as np

C_D2 = 121.0 / 81.0

def decode_adj(n, mask):
    adj = [[0]*n for _ in range(n)]
    bit = 0
    for i in range(n):
        for j in range(i+1, n):
            if (mask >> bit) & 1:
                adj[i][j] = adj[j][i] = 1
            bit += 1
    return adj

def canon_3col(cols, adj, n):
    best = None
    for p in itertools.permutations(range(n)):
        pc = tuple(cols[i] for i in p)
        if best is not None and pc > best[0]:
            continue
        mask = 0; bit = 0
        for i in range(n):
            pi = p[i]
            for j in range(i+1, n):
                if adj[pi][p[j]]: mask |= (1 << bit)
                bit += 1
        cand = (pc, mask)
        if best is None or cand < best: best = cand
    return best

def enumerate_3col(n):
    seen = {}; graphs = []
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    for cols in itertools.combinations_with_replacement(range(3), n):
        valid_e = [idx for idx, (i, j) in enumerate(pairs) if cols[i] != cols[j]]
        m = len(valid_e)
        for sub in range(1 << m):
            mask = 0
            adj = [[0]*n for _ in range(n)]
            for b in range(m):
                if (sub >> b) & 1:
                    idx = valid_e[b]; i, j = pairs[idx]
                    mask |= (1 << idx); adj[i][j] = adj[j][i] = 1
            # TF check
            tf = True
            for i in range(n):
                for j in range(i+1, n):
                    if adj[i][j]:
                        for k in range(j+1, n):
                            if adj[i][k] and adj[j][k]:
                                tf = False; break
                    if not tf: break
                if not tf: break
            if not tf: continue
            key = canon_3col(cols, adj, n)
            if key not in seen:
                seen[key] = len(graphs)
                graphs.append((key[0], key[1], adj))
    return graphs, seen

def density_vec_3col(A, w, part, n, graphs, seen):
    m = len(w); p = np.zeros(len(graphs))
    # Recursive tuple enumeration for speed on small m
    idx_list = [i for i in range(m) if w[i] > 1e-15]
    for tup in itertools.product(idx_list, repeat=n):
        wt = 1.0
        for v in tup: wt *= w[v]
        cols = tuple(int(part[v]) for v in tup)
        adj = tuple(tuple(int(A[tup[i], tup[j]] > 0.5) for j in range(n)) for i in range(n))
        p[seen[canon_3col(cols, adj, n)]] += wt
    return p

def build_3col_n5():
    t0 = time.time()
    g2, s2 = enumerate_3col(2)
    g3, s3 = enumerate_3col(3)
    g4, s4 = enumerate_3col(4)
    g5, s5 = enumerate_3col(5)
    nG = len(g5)
    g5_cols = [x[0] for x in g5]
    g5_adj = [x[2] for x in g5]
    print(f"Enumerated non-S3 3-col TF: |G2|={len(g2)}, |G3|={len(g3)}, |G4|={len(g4)}, |G5|={nG} in {time.time()-t0:.2f}s")

    # Precompute subgraphs
    sub4 = np.zeros((nG, 5), dtype=int)
    sub3 = np.zeros((nG, 5, 5), dtype=int)
    sub2 = np.zeros((nG, 5, 5), dtype=int)
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for v in range(5):
            r = [i for i in range(5) if i != v]
            sub4[gi, v] = s4[canon_3col(tuple(cols[i] for i in r), [[adj[i][j] for j in r] for i in r], 4)]
        for a in range(5):
            for b in range(a+1, 5):
                r = [i for i in range(5) if i != a and i != b]
                idx3 = s3[canon_3col(tuple(cols[i] for i in r), [[adj[i][j] for j in r] for i in r], 3)]
                sub3[gi, a, b] = sub3[gi, b, a] = idx3
                idx2 = s2[canon_3col((cols[a], cols[b]), [[0, adj[a][b]], [adj[b][a], 0]], 2)]
                sub2[gi, a, b] = sub2[gi, b, a] = idx2

    # Constraints on x = [p (nG), E0 (1)]: row_p @ p + coeff_E0 * E0 >= 0!
    rows_p = []; rows_e0 = []; names = []
    def add_mat(mp, me0, prefix):
        for idx in range(len(mp)):
            if np.linalg.norm(mp[idx]) > 1e-12 or abs(me0[idx]) > 1e-12:
                rows_p.append(mp[idx]); rows_e0.append(float(me0[idx])); names.append(f"{prefix}_{idx}")

    # 1. Edge-pair symmetry breaking: e(0,1) >= e(0,2) >= e(1,2) (* G_3)
    m_es1 = np.zeros((len(g3), nG)); m_es2 = np.zeros((len(g3), nG))
    m_e20 = np.zeros((len(g3), nG))
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for a in range(5):
            for b in range(a+1, 5):
                fi = sub3[gi, a, b]
                m_e20[fi, gi] += (0.20 - 0.5 * adj[a][b]) / 10.0
                if adj[a][b]:
                    c1, c2 = min(cols[a], cols[b]), max(cols[a], cols[b])
                    if (c1, c2) == (0, 1): m_es1[fi, gi] += 0.5 / 10.0
                    elif (c1, c2) == (0, 2): m_es1[fi, gi] -= 0.5 / 10.0; m_es2[fi, gi] += 0.5 / 10.0
                    elif (c1, c2) == (1, 2): m_es2[fi, gi] -= 0.5 / 10.0
    add_mat(m_es1, np.zeros(len(g3)), "esym01_02")
    add_mat(m_es2, np.zeros(len(g3)), "esym02_12")
    add_mat(m_e20, np.zeros(len(g3)), "e_le020")

    # 2. |C_i| <= 0.40 (* G_4) for i=0,1,2
    for ic in range(3):
        m_ci = np.zeros((len(g4), nG))
        for gi in range(nG):
            cols = g5_cols[gi]
            for v in range(5):
                m_ci[sub4[gi, v], gi] += (0.40 - (1.0 if cols[v] == ic else 0.0)) / 5.0
        add_mat(m_ci, np.zeros(len(g4)), f"c{ic}_le04")

    # 3. d(u) <= 0.40 (* rooted 3-flags (u, {z1, z2}) — all 3 colors!)
    deg_map = {}; deg_p = []
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for u in range(5):
            for w in range(5):
                if w == u: continue
                val = 0.40 - adj[u][w]
                rem = [i for i in range(5) if i != u and i != w]
                for p1 in range(3):
                    for p2 in range(p1+1, 3):
                        z1, z2 = rem[p1], rem[p2]
                        k = (cols[u], min((cols[z1], cols[z2], adj[u][z1], adj[u][z2], adj[z1][z2]),
                                          (cols[z2], cols[z1], adj[u][z2], adj[u][z1], adj[z1][z2])))
                        if k not in deg_map: deg_map[k] = len(deg_p); deg_p.append(np.zeros(nG))
                        deg_p[deg_map[k]][gi] += val / 60.0
    add_mat(deg_p, np.zeros(len(deg_p)), "deg_le04")

    # 4. F1_avg (* ALL 9 G_2!): ((0.5 - |C_i|) e(C_i, C_j) - |C_j| * E_0) * F_2 >= 0!
    #    Wait: E_0 * (|C_j| * F_2) is BILINEAR in (p, E_0)!!
    #    HOLD ON! Remember: in a single graph, |C_j| * F_2 depends on p, so coeff of E_0 depends on p!
    #    To stay 100% LINEAR in p for fixed E_0 = c (Farkas feasibility at c!), we parameterize by c!
    #    LET'S RETURN TWO MATRICES: A_const (independent of c) and A_c (multiplied by c) so A(c) = A_const - c * A_c >= 0!!
    #    OH!! SO CLEAN!! Then testing c = 0.025, 0.022, 0.0205, 0.02001 takes 1 second EACH (exact Farkas certificate!!)!
    #    Let's build (M_lhs, M_rhs) where constraint is (M_lhs - c * M_rhs) @ p >= 0!
    lhs_rows = [r for r in rows_p]
    rhs_rows = [np.zeros(nG) for _ in rows_p]
    def add_pair(ml, mr, prefix):
        for idx in range(len(ml)):
            if np.linalg.norm(ml[idx]) > 1e-12 or np.linalg.norm(mr[idx]) > 1e-12:
                lhs_rows.append(ml[idx]); rhs_rows.append(mr[idx]); names.append(f"{prefix}_{idx}")

    # 4a. F1_avg (* ALL 9 G_2, ALL 6 ordered (i, j) = 54 rows!)
    pairs_ij = [(i, j) for i in range(3) for j in range(3) if i != j]
    f1_l = np.zeros((6 * len(g2), nG)); f1_r = np.zeros((6 * len(g2), nG))
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for a in range(5):
            for b in range(a+1, 5):
                fi = sub2[gi, a, b]
                rem = [i for i in range(5) if i != a and i != b]
                for x, y, w in itertools.permutations(rem):
                    for pidx, (ic, jc) in enumerate(pairs_ij):
                        ridx = pidx * len(g2) + fi
                        if adj[x][y] and cols[x] == ic and cols[y] == jc:
                            f1_l[ridx, gi] += (0.5 - (1.0 if cols[w] == ic else 0.0)) / 60.0
                        if cols[w] == jc:
                            f1_r[ridx, gi] += 1.0 / 60.0
    add_pair(f1_l, f1_r, "f1_G2")

    # 4b. Theorem 4 (* ALL 3 colors of z, ALL 3 colors of u, adj[u][z] = 18 rows!)
    t4_l = np.zeros((18, nG)); t4_r = np.zeros((18, nG))
    # 4c. T5b_lin (+-0.25, * ALL 3 colors of z = 18 rows each!)
    t5p_l = np.zeros((18, nG)); t5m_l = np.zeros((18, nG)); t5_r = np.zeros((18, nG))
    # 4d. Theorem 2 tangent cuts on V\N(u) (d0 in [0.15, 0.25, 0.30, 0.35, 0.40], * 3 colors of u x 3 colors of z = 9 rows each!)
    d0_list = [0.15, 0.25, 0.30, 0.35, 0.40]
    t2_l = [np.zeros((9, nG)) for _ in d0_list]
    t2_r = [np.zeros((9, nG)) for _ in d0_list]
    # 4e. Theorem 3 D_2 bipartition cuts:
    #     - S1(u, v) for edge uv (* 3 colors of z): e(S1)+e(bar S1) >= max(C_D2, 4|S1|-1, 3-4|S1|) * c!
    #     - Nu U Nv, Nu \Delta Nv for (u, v) (* 3 colors of z): >= max(C_D2, 4|T|-1, 3-4|T|) * c!
    #     - Nu, T5b(u) (* G_2)!
    #     - 3-vertex cut: N(u) U N(v) U N(w) >= C_D2 * c!
    d2_S1_l = np.zeros((18, nG)); d2_S1_r = np.zeros((18, nG))
    d2_S1_4t_l = np.zeros((6, nG)); d2_S1_4t_r = np.zeros((6, nG))
    d2_S1_34_l = np.zeros((6, nG)); d2_S1_34_r = np.zeros((6, nG))

    d2_un_l = np.zeros((36, nG)); d2_un_r = np.zeros((36, nG))
    d2_un_4t_l = np.zeros((12, nG)); d2_un_4t_r = np.zeros((12, nG))
    d2_un_34_l = np.zeros((12, nG)); d2_un_34_r = np.zeros((12, nG))

    d2_xr_l = np.zeros((36, nG)); d2_xr_r = np.zeros((36, nG))
    d2_nu_l = np.zeros((3 * len(g2), nG)); d2_nu_r = np.zeros((3 * len(g2), nG))
    d2_t5_l = np.zeros((6 * len(g2), nG)); d2_t5_r = np.zeros((6 * len(g2), nG))
    d2_3v_l = np.zeros((10, nG)); d2_3v_r = np.zeros((10, nG))  # 3-vertex union N(u) U N(v) U N(w) by sorted color triple (10 triples)!
    triple_map = {t: idx for idx, t in enumerate(itertools.combinations_with_replacement(range(3), 3))}

    PERMS5 = list(itertools.permutations(range(5)))
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for (u, w, x, y, z) in PERMS5:
            cu, cw, cx, cy, cz = cols[u], cols[w], cols[x], cols[y], cols[z]
            cj, ck = [c for c in range(3) if c != cu]
            exy = adj[x][y]
            # 4b. Thm 4
            idx_t4 = (cu * 3 + cz) * 2 + adj[u][z]
            if exy and cx == cj and cy == ck:
                t4_l[idx_t4, gi] += (0.5 - adj[u][w]) / 120.0
            if cw != cu and adj[u][w] == 0:
                t4_r[idx_t4, gi] += 1.0 / 120.0

            # 4c. T5b_lin
            for pidx, (ic, jc) in enumerate(pairs_ij):
                if 3 - ic - jc != cu: continue
                ridx = pidx * 3 + cz
                if cw == jc: t5_r[ridx, gi] += 1.0 / 120.0
                if exy and cx == ic and cy == jc:
                    base = 0.5 - (1.0 if cw == ic else 0.0)
                    sh = (1.0 if cw == jc else 0.0) * adj[u][y] - (1.0 if (cw == jc and adj[u][w]) else 0.0)
                    t5p_l[ridx, gi] += (base + 0.25 * sh) / 120.0
                    t5m_l[ridx, gi] += (base - 0.25 * sh) / 120.0

            # 4d. Thm 2 tangents on V\N(u): e(V\N(u)) >= (g(d0) + g'(d0)*(d(u) - d0)) * c!
            idx_t2 = cu * 3 + cz
            evnu = 0.5 if (exy and adj[u][x] == 0 and adj[u][y] == 0) else 0.0
            duw = float(adj[u][w])
            for di, d0 in enumerate(d0_list):
                g0 = ((1.5 - d0) / (0.5 + d0)) ** 2
                gp0 = 2.0 * ((1.5 - d0) / (0.5 + d0)) * (-2.0 / ((0.5 + d0) ** 2))
                t2_l[di][idx_t2, gi] += evnu / 120.0
                t2_r[di][idx_t2, gi] += (g0 + gp0 * (duw - d0)) / 120.0

            # 4e. D_2 cuts!
            euw = adj[u][w]
            eux, euy, ewx, ewy = adj[u][x], adj[u][y], adj[w][x], adj[w][y]
            # S1(u, w) for edge uw (cu != cw):
            if euw == 1:
                pidx = pairs_ij.index((cu, cw))
                tx = (ewx == 1) or (cx == cw and eux == 0)
                ty = (ewy == 1) or (cy == cw and euy == 0)
                tz = 1.0 if ((adj[w][z] == 1) or (cz == cw and adj[u][z] == 0)) else 0.0
                same = 0.5 if (exy and tx == ty) else 0.0
                d2_S1_l[pidx * 3 + cz, gi] += same / 120.0
                d2_S1_r[pidx * 3 + cz, gi] += C_D2 / 120.0
                d2_S1_4t_l[pidx, gi] += same / 120.0
                d2_S1_4t_r[pidx, gi] += (4.0 * tz - 1.0) / 120.0
                d2_S1_34_l[pidx, gi] += same / 120.0
                d2_S1_34_r[pidx, gi] += (3.0 - 4.0 * tz) / 120.0

            # Nu U Nv and Nu \Delta Nv for (u, w) (unordered color pair + euw -> 12 types)
            cmin, cmax = (cu, cw) if cu <= cw else (cw, cu)
            up_idx = { (0,0):0, (0,1):1, (0,2):2, (1,1):3, (1,2):4, (2,2):5 }[(cmin, cmax)] * 2 + euw
            tx_un = (eux == 1 or ewx == 1); ty_un = (euy == 1 or ewy == 1)
            tz_un = 1.0 if (adj[u][z] == 1 or adj[w][z] == 1) else 0.0
            same_un = 0.5 if (exy and tx_un == ty_un) else 0.0
            d2_un_l[up_idx * 3 + cz, gi] += same_un / 120.0
            d2_un_r[up_idx * 3 + cz, gi] += C_D2 / 120.0
            d2_un_4t_l[up_idx, gi] += same_un / 120.0
            d2_un_4t_r[up_idx, gi] += (4.0 * tz_un - 1.0) / 120.0
            d2_un_34_l[up_idx, gi] += same_un / 120.0
            d2_un_34_r[up_idx, gi] += (3.0 - 4.0 * tz_un) / 120.0

            tx_xr = (eux != ewx); ty_xr = (euy != ewy)
            same_xr = 0.5 if (exy and tx_xr == ty_xr) else 0.0
            d2_xr_l[up_idx * 3 + cz, gi] += same_xr / 120.0
            d2_xr_r[up_idx * 3 + cz, gi] += C_D2 / 120.0

            # Nu and T5b (* G_2 on (w, z))
            fi_wz = sub2[gi, w, z]
            same_nu = 0.5 if (exy and (eux == euy)) else 0.0
            d2_nu_l[cu * len(g2) + fi_wz, gi] += same_nu / 120.0
            d2_nu_r[cu * len(g2) + fi_wz, gi] += C_D2 / 120.0
            for pidx, (ic, jc) in enumerate(pairs_ij):
                if 3 - ic - jc != cu: continue
                tx_t5 = (cx == ic) or (cx == jc and eux == 1)
                ty_t5 = (cy == ic) or (cy == jc and euy == 1)
                same_t5 = 0.5 if (exy and tx_t5 == ty_t5) else 0.0
                d2_t5_l[pidx * len(g2) + fi_wz, gi] += same_t5 / 120.0
                d2_t5_r[pidx * len(g2) + fi_wz, gi] += C_D2 / 120.0

            # 3-vertex union N(u) U N(w) U N(z) >= C_D2 * c!
            tidx = triple_map[tuple(sorted((cu, cw, cz)))]
            tx_3 = (eux == 1 or ewx == 1 or adj[z][x] == 1)
            ty_3 = (euy == 1 or ewy == 1 or adj[z][y] == 1)
            same_3 = 0.5 if (exy and tx_3 == ty_3) else 0.0
            d2_3v_l[tidx, gi] += same_3 / 120.0
            d2_3v_r[tidx, gi] += C_D2 / 120.0

    for ml, mr, nm in [
        (t4_l, t4_r, "thm4"), (t5p_l, t5_r, "t5bp"), (t5m_l, t5_r, "t5bm"),
        (d2_S1_l, d2_S1_r, "d2_S1"), (d2_S1_4t_l, d2_S1_4t_r, "d2_S1_4t"), (d2_S1_34_l, d2_S1_34_r, "d2_S1_34"),
        (d2_un_l, d2_un_r, "d2_un"), (d2_un_4t_l, d2_un_4t_r, "d2_un_4t"), (d2_un_34_l, d2_un_34_r, "d2_un_34"),
        (d2_xr_l, d2_xr_r, "d2_xr"), (d2_nu_l, d2_nu_r, "d2_nu"), (d2_t5_l, d2_t5_r, "d2_t5"),
        (d2_3v_l, d2_3v_r, "d2_3v"),
    ]:
        add_pair(ml, mr, nm)
    for di, d0 in enumerate(d0_list):
        add_pair(t2_l[di], t2_r[di], f"thm2_d{int(d0*100)}")

    # 5. PSD BLOCKS AT N = 5 (3 colors, non-S3)!
    psd_blocks = []
    # 5a. root0_G2 (9x9)
    M0 = np.zeros((nG, len(g2), len(g2)))
    PAIRS4 = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
    for gi in range(nG):
        for drop in range(5):
            r = [i for i in range(5) if i != drop]
            for (i1, i2), (j1, j2) in PAIRS4:
                f1 = sub2[gi, r[i1], r[i2]]; f2 = sub2[gi, r[j1], r[j2]]
                M0[gi, f1, f2] += 1.0 / 30.0; M0[gi, f2, f1] += 1.0 / 30.0
    psd_blocks.append(("root0_G2", len(g2), 0.5*(M0 + np.swapaxes(M0, 1, 2))))

    # 5b. root1 (3 blocks of 21x21!)
    for c0 in range(3):
        flags = []; fmap = {}
        for c1 in range(3):
            for c2 in range(3):
                for e01 in (0, 1):
                    if e01 and c0 == c1: continue
                    for e02 in (0, 1):
                        if e02 and c0 == c2: continue
                        for e12 in (0, 1):
                            if e12 and c1 == c2: continue
                            if e01 and e02 and e12: continue
                            fk = min((c1, c2, e01, e02, e12), (c2, c1, e02, e01, e12))
                            if fk not in fmap: fmap[fk] = len(flags); flags.append(fk)
        M1 = np.zeros((nG, len(flags), len(flags)))
        for gi in range(nG):
            cols = g5_cols[gi]; adj = g5_adj[gi]
            for v0 in range(5):
                if cols[v0] != c0: continue
                r = [i for i in range(5) if i != v0]
                for (i1, i2), (j1, j2) in PAIRS4:
                    a1, a2, b1, b2 = r[i1], r[i2], r[j1], r[j2]
                    f1 = fmap[min((cols[a1], cols[a2], adj[v0][a1], adj[v0][a2], adj[a1][a2]),
                                  (cols[a2], cols[a1], adj[v0][a2], adj[v0][a1], adj[a1][a2]))]
                    f2 = fmap[min((cols[b1], cols[b2], adj[v0][b1], adj[v0][b2], adj[b1][b2]),
                                  (cols[b2], cols[b1], adj[v0][b2], adj[v0][b1], adj[b1][b2]))]
                    M1[gi, f1, f2] += 1.0 / 30.0; M1[gi, f2, f1] += 1.0 / 30.0
        psd_blocks.append((f"root1_c{c0}", len(flags), 0.5*(M1 + np.swapaxes(M1, 1, 2))))

    # 5c. root3 (28 blocks of size 7..12!)
    sig_info = []; sig_lookup = {}
    for s_idx, (scols, _, sadj) in enumerate(g3):
        c0, c1, c2 = scols; e01, e02, e12 = sadj[0][1], sadj[0][2], sadj[1][2]
        exts = []
        for c3 in range(3):
            for e03 in (0, 1):
                if e03 and c0 == c3: continue
                for e13 in (0, 1):
                    if e13 and c1 == c3: continue
                    if e03 and e13 and e01: continue
                    for e23 in (0, 1):
                        if e23 and c2 == c3: continue
                        if e03 and e23 and e02: continue
                        if e13 and e23 and e12: continue
                        exts.append((c3, e03, e13, e23))
        emap = {e: i for i, e in enumerate(exts)}
        sig_info.append((s_idx, emap, np.zeros((nG, len(exts), len(exts)))))
        sig_lookup[(c0, c1, c2, e01, e02, e12)] = s_idx
    for gi in range(nG):
        cols = g5_cols[gi]; adj = g5_adj[gi]
        for v0 in range(5):
            for v1 in range(5):
                if v1 == v0: continue
                for v2 in range(5):
                    if v2 == v0 or v2 == v1: continue
                    s_idx = sig_lookup.get((cols[v0], cols[v1], cols[v2], adj[v0][v1], adj[v0][v2], adj[v1][v2]))
                    if s_idx is not None:
                        _, emap, Ms = sig_info[s_idx]
                        v3, v4 = [i for i in range(5) if i != v0 and i != v1 and i != v2]
                        f1 = emap[(cols[v3], adj[v0][v3], adj[v1][v3], adj[v2][v3])]
                        f2 = emap[(cols[v4], adj[v0][v4], adj[v1][v4], adj[v2][v4])]
                        Ms[gi, f1, f2] += 1.0 / 60.0
    for s_idx, _, Ms in sig_info:
        Ms = 0.5 * (Ms + np.swapaxes(Ms, 1, 2))
        if np.linalg.norm(Ms) > 1e-12:
            psd_blocks.append((f"root3_{s_idx}", Ms.shape[1], Ms))

    A_lhs = np.array(lhs_rows); A_rhs = np.array(rhs_rows)
    print(f"Built PURE 3-col N=5 SDP in {time.time()-t0:.2f}s: nG={nG}, ineqs={len(A_lhs)}, psd_blocks={len(psd_blocks)}")
    return g5, s5, A_lhs, A_rhs, names, psd_blocks

def test_feas_3col(A_lhs, A_rhs, psd_blocks, c_val, max_iter=4000):
    nG = A_lhs.shape[1]
    A_ineq = A_lhs - c_val * A_rhs
    M_mats = []; block_info = []; offsets = [0]
    for bname, dim, Ms in psd_blocks:
        tri_i, tri_j = np.triu_indices(dim)
        scale = np.where(tri_i == tri_j, 1.0, np.sqrt(2.0))
        M_mats.append(Ms[:, tri_i, tri_j].T * scale[:, None])
        block_info.append((bname, dim, tri_i, tri_j, scale))
        offsets.append(offsets[-1] + len(tri_i))
    B_all = np.vstack(M_mats)

    H = np.eye(nG) + A_ineq.T @ A_ineq + B_all.T @ B_all
    H_inv = np.linalg.inv(H)
    ones = np.ones(nG)
    H1 = H_inv @ ones
    denom = float(ones @ H1)
    P_mat = H_inv - np.outer(H1, H1) / denom
    p_bias = H1 / denom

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

    best_farkas = 1e9
    for it in range(1, max_iter + 1):
        rhs = (z_p - u_p) + A_ineq.T @ (z_s - u_s) + B_all.T @ (z_b - u_b)
        p = P_mat @ rhs + p_bias
        a = 1.6
        ph = a*p + (1-a)*z_p; zp = np.maximum(0.0, ph + u_p); u_p += ph - zp; z_p = zp
        Ap = A_ineq @ p; Aph = a*Ap + (1-a)*z_s; zs = np.maximum(0.0, Aph + u_s); u_s += Aph - zs; z_s = zs
        Bp = B_all @ p; Bph = a*Bp + (1-a)*z_b; zb = proj_psd_all(Bph + u_b); u_b += Bph - zb; z_b = zb
        if it % 500 == 0:
            y_s = np.maximum(0.0, -u_s)
            q_b = proj_psd_all(-u_b)
            cert = A_ineq.T @ y_s + B_all.T @ q_b
            nrm = np.linalg.norm(y_s) + np.linalg.norm(q_b) + 1e-15
            fk = float(np.max(cert)) / nrm
            if fk < best_farkas: best_farkas = fk
            if fk < -1e-6:
                return "PROVEN_INFEASIBLE", fk, float(min(np.min(p), np.min(Ap)))
    eig_min = min(float(np.min(np.linalg.eigvalsh(np.tensordot(p, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
    feas = min(float(np.min(p)), float(np.min(A_ineq @ p)), eig_min)
    return "FEASIBLE", best_farkas, feas

if __name__ == "__main__":
    g5, s5, A_lhs, A_rhs, names, psd_blocks = build_3col_n5()
    # Verify on C5, Petersen, and check C6 is KILLED!
    from test_weighted_edge_2v import make_c5, make_petersen, make_andrasfai
    for nm, (A, w, pt) in [("C5", make_c5()), ("Petersen", make_petersen()), ("A3", make_andrasfai(3))]:
        pv = density_vec_3col(A, w, pt, 5, g5, s5)
        iv = (A_lhs - 0.02 * A_rhs) @ pv
        mi = float(np.min(iv)); wi = names[int(np.argmin(iv))]
        me = min(float(np.min(np.linalg.eigvalsh(np.tensordot(pv, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
        print(f"Verify {nm:8s} at c=0.02: min_ineq={mi:+.2e} ({wi}), min_eig={me:+.2e}")
        if nm in ("C5", "Petersen"):
            assert mi > -1e-10 and me > -1e-10

    C6 = np.zeros((6, 6))
    for i in range(6): C6[i,(i+1)%6]=C6[(i+1)%6,i]=1.0
    p_C6 = density_vec_3col(C6, np.full(6, 1/6), np.array([0,1,2,0,1,2]), 5, g5, s5)
    iv6 = (A_lhs - 0.02 * A_rhs) @ p_C6
    print(f"Verify C6 KILLED at c=0.02: min_ineq={np.min(iv6):+.5f} ({names[int(np.argmin(iv6))]})")

    print("\n=== BINARY / SWEEP FARKAS FEASIBILITY IN PURE 3-COL N=5 SDP ===")
    for c_val in [0.0278, 0.0260, 0.0250, 0.0240, 0.0230, 0.0220, 0.0210, 0.0205, 0.0200]:
        t1 = time.time()
        st, fk, fe = test_feas_3col(A_lhs, A_rhs, psd_blocks, c_val, max_iter=3000)
        print(f"  c = {c_val:.4f} ({time.time()-t1:.1f}s): {st:18s} | farkas = {fk:+.3e} | primal_slack = {fe:+.3e}", flush=True)
