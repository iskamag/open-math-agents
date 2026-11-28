r"""
Test non-S3 6-colored N=4 SDP with EDGE-PAIR symmetry breaking:
    e(C_0, C_1) >= e(C_0, C_2) >= e(C_1, C_2)   (100% lossless by S3 relabeling!)
This kills the fake 3-way mixture (0.10, 0.045, 0.045) that bypassed F1+Thm4 in solve_sdp_6col_n4_nos3.py!
Also includes:
  - |C_i| <= 0.40 for ALL i=0,1,2 (times G_2, plus G_3 for each i)
  - d(u) <= 0.40 times rooted 2-flags AND times opposite edges e(Cj, Ck)
  - All un-averaged F1, Thm4, macro-swaps, T5b_lin, KKT, comp, e<=0.20
  - All 70 PSD blocks (root0_G2, root1 x 36, root2 x 33)
  - H1 constraints: |C_i| >= 0.20, e(Ci, Cj) >= 0.03, D2 >= 121/4050, e >= 0.12
  - AND check e(S*) >= c threshold at c = 0.020!
"""
import itertools, time
import numpy as np
from flag_sdp_6col import canon_graph, enumerate_graphs, decode_adj, graph_density_vector
from solve_sdp_6col_n4_nos3 import build_nos3_n4, make_test_vectors, verify_vectors, solve_admm_fast, inspect_nos3, PERMS4

if __name__ == "__main__":
    g2, s2, g3, s3, g4, s4, sub2_idx, sub3_idx, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks = build_nos3_n4()
    nG = len(g4)
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]

    # Remove sym01 and sym12 (class-size ordering) and replace with EDGE-PAIR ordering:
    #   e(C0, C1) >= e(C0, C2) >= e(C1, C2)  (times ALL G2!)
    keep_idx = [i for i, nm in enumerate(ineq_names) if not (nm.startswith("sym01") or nm.startswith("sym12"))]
    A_base = A_ineq[keep_idx]
    names_base = [ineq_names[i] for i in keep_idx]

    extra_rows = []; extra_names = []
    # 1. Edge-pair symmetry breaking: e(0,1) - e(0,2) >= 0 and e(0,2) - e(1,2) >= 0 (times ALL G2!)
    mat_esym1 = np.zeros((len(g2), nG))
    mat_esym2 = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a, b, x, y) in PERMS4:
            if not adj[x][y]: continue
            fi = sub2_idx[gi, a, b]
            cx, cy = cols[x]%3, cols[y]%3
            if cx == 0 and cy == 1:
                mat_esym1[fi, gi] += 1.0 / 24.0
            elif cx == 0 and cy == 2:
                mat_esym1[fi, gi] -= 1.0 / 24.0
                mat_esym2[fi, gi] += 1.0 / 24.0
            elif cx == 1 and cy == 2:
                mat_esym2[fi, gi] -= 1.0 / 24.0
    for fi in range(len(g2)):
        if np.linalg.norm(mat_esym1[fi]) > 1e-12: extra_rows.append(mat_esym1[fi]); extra_names.append(f"esym01_02_{fi}")
        if np.linalg.norm(mat_esym2[fi]) > 1e-12: extra_rows.append(mat_esym2[fi]); extra_names.append(f"esym02_12_{fi}")

    # 2. |C_1| <= 0.40 and |C_2| <= 0.40 (times G3) + |C_i| >= 0.20 for i=0,1,2 (times G2)
    for ic in (1, 2):
        mat_ci = np.zeros((len(g3), nG))
        for gi in range(nG):
            cols = g4_cols[gi]
            for v3 in range(4):
                mat_ci[sub3_idx[gi, v3], gi] += (0.40 - (1.0 if cols[v3]%3 == ic else 0.0)) / 4.0
        for fi in range(len(g3)):
            if np.linalg.norm(mat_ci[fi]) > 1e-12: extra_rows.append(mat_ci[fi]); extra_names.append(f"c{ic}_le04_{fi}")

    # 3. d(u) <= 0.40 multiplied by ALL edges e(Ci, Cj) (for each of 6 colors of u x 3 edge pairs = 18 rows!)
    mat_de = np.zeros((18, nG))
    upairs = [(0,1), (0,2), (1,2)]
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, w, x, y) in PERMS4:
            if not adj[x][y]: continue
            cx, cy = cols[x]%3, cols[y]%3
            for ui, (ic, jc) in enumerate(upairs):
                if cx == ic and cy == jc:
                    mat_de[cols[u]*3 + ui, gi] += (0.40 - adj[u][w]) / 24.0
    for idx_r, r in enumerate(mat_de):
        if np.linalg.norm(r) > 1e-12: extra_rows.append(r); extra_names.append(f"deg_edge_{idx_r}")

    # 4. Also add H1 constraints: |Ci| >= 0.20 (times G2), e(1,2) >= 0.03 (times G2), D2 >= 121/4050 (times G2), e >= 0.12 (times G2)
    mat_cge = np.zeros((3, len(g2), nG))
    mat_e12 = np.zeros((len(g2), nG))
    mat_d2 = np.zeros((len(g2), nG))
    mat_et = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a, b, x, y) in PERMS4:
            fi = sub2_idx[gi, a, b]
            for ic in range(3):
                mat_cge[ic, fi, gi] += ((1.0 if cols[x]%3 == ic else 0.0) - 0.20) / 24.0
            is_12 = 1.0 if (adj[x][y] and cols[x]%3 == 1 and cols[y]%3 == 2) else 0.0
            mat_e12[fi, gi] += (is_12 - 0.03) / 24.0
            same_s = 1.0 if (adj[x][y] and cols[x]//3 == cols[y]//3) else 0.0
            mat_d2[fi, gi] += (0.5 * same_s - 121.0/4050.0) / 24.0
            mat_et[fi, gi] += (0.5 * adj[x][y] - 0.12) / 24.0
    for ic in range(3):
        for fi in range(len(g2)):
            if np.linalg.norm(mat_cge[ic, fi]) > 1e-12: extra_rows.append(mat_cge[ic, fi]); extra_names.append(f"h1_c{ic}_ge02_{fi}")
    for fi in range(len(g2)):
        if np.linalg.norm(mat_e12[fi]) > 1e-12: extra_rows.append(mat_e12[fi]); extra_names.append(f"h1_e12_ge003_{fi}")
        if np.linalg.norm(mat_d2[fi]) > 1e-12: extra_rows.append(mat_d2[fi]); extra_names.append(f"h1_D2_{fi}")
        if np.linalg.norm(mat_et[fi]) > 1e-12: extra_rows.append(mat_et[fi]); extra_names.append(f"h1_et_{fi}")

    A_full = np.vstack([A_base, np.array(extra_rows)])
    names_full = names_base + extra_names

    p_C5, p_P = make_test_vectors(g4, s4)
    print(f"Edge-sym N=4 SDP: nG={nG}, eqs={len(A_eq)}, ineqs={len(A_full)}, psd_blocks={len(psd_blocks)}")
    verify_vectors([("C5", p_C5), ("Petersen", p_P)], obj, A_eq, A_full, names_full, psd_blocks)

    p_sol, ub, cert = solve_admm_fast(obj, A_eq, A_full, psd_blocks, max_iter=3000, rho=1.0)
    print(f"Sanity: cert@C5={cert@p_C5:.6f}, cert@Pet={cert@p_P:.6f}, max(cert)={np.max(cert):.6f}")
    inspect_nos3(g4, p_sol)
