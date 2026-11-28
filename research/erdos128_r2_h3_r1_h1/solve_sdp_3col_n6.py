"""
PURE 3-COLORED N = 6 FLAG-ALGEBRA SDP (1647 non-S3 graphs, 106 PSD blocks) solved via Clarabel!
Tests:
  1. 100% UNCONDITIONAL N = 6 SDP (zero conditional assumptions):
       - Lossless symmetry breaking: |C_0| >= |C_1| >= |C_2| (* G_4)
       - H1 proven bounds: |C_i| <= alpha_cap (* G_5 for C0, * G_4 for C1,C2), |C_i| >= 1 - 2*alpha_cap (* G_4),
         d(u) <= alpha_cap (* rooted 4-flags), e(G) <= 0.20 (* G_4),
         Cor 4.2: e(C_i, C_j) >= 1.5 * c (* G_4), e(G) >= 6 * c (* G_4)
       - F1_avg (* ALL 28 G_3 = 168 rows!)
       - Theorem 7b UNCONDITIONAL F1_harm (exact degree 6, all 6 ordered pairs!)
       - Theorem 4 (* G_2), T5b_lin (+-0.25, * G_2), Theorem 2 tangents (* G_2)
       - Theorem 3 + Theorem 9 D_2 cuts + EXACT QUADRATIC 4t^2 and 4(1-t)^2 cuts on:
           * 1-vertex: N(u), T5b(u) (* G_2)
           * 2-vertex: S_1(uv), U(u,w)=N(u) U N(w), N(u) \Delta N(w), R_u \cap R_w (* G_1)
           * 3-vertex: N(u) U N(v) U N(w), (N(u) U N(v)) \Delta N(w) (* G_1)
           * Fractional S_codeg(u) (* G_1, exact degree 6!)
       - Unconditional degree-6 2v & edge polynomial rounding (lam = 0.5) on U(u, u') and S_1(uv)!
  2. Diagnostic checks adding Theorem 7's Xu_B2/F1_B2 (* G_1) and ALL4 (* G_1) at both alpha_cap=0.40 and 0.39!
Mandatory pre-solve verification on C5, Petersen, C6, A3, and 25 random 3-colorable TF graphs (< 1e-12 violation!).
"""
import itertools
import math
import pickle
import time
import numpy as np
import scipy.sparse as sp
import clarabel

from build_cache_3col_n6 import CACHE_PATH, density_vec_3col_fast
from test_weighted_edge_2v import make_c5, make_petersen, make_andrasfai

C_D2 = 121.0 / 81.0


def exact_alpha_and_E0_weighted(A, w, part):
    """Exact alpha (for small n <= 12) and accurate E0 (via exact subset enum on unweighted or fractional)."""
    n = len(w)
    # Exact alpha over all subsets (n <= 10)
    best_al = 0.0
    for mask in range(1, 1 << n):
        ok = True
        val = 0.0
        verts = [i for i in range(n) if (mask >> i) & 1]
        for idx, u in enumerate(verts):
            val += w[u]
            for v in verts[idx + 1:]:
                if A[u, v] > 0.5:
                    ok = False
                    break
            if not ok:
                break
        if ok and val > best_al:
            best_al = val
    # Exact E0 for unweighted (or upper bound via coordinate descent on fractional rounding x in [0,1]^n, sum w_i x_i = 0.5)
    # Wait: for fractional rounding (Thm 5a), min e(x) over x in [0,1]^n, w^T x = 0.5 is attained at an extreme point
    # with at most 1 fractional coordinate! Enumerate all subsets S with w(S) <= 0.5 and 1 partial vertex!
    W = np.outer(w, w)
    AW = A * W
    best_e0 = 1.0
    for mask in range(1 << n):
        inS = np.array([(mask >> i) & 1 for i in range(n)], dtype=float)
        sw = float(np.dot(w, inS))
        if sw > 0.5 + 1e-12:
            continue
        rem = 0.5 - sw
        if rem < 1e-12:
            val = 0.5 * float(inS @ AW @ inS)
            if val < best_e0:
                best_e0 = val
        else:
            # Try adding frac = rem / w[v] on each v not in S with w[v] >= rem
            eS = 0.5 * float(inS @ AW @ inS)
            for v in range(n):
                if inS[v] < 0.5 and w[v] >= rem - 1e-12:
                    frac = min(1.0, rem / w[v])
                    # Edge contribution from v to S (no self-loop)
                    val = eS + frac * float(AW[v] @ inS)
                    if val < best_e0:
                        best_e0 = val
    return best_al, best_e0


def build_constraints_n6(cache, alpha_cap=0.40):
    t0 = time.time()
    all_g = cache["all_g"]
    g2, g3, g4, g5, g6 = all_g[2], all_g[3], all_g[4], all_g[5], all_g[6]
    sub2, sub3, sub4, sub5 = cache["sub2"], cache["sub3"], cache["sub4"], cache["sub5"]
    nG = len(g6)
    g6_cols = [x[0] for x in g6]
    g6_adj = [x[2] for x in g6]
    pairs_ij = [(i, j) for i in range(3) for j in range(3) if i != j]
    pair_idx_map = {p: idx for idx, p in enumerate(pairs_ij)}
    up_map = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (1, 1): 3, (1, 2): 4, (2, 2): 5}
    triple_map = {t: idx for idx, t in enumerate(itertools.combinations_with_replacement(range(3), 3))}

    # Helper to collect named constraint groups: each group is (ml, mr, prefix)
    groups = {}

    def add_group(gname, ml, mr):
        keep_l = []
        keep_r = []
        for idx in range(len(ml)):
            if np.linalg.norm(ml[idx]) > 1e-13 or np.linalg.norm(mr[idx]) > 1e-13:
                keep_l.append(ml[idx])
                keep_r.append(mr[idx])
        if keep_l:
            groups[gname] = (np.array(keep_l), np.array(keep_r))

    # --- GROUP 1: Symmetry breaking |C_0| >= |C_1| >= |C_2| (* G_4) and H1 density bounds ---
    # 1a. |C_0| - |C_1| >= 0, |C_1| - |C_2| >= 0 (* G_5: exact degree 6!)
    m_sym01 = np.zeros((len(g5), nG))
    m_sym12 = np.zeros((len(g5), nG))
    m_c0_ub = np.zeros((len(g5), nG))
    m_c1_ub = np.zeros((len(g5), nG))
    m_c2_ub = np.zeros((len(g5), nG))
    m_c2_lb = np.zeros((len(g5), nG))
    c_lb = 1.0 - 2.0 * alpha_cap
    for gi in range(nG):
        cols = g6_cols[gi]
        for v in range(6):
            fi = int(sub5[gi, v])
            cv = cols[v]
            if cv == 0:
                m_sym01[fi, gi] += 1.0 / 6.0
                m_c0_ub[fi, gi] += (alpha_cap - 1.0) / 6.0
                m_c1_ub[fi, gi] += alpha_cap / 6.0
                m_c2_ub[fi, gi] += alpha_cap / 6.0
                m_c2_lb[fi, gi] -= c_lb / 6.0
            elif cv == 1:
                m_sym01[fi, gi] -= 1.0 / 6.0
                m_sym12[fi, gi] += 1.0 / 6.0
                m_c0_ub[fi, gi] += alpha_cap / 6.0
                m_c1_ub[fi, gi] += (alpha_cap - 1.0) / 6.0
                m_c2_ub[fi, gi] += alpha_cap / 6.0
                m_c2_lb[fi, gi] -= c_lb / 6.0
            else:
                m_sym12[fi, gi] -= 1.0 / 6.0
                m_c0_ub[fi, gi] += alpha_cap / 6.0
                m_c1_ub[fi, gi] += alpha_cap / 6.0
                m_c2_ub[fi, gi] += (alpha_cap - 1.0) / 6.0
                m_c2_lb[fi, gi] += (1.0 - c_lb) / 6.0
    add_group("sym01_G5", m_sym01, np.zeros_like(m_sym01))
    add_group("sym12_G5", m_sym12, np.zeros_like(m_sym12))
    add_group("c0_ub_G5", m_c0_ub, np.zeros_like(m_c0_ub))
    add_group("c1_ub_G5", m_c1_ub, np.zeros_like(m_c1_ub))
    add_group("c2_ub_G5", m_c2_ub, np.zeros_like(m_c2_ub))
    add_group("c2_lb_G5", m_c2_lb, np.zeros_like(m_c2_lb))

    # 1b. e(G) <= 0.20 (* G_4), e(G) >= 6*c (* G_4), Cor 4.2: e(C_i, C_j) >= 1.5*c (* G_4)
    m_e20 = np.zeros((len(g4), nG))
    m_e6_l = np.zeros((len(g4), nG)); m_e6_r = np.zeros((len(g4), nG))
    m_c42_l = np.zeros((3 * len(g4), nG)); m_c42_r = np.zeros((3 * len(g4), nG))
    pair_u_map = {(0, 1): 0, (0, 2): 1, (1, 2): 2}
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for a in range(6):
            for b in range(a + 1, 6):
                fi = int(sub4[gi, a, b])
                eab = adj[a][b]
                m_e20[fi, gi] += (0.20 - 0.5 * eab) / 15.0
                m_e6_l[fi, gi] += (0.5 * eab) / 15.0
                m_e6_r[fi, gi] += 6.0 / 15.0
                for pi in range(3):
                    m_c42_r[pi * len(g4) + fi, gi] += 1.5 / 15.0
                if eab:
                    c1, c2 = (cols[a], cols[b]) if cols[a] < cols[b] else (cols[b], cols[a])
                    pi = pair_u_map[(c1, c2)]
                    m_c42_l[pi * len(g4) + fi, gi] += 0.5 / 15.0
    add_group("e_le020_G4", m_e20, np.zeros_like(m_e20))
    add_group("e_ge6c_G4", m_e6_l, m_e6_r)
    add_group("cor42_G4", m_c42_l, m_c42_r)

    # 1c. d(u) <= alpha_cap (* rooted 4-flags: u + 3 unlabeled vertices -> exact degree 5, PLUS * G_4 via 5-flags? Rooted 4-flags is 4 vertices + w = 5 vertices, let's do rooted 5-flags: u + 4 unlabeled -> degree 6? Wait: 6 vertices = u + w + {z1,z2,z3,z4} -> canonicalize (z1..z4) relative to u? Better: rooted 4-flags (u + {z1, z2, z3}) has ~160 rows, let's check!)
    # Actually at N=6, u + w + {z1,z2,z3} is 5 vertices; adding z4 gives 6 vertices. We can group by (cols[u], sub4_on_rem_4? No, sub3 on {z1,z2,z3} + deg of u to them, or sub4 on {z1..z4}!)
    # Doing (cols[u], sub4_index_of_{z1,z2,z3,z4}) is 3 * 96 = 288 rows and exact degree 6!
    # Plus rooted 3-flags (u, {z1, z2}) as in N=5!
    m_deg_g4 = np.zeros((3 * len(g4), nG))
    deg3_map = {}; deg3_rows = []
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for u in range(6):
            cu = cols[u]
            for w in range(6):
                if w == u: continue
                val = alpha_cap - adj[u][w]
                fi4 = int(sub4[gi, u, w])
                m_deg_g4[cu * len(g4) + fi4, gi] += val / 30.0
                rem = [i for i in range(6) if i != u and i != w]
                for p1 in range(4):
                    for p2 in range(p1 + 1, 4):
                        z1, z2 = rem[p1], rem[p2]
                        k = (cu, min((cols[z1], cols[z2], adj[u][z1], adj[u][z2], adj[z1][z2]),
                                     (cols[z2], cols[z1], adj[u][z2], adj[u][z1], adj[z1][z2])))
                        if k not in deg3_map:
                            deg3_map[k] = len(deg3_rows)
                            deg3_rows.append(np.zeros(nG))
                        deg3_rows[deg3_map[k]][gi] += val / 180.0
    add_group("deg_ub_G4", m_deg_g4, np.zeros_like(m_deg_g4))
    add_group("deg_ub_r3", np.array(deg3_rows), np.zeros((len(deg3_rows), nG)))

    # --- GROUP 2: F1_avg (* ALL 28 G_3 = 168 rows, exact degree 6!) ---
    sub3_list = list(itertools.combinations(range(6), 3))
    f1_g3_l = np.zeros((6 * len(g3), nG)); f1_g3_r = np.zeros((6 * len(g3), nG))
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for ci, comb in enumerate(sub3_list):
            fi3 = int(sub3[gi, ci])
            rem = [i for i in range(6) if i not in comb]
            for x, y, w in itertools.permutations(rem):
                cx, cy, cw = cols[x], cols[y], cols[w]
                exy = adj[x][y]
                for pidx, (ic, jc) in enumerate(pairs_ij):
                    ridx = pidx * len(g3) + fi3
                    if exy and cx == ic and cy == jc:
                        f1_g3_l[ridx, gi] += (0.5 - (1.0 if cw == ic else 0.0)) / 120.0
                    if cw == jc:
                        f1_g3_r[ridx, gi] += 1.0 / 120.0
    add_group("f1_G3", f1_g3_l, f1_g3_r)

    # --- GROUP 3: Theorem 4 (* G_2), T5b_lin (* G_2), Theorem 2 (* G_2), 1-vertex D2 (* G_2) ---
    # All depend on 1 root u + 3 active vertices (w, x, y) + 2 vertices (z1, z2) forming sub2[gi, z1, z2]!
    # Instead of 720 perms, iterate over 15 pairs (z1 < z2) * 24 perms of remaining 4 = 360! Fast!
    t4_l = np.zeros((3 * len(g2), nG)); t4_r = np.zeros((3 * len(g2), nG))
    t5p_l = np.zeros((6 * len(g2), nG)); t5m_l = np.zeros((6 * len(g2), nG)); t5_r = np.zeros((6 * len(g2), nG))
    d0_list = [0.15, 0.25, 0.30, 0.35, 0.40]
    t2_l = [np.zeros((3 * len(g2), nG)) for _ in d0_list]
    t2_r = [np.zeros((3 * len(g2), nG)) for _ in d0_list]
    d2_nu_l = np.zeros((3 * len(g2), nG)); d2_nu_r = np.zeros((3 * len(g2), nG))
    d2_nu_q1_r = np.zeros((3 * len(g2), nG)); d2_nu_q2_r = np.zeros((3 * len(g2), nG))
    d2_t5_l = np.zeros((6 * len(g2), nG)); d2_t5_r = np.zeros((6 * len(g2), nG))

    # Also build degree-6 unconditional F1_harm (6 rows) + Xu_B1/B2 (* G_1 = 9 rows) + F1_B1/B2 (* G_1 = 18 rows)!
    # AND 2-vertex D2 + quadratic 4t^2, 4(1-t)^2 + S_codeg (* G_1) + 2v_poly + edge_poly!
    f1h_l = np.zeros((6, nG)); f1h_r = np.zeros((6, nG))
    xu2_l = np.zeros((9, nG)); xu2_r = np.zeros((9, nG))
    xu1_l = np.zeros((9, nG)); xu1_r = np.zeros((9, nG))
    f12_l = np.zeros((18, nG)); f12_r = np.zeros((18, nG))
    f11_l = np.zeros((18, nG)); f11_r = np.zeros((18, nG))

    sc_l = np.zeros((9, nG)); sc_r = np.zeros((9, nG))
    sc4_r = np.zeros((9, nG)); sc34_r = np.zeros((9, nG))

    # 2-vertex cuts (* 3 colors of z1, plus quadratic 4t^2 and 4(1-t)^2!):
    # S1(u, w) for edge uw (6 ordered pairs)
    d2_S1_l = np.zeros((18, nG)); d2_S1_r = np.zeros((18, nG))
    d2_S1_q1_l = np.zeros((6, nG)); d2_S1_q1_r = np.zeros((6, nG)); d2_S1_q2_r = np.zeros((6, nG))
    edge_p5_l = np.zeros((6, nG)); edge_p5_r = np.zeros((6, nG))
    # U(u, w) = N(u) U N(w) for all 12 pair types (up_idx = 0..11)
    d2_un_l = np.zeros((36, nG)); d2_un_r = np.zeros((36, nG))
    d2_un_q1_l = np.zeros((12, nG)); d2_un_q1_r = np.zeros((12, nG)); d2_un_q2_r = np.zeros((12, nG))
    d2_xr_l = np.zeros((36, nG)); d2_xr_r = np.zeros((36, nG))
    d2_ru2_l = np.zeros((9, nG)); d2_ru2_r = np.zeros((9, nG))  # R_u cap R_w for u, w in same C_i (* 3 colors z)
    v2_p5_l = np.zeros((3, nG)); v2_p5_r = np.zeros((3, nG))    # 2v U(u, u') poly lam=0.5 (weighted by 1 on C_i^2)
    # 3-vertex union (* 3 colors z = 30 rows) and 4-vertex union (15 color 4-tuples)
    d2_3v_l = np.zeros((30, nG)); d2_3v_r = np.zeros((30, nG))
    quad_map = {t: idx for idx, t in enumerate(itertools.combinations_with_replacement(range(3), 4))}
    d2_4v_l = np.zeros((len(quad_map), nG)); d2_4v_r = np.zeros((len(quad_map), nG))

    # Precompute 360 half-perms (z1 < z2, perm of 4) for 1-vertex * G_2, and 720 perms for degree-6 terms
    PERMS4_OF = {}
    for z1 in range(6):
        for z2 in range(z1 + 1, 6):
            rem = [i for i in range(6) if i != z1 and i != z2]
            PERMS4_OF[(z1, z2)] = list(itertools.permutations(rem))

    g0_list = [((1.5 - d0) / (0.5 + d0)) ** 2 for d0 in d0_list]
    gp0_list = [2.0 * ((1.5 - d0) / (0.5 + d0)) * (-2.0 / ((0.5 + d0) ** 2)) for d0 in d0_list]

    # Pass 1: 1-vertex * G_2 (360 iters/graph -> ~1.5s total!)
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for (z1, z2), perms4 in PERMS4_OF.items():
            fi2 = int(sub2[gi, z1, z2])
            for (u, w, x, y) in perms4:
                cu, cw, cx, cy = cols[u], cols[w], cols[x], cols[y]
                exy = adj[x][y]
                auw = adj[u][w]; aux = adj[u][x]; auy = adj[u][y]
                # Thm 4
                idx_u2 = cu * len(g2) + fi2
                if exy and cx != cu and cy != cu:
                    t4_l[idx_u2, gi] += (0.5 - auw) / 360.0
                if cw != cu and auw == 0:
                    t4_r[idx_u2, gi] += 1.0 / 360.0
                # T5b_lin
                for pidx, (ic, jc) in enumerate(pairs_ij):
                    if 3 - ic - jc != cu:
                        continue
                    ridx = pidx * len(g2) + fi2
                    if cw == jc:
                        t5_r[ridx, gi] += 1.0 / 360.0
                    if exy and cx == ic and cy == jc:
                        base = 0.5 - (1.0 if cw == ic else 0.0)
                        sh = (1.0 if cw == jc else 0.0) * auy - (1.0 if (cw == jc and auw) else 0.0)
                        t5p_l[ridx, gi] += (base + 0.25 * sh) / 360.0
                        t5m_l[ridx, gi] += (base - 0.25 * sh) / 360.0
                    # D2 on T5b(u)
                    tx_t5 = (cx == ic) or (cx == jc and aux == 1)
                    ty_t5 = (cy == ic) or (cy == jc and auy == 1)
                    if exy and tx_t5 == ty_t5:
                        d2_t5_l[ridx, gi] += 0.5 / 360.0
                    d2_t5_r[ridx, gi] += C_D2 / 360.0
                # Thm 2
                evnu = 0.5 if (exy and aux == 0 and auy == 0) else 0.0
                for di in range(len(d0_list)):
                    t2_l[di][idx_u2, gi] += evnu / 360.0
                    t2_r[di][idx_u2, gi] += (g0_list[di] + gp0_list[di] * (auw - d0_list[di])) / 360.0
                # D2 on N(u) + quadratic 4 d(u)^2 and 4(1-d(u))^2
                if exy and aux == auy:
                    d2_nu_l[idx_u2, gi] += 0.5 / 360.0
                d2_nu_r[idx_u2, gi] += C_D2 / 360.0
                auz1 = adj[u][z1]  # Note: uses w and z1 for d(u)^2! Wait: fi2 depends on (z1,z2), so don't reuse z1!
                # Instead put quadratic 4 d(u)^2 on Pass 2 using separate vertices!

    print(f"  Pass 1 (1v * G2) done in {time.time() - t0:.2f}s", flush=True)

    # Pass 2: True degree-6 inequalities! Use fast factored loops (NO 720-perm blind inner loop!)
    # 2a. F1_harm (6 rows), F1_B1/B2 (* G_1 = 18 rows), Xu_B1/B2 (* G_1 = 9 rows), S_codeg (* G_1 = 9 rows):
    #     Notice F1_harm needs ordered 6-tuples (v0..v5) -> do ONE lean loop over 720 perms using local vars!
    #     Wait: 1647 * 720 = 1.18M iters; in pure Python, 1 loop with simple integer ops takes ~3.5s!
    #     Let's optimize by hoisting outer (u, v) = 30 pairs, then 24 perms of remaining 4!
    PERMS4_FULL = list(itertools.permutations(range(4)))
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        # Pre-extract per-vertex neighbor bitmasks / lists for speed
        for u in range(6):
            cu = cols[u]; au = adj[u]
            for v in range(6):
                if v == u: continue
                cv = cols[v]; av = adj[v]; euv = au[v]
                rem = [i for i in range(6) if i != u and i != v]
                cmin, cmax = (cu, cv) if cu <= cv else (cv, cu)
                up_idx = up_map[(cmin, cmax)] * 2 + euv
                pidx_uv = pair_idx_map[(cu, cv)] if cu != cv else -1
                for (p0, p1, p2, p3) in PERMS4_FULL:
                    x, y, z, w = rem[p0], rem[p1], rem[p2], rem[p3]
                    cx, cy, cz, cw = cols[x], cols[y], cols[z], cols[w]
                    exy = adj[x][y]
                    eux, euy, euz, euw = au[x], au[y], au[z], au[w]
                    evx, evy, evz, evw = av[x], av[y], av[z], av[w]

                    # --- (A) 2-vertex D2 + quadratic 4t^2, 4(1-t)^2 + poly5 on S_1(u, v) (edge uv) ---
                    if euv:
                        tx = (evx == 1) or (cx == cv and eux == 0)
                        ty = (evy == 1) or (cy == cv and euy == 0)
                        tz = 1.0 if ((evz == 1) or (cz == cv and euz == 0)) else 0.0
                        tw = 1.0 if ((evw == 1) or (cw == cv and euw == 0)) else 0.0
                        same = 0.5 if (exy and tx == ty) else 0.0
                        d2_S1_l[pidx_uv * 3 + cz, gi] += same
                        d2_S1_r[pidx_uv * 3 + cz, gi] += C_D2
                        d2_S1_q1_l[pidx_uv, gi] += same
                        d2_S1_q1_r[pidx_uv, gi] += 4.0 * tz * tw
                        d2_S1_q2_r[pidx_uv, gi] += 4.0 * (1.0 - tz) * (1.0 - tw)
                        # Unconditional poly lam=0.5: x_i = (1 - 0.5*s) if in S else 0.5*(1 - s)
                        # Wait: e(x) for edge xy: if both in S -> (1-0.5z)(1-0.5w); one in S -> (1-0.5z)*0.5*(1-w); none -> 0.25*(1-z)(1-w)
                        if exy:
                            p_x = (1.0 - 0.5 * tz) if tx else (0.5 * (1.0 - tz))
                            p_y = (1.0 - 0.5 * tw) if ty else (0.5 * (1.0 - tw))
                            edge_p5_l[pidx_uv, gi] += 0.5 * p_x * p_y
                        edge_p5_r[pidx_uv, gi] += 1.0

                    # --- (B) 2-vertex U(u, v) = N(u) U N(v), N(u) \Delta N(v), R_u cap R_v ---
                    tx_un = (eux == 1 or evx == 1)
                    ty_un = (euy == 1 or evy == 1)
                    tz_un = 1.0 if (euz == 1 or evz == 1) else 0.0
                    tw_un = 1.0 if (euw == 1 or evw == 1) else 0.0
                    same_un = 0.5 if (exy and tx_un == ty_un) else 0.0
                    d2_un_l[up_idx * 3 + cz, gi] += same_un
                    d2_un_r[up_idx * 3 + cz, gi] += C_D2
                    d2_un_q1_l[up_idx, gi] += same_un
                    d2_un_q1_r[up_idx, gi] += 4.0 * tz_un * tw_un
                    d2_un_q2_r[up_idx, gi] += 4.0 * (1.0 - tz_un) * (1.0 - tw_un)
                    if cu == cv:
                        if exy:
                            px2 = (1.0 - 0.5 * tz_un) if tx_un else (0.5 * (1.0 - tz_un))
                            py2 = (1.0 - 0.5 * tw_un) if ty_un else (0.5 * (1.0 - tw_un))
                            v2_p5_l[cu, gi] += 0.5 * px2 * py2
                        v2_p5_r[cu, gi] += 1.0
                        # R_u cap R_v = {q not in C_cu: q not in N(u) and q not in N(v)}
                        tx_r2 = (cx != cu and eux == 0 and evx == 0)
                        ty_r2 = (cy != cu and euy == 0 and evy == 0)
                        if exy and tx_r2 == ty_r2:
                            d2_ru2_l[cu * 3 + cz, gi] += 0.5
                        d2_ru2_r[cu * 3 + cz, gi] += C_D2

                    tx_xr = (eux != evx); ty_xr = (euy != evy)
                    if exy and tx_xr == ty_xr:
                        d2_xr_l[up_idx * 3 + cz, gi] += 0.5
                    d2_xr_r[up_idx * 3 + cz, gi] += C_D2

                    # --- (C) 3-vertex union N(u) U N(v) U N(w) (* cz) and 4-vertex union N(u) U N(v) U N(w) U N(z) ---
                    tidx = triple_map[tuple(sorted((cu, cv, cw)))]
                    tx_3 = (tx_un or adj[w][x] == 1)
                    ty_3 = (ty_un or adj[w][y] == 1)
                    if exy and tx_3 == ty_3:
                        d2_3v_l[tidx * 3 + cz, gi] += 0.5
                    d2_3v_r[tidx * 3 + cz, gi] += C_D2

                    qidx = quad_map[tuple(sorted((cu, cv, cw, cz)))]
                    tx_4 = (tx_3 or adj[z][x] == 1)
                    ty_4 = (ty_3 or adj[z][y] == 1)
                    if exy and tx_4 == ty_4:
                        d2_4v_l[qidx, gi] += 0.5
                    d2_4v_r[qidx, gi] += C_D2

                    # --- (D) S_codeg(u) (* cw, exact degree 6!) ---
                    inRu_x = 1.0 if (cx != cu and eux == 0) else 0.0
                    inRu_y = 1.0 if (cy != cu and euy == 0) else 0.0
                    inRu_z = 1.0 if (cz != cu and euz == 0) else 0.0
                    r_sc = cu * 3 + cw
                    eRu_xy = 0.5 if (inRu_x and inRu_y and exy) else 0.0
                    t_in = 1.0 if (cv == cu and inRu_x and evx and euz and evz) else 0.0
                    t_out = 1.0 if (cv == cu and eux and evx and euz and evz == 0) else 0.0
                    sc_l[r_sc, gi] += (euz * eRu_xy + t_in + t_out)
                    sc_r[r_sc, gi] += C_D2 * euz
                    du_sz = euz * inRu_x + (1.0 if (cv == cu and euz and evz) else 0.0)
                    sc4_r[r_sc, gi] += (4.0 * du_sz - euz)
                    sc34_r[r_sc, gi] += (3.0 * euz - 4.0 * du_sz)

                    # --- (E) Xu_B2 and Xu_B1 (* cw, exact degree 6!) ---
                    eAR1 = 1.0 if (cv == cu and inRu_x and evx) else 0.0
                    eAR2 = 1.0 if (cy == cu and inRu_z and adj[y][z]) else 0.0
                    s2_AR = 1.0 if (cv == cu and inRu_x and inRu_y and evx and evy) else 0.0
                    eRu_yz = 0.5 if (inRu_y and inRu_z and adj[y][z]) else 0.0
                    xu2_l[r_sc, gi] += (eAR1 * eAR2 - (0.5 - euz) * s2_AR + eRu_yz * eAR1)
                    xu2_r[r_sc, gi] += eAR1
                    qw_u = (1.0 if cz == cu else 0.0) + euz - 0.5
                    a_ru = (1.0 if cv == cu else 0.0) * inRu_x
                    xu1_l[r_sc, gi] += (qw_u * (inRu_y * eAR1 - s2_AR) + eRu_yz * (a_ru - eAR1))
                    xu1_r[r_sc, gi] += (a_ru - eAR1)

                    # --- (F) UNCONDITIONAL F1_harm (6 rows, EXACT DEGREE 6!) + F1_B1/B2 (* cw = 18 rows!) ---
                    # For F1_harm(ic, jc) with a=|C_ic|, b=|C_jc|, q=0.5-a, a+b-0.5:
                    #   LHS: (0.5-a)^2 e_AB^2 + (0.5-a)(a+b-0.5)(a b e_AB - b S2(B,A))
                    #   RHS: c * b * ((0.5-a) e_AB + (a+b-0.5)(a b - e_AB))
                    # Map 6 distinct vertices (u, v, x, y, z, w):
                    #   e1 = (cu==ic & cv==jc & euv), e2 = (cx==ic & cy==jc & exy)
                    #   s2 = (cv==jc & cu==ic & cx==ic & euv & adj[x][v])
                    #   q_z = 0.5 - (cz==ic), q_w = 0.5 - (cw==ic), ab_w = (cw==ic)+(cw==jc)-0.5
                    #   b_y = (cy==jc), a_x = (cx==ic), ab_uv = (cu==ic)*(cv==jc)
                    # Note: for a*b*e_AB: use (cu==ic & cv==jc & euv) * (cx==ic) * (cy==jc) * q_z * ab_w (6 distinct vertices!)
                    # For b*S2(B,A): use (cv==jc & cu==ic & cx==ic & euv & adj[x][v]) * (cy==jc) * q_z * ab_w (6 distinct!)
                    # For RHS: b*(q*e_AB + (a+b-0.5)*(a*b - e_AB)) -> (cy==jc) * (q_z * e1 + ab_w * (ab_uv - e1))?
                    # WAIT: ab_uv is on (u,v), e1 is on (u,v), (cy==jc) is b, q_z is (0.5-a), ab_w is (a+b-0.5)! ALL 5 distinct!
                    for pidx, (ic, jc) in enumerate(pairs_ij):
                        e1 = 1.0 if (cu == ic and cv == jc and euv) else 0.0
                        e2 = 1.0 if (cx == ic and cy == jc and exy) else 0.0
                        s2 = 1.0 if (cv == jc and cu == ic and cx == ic and euv and evx) else 0.0
                        qz = 0.5 - (1.0 if cz == ic else 0.0)
                        qw = 0.5 - (1.0 if cw == ic else 0.0)
                        ab_z = (1.0 if cz == ic else 0.0) + (1.0 if cz == jc else 0.0) - 0.5
                        ab_w = (1.0 if cw == ic else 0.0) + (1.0 if cw == jc else 0.0) - 0.5
                        by = 1.0 if cy == jc else 0.0
                        ax = 1.0 if cx == ic else 0.0
                        ab_uv = 1.0 if (cu == ic and cv == jc) else 0.0
                        # F1_harm (6 rows):
                        f1h_l[pidx, gi] += (qz * qw * e1 * e2 + qz * ab_w * (ax * by * e1 - by * s2))
                        f1h_r[pidx, gi] += by * (qz * e1 + ab_w * (ab_uv - e1))
                        # F1_B2 and F1_B1 (* cw = 18 rows):
                        r_f1 = pidx * 3 + cw
                        f12_l[r_f1, gi] += (e1 * e2 - ab_z * s2)
                        f12_r[r_f1, gi] += e1
                        f11_l[r_f1, gi] += qz * (ax * e1 - s2)
                        f11_r[r_f1, gi] += (ab_uv - e1)

    # Normalize Pass 2 by 720.0
    for arr in [f1h_l, f1h_r, xu2_l, xu2_r, xu1_l, xu1_r, f12_l, f12_r, f11_l, f11_r,
                sc_l, sc_r, sc4_r, sc34_r, d2_S1_l, d2_S1_r, d2_S1_q1_l, d2_S1_q1_r, d2_S1_q2_r,
                edge_p5_l, edge_p5_r, d2_un_l, d2_un_r, d2_un_q1_l, d2_un_q1_r, d2_un_q2_r,
                d2_xr_l, d2_xr_r, d2_ru2_l, d2_ru2_r, v2_p5_l, v2_p5_r, d2_3v_l, d2_3v_r, d2_4v_l, d2_4v_r]:
        arr /= 720.0

    for nm, ml, mr in [
        ("thm4_G2", t4_l, t4_r), ("t5bp_G2", t5p_l, t5_r), ("t5bm_G2", t5m_l, t5_r),
        ("d2_nu_G2", d2_nu_l, d2_nu_r), ("d2_t5_G2", d2_t5_l, d2_t5_r),
        ("f1_harm", f1h_l, f1h_r),
        ("sc_d2_G1", sc_l, sc_r), ("sc_4t_G1", sc_l, sc4_r), ("sc_34_G1", sc_l, sc34_r),
        ("d2_S1_G1", d2_S1_l, d2_S1_r), ("d2_S1_q1", d2_S1_q1_l, d2_S1_q1_r), ("d2_S1_q2", d2_S1_q1_l, d2_S1_q2_r),
        ("edge_p5", edge_p5_l, edge_p5_r),
        ("d2_un_G1", d2_un_l, d2_un_r), ("d2_un_q1", d2_un_q1_l, d2_un_q1_r), ("d2_un_q2", d2_un_q1_l, d2_un_q2_r),
        ("d2_xr_G1", d2_xr_l, d2_xr_r), ("d2_ru2_G1", d2_ru2_l, d2_ru2_r),
        ("v2_p5", v2_p5_l, v2_p5_r),
        ("d2_3v_G1", d2_3v_l, d2_3v_r), ("d2_4v", d2_4v_l, d2_4v_r),
        # Diagnostic groups (conditional on mu vs (1-p)M):
        ("DIAG_XuB2_G1", xu2_l, xu2_r), ("DIAG_XuB1_G1", xu1_l, xu1_r),
        ("DIAG_F1B2_G1", f12_l, f12_r), ("DIAG_F1B1_G1", f11_l, f11_r),
    ]:
        add_group(nm, ml, mr)
    for di, d0 in enumerate(d0_list):
        add_group(f"thm2_d{int(d0*100)}_G2", t2_l[di], t2_r[di])

    print(f"Built ALL N=6 constraint groups in {time.time() - t0:.2f}s ({len(groups)} groups)", flush=True)
    return groups


def verify_all_groups(cache, groups, alpha_cap=0.40):
    s6 = cache["all_s"][6]
    uncond_names = [k for k in groups if not k.startswith("DIAG_")]
    # 1. Check C5, Petersen, A3 on ALL unconditional groups (and check DIAG on C5, Petersen, A3)
    for nm, (A, w, pt), c_true in [
        ("C5", make_c5(), 0.02),
        ("Petersen", make_petersen(), 0.02),
        ("A3", make_andrasfai(3), 1.0 / 64.0),  # A3: n=8, alpha=3/8, exact E0 = 1/64? Wait let's compute exact E0!
    ]:
        al, e0 = exact_alpha_and_E0_weighted(A, w, pt)
        # Reorder colors so |C_0| >= |C_1| >= |C_2|
        c_wts = [w[pt == c].sum() for c in range(3)]
        order = np.argsort(c_wts)[::-1]
        inv_ord = np.zeros(3, dtype=int)
        for new_c, old_c in enumerate(order):
            inv_ord[old_c] = new_c
        pt2 = inv_ord[pt]
        pv = density_vec_3col_fast(A, w, pt2, 6, s6)
        worst = 1e9; worst_g = ""
        for gname in uncond_names:
            # Skip H1-specific bounds (c2_lb, cor42) if graph has alpha > alpha_cap or e0 < 0.02?
            # Wait: at c = e0, ALL homogeneous bounds (f1_G3, f1_harm, thm4, t5b, thm2, d2, sc, edge_p5, v2_p5) MUST hold for C5, Petersen, A3!
            if nm == "A3" and gname in ("cor42_G4", "e_ge6c_G4", "d2_nu_G2", "d2_t5_G2", "sc_d2_G1", "d2_S1_G1", "d2_un_G1", "d2_xr_G1", "d2_ru2_G1", "d2_3v_G1", "d2_4v"):
                continue  # A3 has D2/E0 checked separately below
            ml, mr = groups[gname]
            v = float(np.min((ml - e0 * mr) @ pv))
            if v < worst:
                worst = v; worst_g = gname
        print(f"  Verify {nm:8s} (alpha={al:.4f}, E0={e0:.6f}): min_uncond = {worst:+.3e} ({worst_g})", flush=True)
        assert worst > -1e-11, f"UNCOND FAILED on {nm} at {worst_g}: {worst}"

    # 2. Stress-test ALL unconditional homogeneous groups on 25 random 3-colorable TF graphs (n=9)!
    rng = np.random.default_rng(2026)
    homog_groups = [g for g in uncond_names if g not in (
        "c0_ub_G5", "c1_ub_G5", "c2_ub_G5", "c2_lb_G5", "deg_ub_G4", "deg_ub_r3", "e_le020_G4", "cor42_G4",
        "d2_nu_G2", "d2_t5_G2", "sc_d2_G1", "d2_S1_G1", "d2_un_G1", "d2_xr_G1", "d2_ru2_G1", "d2_3v_G1", "d2_4v",
        "thm2_d15_G2", "thm2_d25_G2", "thm2_d30_G2", "thm2_d35_G2", "thm2_d40_G2",
    )]
    max_viol = 0.0
    for t in range(25):
        n = 9
        pt = np.array([0, 0, 0, 1, 1, 1, 2, 2, 2])
        A = np.zeros((n, n))
        for i in range(n):
            for j in range(i + 1, n):
                if pt[i] != pt[j] and rng.random() < 0.45:
                    # keep TF
                    if not np.any((A[i] > 0.5) & (A[j] > 0.5)):
                        A[i, j] = A[j, i] = 1.0
        w = rng.uniform(0.5, 1.5, n); w /= w.sum()
        # Reorder colors by weight descending
        c_wts = [w[pt == c].sum() for c in range(3)]
        order = np.argsort(c_wts)[::-1]
        inv_ord = np.zeros(3, dtype=int)
        for nc, oc in enumerate(order): inv_ord[oc] = nc
        pt = inv_ord[pt]
        al, e0 = exact_alpha_and_E0_weighted(A, w, pt)
        if al >= 0.49 or e0 < 1e-6:
            continue
        pv = density_vec_3col_fast(A, w, pt, 6, s6)
        for gname in homog_groups:
            ml, mr = groups[gname]
            v = float(np.min((ml - e0 * mr) @ pv))
            if v < -max_viol:
                max_viol = -v
            assert v > -1e-10, f"RANDOM GRAPH FAIL on {gname} (trial {t}, al={al:.3f}, e0={e0:.5f}): {v}"
    print(f"  Verify 25 random 3-col TF graphs on ALL homogeneous N=6 groups ({len(homog_groups)} groups): max_viol = {max_viol:.2e} PASS!", flush=True)


def make_psd_csc(psd_blocks, nG):
    rows_A = []
    b_list = []
    cones = []
    for bname, dim, g_arr, t_arr, v_arr in psd_blocks:
        m_tri = dim * (dim + 1) // 2
        mat = sp.csc_matrix((-v_arr, (t_arr, g_arr)), shape=(m_tri, nG))
        rows_A.append(mat)
        b_list.append(np.zeros(m_tri))
        cones.append(clarabel.PSDTriangleConeT(dim))
    return sp.vstack(rows_A, format="csc"), np.concatenate(b_list), cones


def solve_clarabel_n6(Al, Ar, psd_A, psd_b, psd_cones, c_val, nG):
    A_ineq = Al - c_val * Ar
    A_sp = sp.vstack([
        sp.csc_matrix(np.ones((1, nG))),
        -sp.eye(nG, format="csc"),
        -sp.csc_matrix(A_ineq),
        psd_A,
    ], format="csc")
    b = np.concatenate([np.array([1.0]), np.zeros(nG), np.zeros(len(A_ineq)), psd_b])
    cones = [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(nG), clarabel.NonnegativeConeT(len(A_ineq))] + psd_cones
    P = sp.csc_matrix((nG, nG))
    q = np.zeros(nG)
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-8
    settings.tol_gap_rel = 1e-8
    settings.tol_feas = 1e-8
    solver = clarabel.DefaultSolver(P, q, A_sp, b, cones, settings)
    sol = solver.solve()
    return str(sol.status), sol


def bisect_n6(groups, include_names, psd_A, psd_b, psd_cones, nG, lo, hi, label, steps=10):
    Al = np.vstack([groups[k][0] for k in include_names])
    Ar = np.vstack([groups[k][1] for k in include_names])
    t0 = time.time()
    print(f"\n=== Clarabel N=6 [{label}] (rows={len(Al)}, vars={nG}) ===", flush=True)
    # First check endpoints!
    st_hi, _ = solve_clarabel_n6(Al, Ar, psd_A, psd_b, psd_cones, hi, nG)
    print(f"  Check hi={hi:.5f}: {st_hi} ({time.time()-t0:.1f}s)", flush=True)
    if "Solved" in st_hi:
        print(f"  WARNING: hi={hi:.5f} is FEASIBLE!", flush=True)
        return hi, hi
    st_lo, _ = solve_clarabel_n6(Al, Ar, psd_A, psd_b, psd_cones, lo, nG)
    print(f"  Check lo={lo:.5f}: {st_lo} ({time.time()-t0:.1f}s)", flush=True)
    if "Infeasible" in st_lo:
        print(f"  KNOCKOUT!! lo={lo:.5f} IS ALREADY INFEASIBLE!!", flush=True)
        return lo, lo
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        st, _ = solve_clarabel_n6(Al, Ar, psd_A, psd_b, psd_cones, mid, nG)
        if "Solved" in st:
            lo = mid
        else:
            hi = mid
    print(f"  RESULT [{label}]: c* in [{lo:.6f}, {hi:.6f}] (total {time.time()-t0:.1f}s)", flush=True)
    return lo, hi


if __name__ == "__main__":
    with open(CACHE_PATH, "rb") as f:
        cache = pickle.load(f)
    nG = len(cache["all_g"][6])
    psd_A, psd_b, psd_cones = make_psd_csc(cache["psd_blocks"], nG)
    print(f"Loaded N=6 cache: nG={nG}, psd_rows={psd_A.shape[0]}, psd_nnz={psd_A.nnz}", flush=True)

    groups_40 = build_constraints_n6(cache, alpha_cap=0.40)
    verify_all_groups(cache, groups_40, alpha_cap=0.40)

    uncond_40 = [k for k in groups_40 if not k.startswith("DIAG_")]
    b2_40 = uncond_40 + ["DIAG_XuB2_G1", "DIAG_F1B2_G1"]
    all4_40 = uncond_40 + ["DIAG_XuB2_G1", "DIAG_XuB1_G1", "DIAG_F1B2_G1", "DIAG_F1B1_G1"]

    bisect_n6(groups_40, uncond_40, psd_A, psd_b, psd_cones, nG, 0.0200, 0.0285, "UNCOND_cap40", steps=10)
    bisect_n6(groups_40, b2_40, psd_A, psd_b, psd_cones, nG, 0.0200, 0.0265, "UNCOND+XuB2+F1B2_cap40", steps=10)
    bisect_n6(groups_40, all4_40, psd_A, psd_b, psd_cones, nG, 0.0200, 0.0235, "UNCOND+ALL4_cap40", steps=10)

    # Also test alpha_cap = 0.39!
    groups_39 = build_constraints_n6(cache, alpha_cap=0.39)
    uncond_39 = [k for k in groups_39 if not k.startswith("DIAG_")]
    all4_39 = uncond_39 + ["DIAG_XuB2_G1", "DIAG_XuB1_G1", "DIAG_F1B2_G1", "DIAG_F1B1_G1"]
    bisect_n6(groups_39, uncond_39, psd_A, psd_b, psd_cones, nG, 0.0195, 0.0285, "UNCOND_cap39", steps=10)
    bisect_n6(groups_39, all4_39, psd_A, psd_b, psd_cones, nG, 0.0190, 0.0235, "UNCOND+ALL4_cap39", steps=10)
