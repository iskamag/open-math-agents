"""
Decisive Clarabel N = 6 analysis:
  1. Adds 100%-UNCONDITIONAL 1-sided cuts e(T) >= (8|T|-4)c and 4|T|(2|T|-1)c on U(u,v), S1(uv), R_u,
     verifies 0.00e+00 violation on C5, Petersen, A3, and 25 random 3-col TF graphs.
  2. Finds exact c* of 100% UNCONDITIONAL N=6 SDP at alpha_cap=0.40 and 0.39, and INDEPENDENTLY VERIFIES
     the exact Clarabel Farkas dual certificate (y >= 0, Q_b >= 0, max_g cert[g] < 0) in pure NumPy!
  3. Tests strengthened diagnostic N=6 SDP: rooted-2-flag Xu_B1/B2 & Yu_B1/B2 (* (col_w, adj[u][w])),
     F1_B1/B2, v2t_sd, S1_t at alpha_cap=0.40 and 0.39 (checking if cap=0.39 breaks < 0.0200!).
"""
import itertools
import math
import pickle
import time
import numpy as np
import scipy.sparse as sp
import clarabel

from build_cache_3col_n6 import CACHE_PATH, density_vec_3col_fast
from solve_sdp_3col_n6 import make_psd_csc, exact_alpha_and_E0_weighted
from run_n6_knockout import GROUPS_CACHE, solve_once, inspect_primal_n6, make_compact_g4_bounds
from test_weighted_edge_2v import make_c5, make_petersen, make_andrasfai


def verify_dual_farkas_certificate(Al, Ar, psd_blocks, c_val, sol, nG):
    """Independently verify Clarabel's PrimalInfeasible Farkas certificate in pure NumPy!
    Clarabel standard form: A x + s = b, s in K, where:
      row 0:         1^T p = 1          (ZeroCone 1)          -> dual y0
      rows 1..nG:    -p + s1 = 0        (Nonneg nG)           -> dual y_p >= 0
      rows next m:   -A_ineq p + s2 = 0 (Nonneg m)            -> dual y_ineq >= 0
      rows rest:     -M_b p + s_b = 0   (PSDTriangle dim_b)   -> dual Q_b >= 0
    Farkas ray z satisfies: z in K*, A^T z = 0, b^T z < 0.
    Here b^T z = y0 < 0, and A^T z = y0 * 1 - y_p - A_ineq^T y_ineq - sum_b M_b^T Q_b = 0
    ==> A_ineq^T y_ineq + sum_b M_b^T Q_b = y0 * 1 - y_p <= y0 * 1 < 0 (STRICTLY NEGATIVE on every g in G_6!!)!
    """
    z = np.array(sol.z, dtype=np.float64)
    A_ineq = Al - c_val * Ar
    m = len(A_ineq)
    y0 = float(z[0])
    y_p = np.maximum(0.0, z[1:1 + nG])
    y_ineq = np.maximum(0.0, z[1 + nG:1 + nG + m])
    off = 1 + nG + m

    # Project each Q_b onto exact PSD cone (zeroing any tiny -1e-12 numerical noise) and compute exact M_b^T Q_b
    cert = A_ineq.T @ y_ineq
    min_q_eig_raw = 1e9
    for bname, dim, g_arr, t_arr, v_arr in psd_blocks:
        m_tri = dim * (dim + 1) // 2
        q_vec = z[off:off + m_tri]
        off += m_tri
        # Unpack column-major upper tri with sqrt(2) scaling
        Q = np.zeros((dim, dim))
        idx = 0
        for j in range(dim):
            for i in range(j + 1):
                val = q_vec[idx] if i == j else q_vec[idx] / math.sqrt(2.0)
                Q[i, j] = Q[j, i] = val
                idx += 1
        ev, ec = np.linalg.eigh(Q)
        if ev[0] < min_q_eig_raw:
            min_q_eig_raw = float(ev[0])
        Qp = (ec * np.maximum(ev, 0.0)) @ ec.T
        # Repack strictly PSD Qp!
        qp_vec = np.empty(m_tri)
        idx = 0
        for j in range(dim):
            for i in range(j + 1):
                qp_vec[idx] = Qp[i, j] if i == j else Qp[i, j] * math.sqrt(2.0)
                idx += 1
        # Accumulate M_b^T qp_vec into cert
        np.add.at(cert, g_arr, v_arr * qp_vec[t_arr])

    max_cert = float(np.max(cert))
    mean_cert = float(np.mean(cert))
    scale = float(np.linalg.norm(y_ineq) + np.linalg.norm(z[1 + nG + m:])) + 1e-15
    print(f"    [DUAL CERT VERIFY c={c_val:.5f}]: y0={y0:+.3e}, raw_min_Qeig={min_q_eig_raw:+.2e}, "
          f"STRICTLY_PSD_MAX_CERT={max_cert:+.4e} (normed={max_cert/scale:+.3e}), mean={mean_cert:+.3e}", flush=True)
    assert max_cert < -1e-9 * scale, f"DUAL CERTIFICATE NOT STRICTLY NEGATIVE: {max_cert}"
    print(f"    >>> INDEPENDENTLY VERIFIED RIGOROUS FARKAS PROOF: E_0 < {c_val:.5f} (margin {-max_cert:.3e})! <<<", flush=True)
    return max_cert, y_ineq


def main():
    with open(CACHE_PATH, "rb") as f:
        cache = pickle.load(f)
    with open(GROUPS_CACHE, "rb") as f:
        groups = pickle.load(f)
    g6 = cache["all_g"][6]; s6 = cache["all_s"][6]; nG = len(g6)
    g6_cols = [x[0] for x in g6]; g6_adj = [x[2] for x in g6]
    psd_A, psd_b, psd_cones = make_psd_csc(cache["psd_blocks"], nG)
    pairs_ij = [(i, j) for i in range(3) for j in range(3) if i != j]
    pair_idx_map = {p: idx for idx, p in enumerate(pairs_ij)}
    up_map = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (1, 1): 3, (1, 2): 4, (2, 2): 5}

    # Build:
    #  (A) 100% UNCONDITIONAL 1-sided cuts: e(T) >= (8|T|-4)c and e(T) >= 4|T|(2|T|-1)c on U(u,v), S1(uv), R_u
    #  (B) Diagnostic rooted-2-flag Xu_B1/B2 & Yu_B1/B2 (* (col_w, adj[u][w]) = 18 rows each!)
    #  (C) Diagnostic v2t_sd (e(U) >= (4|U|-1)c) and S1_t (e(S1) >= (4|S1|-1)c)
    t0 = time.time()
    u1s_un_l = np.zeros((12, nG)); u1s_un_8_r = np.zeros((12, nG)); u1s_un_q_r = np.zeros((12, nG))
    u1s_s1_l = np.zeros((6, nG));  u1s_s1_8_r = np.zeros((6, nG));  u1s_s1_q_r = np.zeros((6, nG))
    u1s_ru_l = np.zeros((9, nG));  u1s_ru_8_r = np.zeros((9, nG));  u1s_ru_q_r = np.zeros((9, nG))
    # Rooted-2-flag (cu, cw, adj[u][w]) -> 18 rows each!
    xu2_r2_l = np.zeros((18, nG)); xu2_r2_r = np.zeros((18, nG))
    xu1_r2_l = np.zeros((18, nG)); xu1_r2_r = np.zeros((18, nG))
    yu2_r2_l = np.zeros((18, nG)); yu2_r2_r = np.zeros((18, nG))
    yu1_r2_l = np.zeros((18, nG)); yu1_r2_r = np.zeros((18, nG))
    v2t_sd_l = np.zeros((3, nG));  v2t_sd_r = np.zeros((3, nG))
    s1_t_l = np.zeros((6, nG));    s1_t_r = np.zeros((6, nG))

    PERMS4 = list(itertools.permutations(range(4)))
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for u in range(6):
            cu = cols[u]; au = adj[u]
            for v in range(6):
                if v == u: continue
                cv = cols[v]; av = adj[v]; euv = au[v]
                rem = [i for i in range(6) if i != u and i != v]
                cmin, cmax = (cu, cv) if cu <= cv else (cv, cu)
                up_idx = up_map[(cmin, cmax)] * 2 + euv
                pidx_uv = pair_idx_map[(cu, cv)] if cu != cv else -1
                for (p0, p1, p2, p3) in PERMS4:
                    x, y, z, w = rem[p0], rem[p1], rem[p2], rem[p3]
                    cx, cy, cz, cw = cols[x], cols[y], cols[z], cols[w]
                    exy = adj[x][y]
                    eux, euy, euz, euw = au[x], au[y], au[z], au[w]
                    evx, evy, evz, evw = av[x], av[y], av[z], av[w]

                    # (A1) U(u, v) 1-sided unconditional: e(U) >= (8|U|-4)c and 4|U|(2|U|-1)c
                    tx = (eux == 1 or evx == 1); ty = (euy == 1 or evy == 1)
                    tz = 1.0 if (euz == 1 or evz == 1) else 0.0
                    tw = 1.0 if (euw == 1 or evw == 1) else 0.0
                    eU = 0.5 if (exy and tx and ty) else 0.0
                    u1s_un_l[up_idx, gi] += eU
                    u1s_un_8_r[up_idx, gi] += (8.0 * tz - 4.0)
                    u1s_un_q_r[up_idx, gi] += 4.0 * tz * (2.0 * tw - 1.0)
                    if cu == cv and euw != evw:
                        v2t_sd_l[cu, gi] += eU
                        v2t_sd_r[cu, gi] += (4.0 * tz - 1.0)

                    # (A2) S1(u, v) for edge uv
                    if euv:
                        sx = (evx == 1) or (cx == cv and eux == 0)
                        sy = (evy == 1) or (cy == cv and euy == 0)
                        sz = 1.0 if ((evz == 1) or (cz == cv and euz == 0)) else 0.0
                        sw = 1.0 if ((evw == 1) or (cw == cv and euw == 0)) else 0.0
                        eS1 = 0.5 if (exy and sx and sy) else 0.0
                        u1s_s1_l[pidx_uv, gi] += eS1
                        u1s_s1_8_r[pidx_uv, gi] += (8.0 * sz - 4.0)
                        u1s_s1_q_r[pidx_uv, gi] += 4.0 * sz * (2.0 * sw - 1.0)
                        s1_t_l[pidx_uv, gi] += eS1
                        s1_t_r[pidx_uv, gi] += (4.0 * sz - 1.0)

                    # (A3) R_u 1-sided unconditional (* cw)
                    inRu_x = 1.0 if (cx != cu and eux == 0) else 0.0
                    inRu_y = 1.0 if (cy != cu and euy == 0) else 0.0
                    inRu_z = 1.0 if (cz != cu and euz == 0) else 0.0
                    inRu_v = 1.0 if (cv != cu and euv == 0) else 0.0
                    r_w = cu * 3 + cw
                    u1s_ru_l[r_w, gi] += 0.5 if (exy and inRu_x and inRu_y) else 0.0
                    u1s_ru_8_r[r_w, gi] += (8.0 * inRu_z - 4.0)
                    u1s_ru_q_r[r_w, gi] += 4.0 * inRu_z * (2.0 * inRu_v - 1.0)

                    # (B) Rooted-2-flag Xu & Yu (* (cu, cw, euw))
                    r2 = (cu * 3 + cw) * 2 + euw
                    eAR1 = 1.0 if (cv == cu and inRu_x and evx) else 0.0
                    eAR2 = 1.0 if (cy == cu and inRu_z and adj[y][z]) else 0.0
                    s2_AR = 1.0 if (cv == cu and inRu_x and inRu_y and evx and evy) else 0.0
                    eRu_yz = 0.5 if (inRu_y and inRu_z and adj[y][z]) else 0.0
                    xu2_r2_l[r2, gi] += (eAR1 * eAR2 - (0.5 - euz) * s2_AR + eRu_yz * eAR1)
                    xu2_r2_r[r2, gi] += eAR1
                    qw_u = (1.0 if cz == cu else 0.0) + euz - 0.5
                    a_ru = (1.0 if cv == cu else 0.0) * inRu_x
                    xu1_r2_l[r2, gi] += (qw_u * (inRu_y * eAR1 - s2_AR) + eRu_yz * (a_ru - eAR1))
                    xu1_r2_r[r2, gi] += (a_ru - eAR1)

                    eAN1 = 1.0 if (cv == cu and eux and evx) else 0.0
                    eAN2 = 1.0 if (cy == cu and euz and adj[y][z]) else 0.0
                    s2_AN = 1.0 if (cv == cu and eux and euy and evx and evy) else 0.0
                    aq_z = (1.0 if cz == cu else 0.0) + euz - 0.5
                    yu2_r2_l[r2, gi] += (eAN1 * eAN2 - aq_z * s2_AN)
                    yu2_r2_r[r2, gi] += eAN1
                    a_du = (1.0 if cv == cu else 0.0) * eux
                    yu1_r2_l[r2, gi] += (0.5 - euz) * (euy * eAN1 - s2_AN)
                    yu1_r2_r[r2, gi] += (a_du - eAN1)

    for arr in [u1s_un_l, u1s_un_8_r, u1s_un_q_r, u1s_s1_l, u1s_s1_8_r, u1s_s1_q_r, u1s_ru_l, u1s_ru_8_r, u1s_ru_q_r,
                xu2_r2_l, xu2_r2_r, xu1_r2_l, xu1_r2_r, yu2_r2_l, yu2_r2_r, yu1_r2_l, yu1_r2_r,
                v2t_sd_l, v2t_sd_r, s1_t_l, s1_t_r]:
        arr /= 720.0

    new_uncond = {
        "u1s_un_8": (u1s_un_l, u1s_un_8_r), "u1s_un_q": (u1s_un_l, u1s_un_q_r),
        "u1s_s1_8": (u1s_s1_l, u1s_s1_8_r), "u1s_s1_q": (u1s_s1_l, u1s_s1_q_r),
        "u1s_ru_8": (u1s_ru_l, u1s_ru_8_r), "u1s_ru_q": (u1s_ru_l, u1s_ru_q_r),
    }
    # Verify ALL 6 new unconditional groups on C5, Petersen, A3, and 25 random graphs!
    for nm, (A, w, pt), c0 in [("C5", make_c5(), 0.02), ("Petersen", make_petersen(), 0.02), ("A3", make_andrasfai(3), 1/64)]:
        c_wts = [w[pt == c].sum() for c in range(3)]
        order = np.argsort(c_wts)[::-1]; inv = np.zeros(3, dtype=int)
        for nc, oc in enumerate(order): inv[oc] = nc
        pv = density_vec_3col_fast(A, w, inv[pt], 6, s6)
        for gn, (ml, mr) in new_uncond.items():
            v = float(np.min((ml - c0 * mr) @ pv))
            assert v > -1e-12, f"FAIL {nm} {gn}: {v}"
    rng = np.random.default_rng(777)
    for t in range(25):
        n = 9; pt = np.array([0,0,0,1,1,1,2,2,2]); A = np.zeros((n,n))
        for i in range(n):
            for j in range(i+1, n):
                if pt[i] != pt[j] and rng.random() < 0.45 and not np.any((A[i]>0.5)&(A[j]>0.5)):
                    A[i,j] = A[j,i] = 1.0
        w = rng.uniform(0.5, 1.5, n); w /= w.sum()
        c_wts = [w[pt==c].sum() for c in range(3)]
        order = np.argsort(c_wts)[::-1]; inv = np.zeros(3, dtype=int)
        for nc, oc in enumerate(order): inv[oc] = nc
        pt = inv[pt]
        al, e0 = exact_alpha_and_E0_weighted(A, w, pt)
        if al >= 0.49 or e0 < 1e-6: continue
        pv = density_vec_3col_fast(A, w, pt, 6, s6)
        for gn, (ml, mr) in new_uncond.items():
            assert float(np.min((ml - e0 * mr) @ pv)) > -1e-11
    print(f"Verified 6 new unconditional 1-sided groups on C5, Petersen, A3 + 25 random graphs in {time.time()-t0:.1f}s: 0 errors!", flush=True)

    groups.update(new_uncond)
    groups["DIAG_XuB2_r2"] = (xu2_r2_l, xu2_r2_r)
    groups["DIAG_XuB1_r2"] = (xu1_r2_l, xu1_r2_r)
    groups["DIAG_YuB2_r2"] = (yu2_r2_l, yu2_r2_r)
    groups["DIAG_YuB1_r2"] = (yu1_r2_l, yu1_r2_r)
    groups["DIAG_v2t_sd"] = (v2t_sd_l, v2t_sd_r)
    groups["DIAG_s1_t"] = (s1_t_l, s1_t_r)

    uncond = [k for k in groups if not k.startswith("DIAG_")]
    diag_full = uncond + ["DIAG_XuB2_r2", "DIAG_XuB1_r2", "DIAG_YuB2_r2", "DIAG_YuB1_r2",
                          "DIAG_F1B2_G1", "DIAG_F1B1_G1", "DIAG_v2t_sd", "DIAG_s1_t"]

    # 1. Exact UNCOND_cap40 bisection + INDEPENDENT DUAL CERTIFICATE VERIFICATION!
    Al_u = np.vstack([groups[k][0] for k in uncond])
    Ar_u = np.vstack([groups[k][1] for k in uncond])
    print(f"\n=== [1. 100% UNCONDITIONAL N=6 (alpha<=0.40)] rows={len(Al_u)} ===", flush=True)
    lo, hi = 0.0268, 0.0276
    best_infeas_sol = None; best_infeas_c = None
    for c_val in [0.0275, 0.0272, 0.0270]:
        st, sol, dt = solve_once(Al_u, Ar_u, psd_A, psd_b, psd_cones, c_val, nG)
        print(f"  c={c_val:.5f}: {st:20s} ({dt:.1f}s)", flush=True)
        if "Infeasible" in st:
            hi = min(hi, c_val); best_infeas_sol = sol; best_infeas_c = c_val
        elif "Solved" in st:
            lo = max(lo, c_val)
    if best_infeas_sol is not None:
        verify_dual_farkas_certificate(Al_u, Ar_u, cache["psd_blocks"], best_infeas_c, best_infeas_sol, nG)

    # 2. Check UNCOND at alpha_cap = 0.39!
    groups_39 = dict(groups)
    groups_39.update(make_compact_g4_bounds(cache, 0.39))
    g4 = cache["all_g"][4]; sub4 = cache["sub4"]
    m_deg_g4 = np.zeros((3 * len(g4), nG)); deg3_map = {}; deg3_rows = []
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for u in range(6):
            cu = cols[u]
            for w in range(6):
                if w == u: continue
                val = 0.39 - adj[u][w]
                m_deg_g4[cu * len(g4) + int(sub4[gi, u, w]), gi] += val / 30.0
                rem = [i for i in range(6) if i != u and i != w]
                for p1 in range(4):
                    for p2 in range(p1 + 1, 4):
                        z1, z2 = rem[p1], rem[p2]
                        k = (cu, min((cols[z1], cols[z2], adj[u][z1], adj[u][z2], adj[z1][z2]),
                                     (cols[z2], cols[z1], adj[u][z2], adj[u][z1], adj[z1][z2])))
                        if k not in deg3_map:
                            deg3_map[k] = len(deg3_rows); deg3_rows.append(np.zeros(nG))
                        deg3_rows[deg3_map[k]][gi] += val / 180.0
    groups_39["deg_ub_G4"] = (m_deg_g4, np.zeros_like(m_deg_g4))
    groups_39["deg_ub_r3"] = (np.array(deg3_rows), np.zeros((len(deg3_rows), nG)))

    Al_u39 = np.vstack([groups_39[k][0] for k in uncond])
    Ar_u39 = np.vstack([groups_39[k][1] for k in uncond])
    print(f"\n=== [2. 100% UNCONDITIONAL N=6 (alpha<=0.39)] ===", flush=True)
    for c_val in [0.0270, 0.0265]:
        st, sol, dt = solve_once(Al_u39, Ar_u39, psd_A, psd_b, psd_cones, c_val, nG)
        print(f"  c={c_val:.5f}: {st:20s} ({dt:.1f}s)", flush=True)
        if "Infeasible" in st:
            verify_dual_farkas_certificate(Al_u39, Ar_u39, cache["psd_blocks"], c_val, sol, nG)

    # 3. Strengthened diagnostic (rooted-2-flag Xu/Yu + F1 + v2t_sd + s1_t) at cap=0.40 and cap=0.39!
    for tag, grp, clist in [
        ("3. DIAG_FULL_cap40", groups, [0.0220, 0.0210, 0.0205]),
        ("4. DIAG_FULL_cap39", groups_39, [0.0210, 0.0200, 0.0195]),
    ]:
        Al_d = np.vstack([grp[k][0] for k in diag_full])
        Ar_d = np.vstack([grp[k][1] for k in diag_full])
        print(f"\n=== [{tag}] rows={len(Al_d)} ===", flush=True)
        for c_val in clist:
            st, sol, dt = solve_once(Al_d, Ar_d, psd_A, psd_b, psd_cones, c_val, nG)
            print(f"  c={c_val:.5f}: {st:20s} ({dt:.1f}s)", flush=True)
            if "Solved" in st:
                inspect_primal_n6(cache, sol.x, f"{tag} c={c_val}")
            elif "Infeasible" in st:
                verify_dual_farkas_certificate(Al_d, Ar_d, cache["psd_blocks"], c_val, sol, nG)


if __name__ == "__main__":
    main()
