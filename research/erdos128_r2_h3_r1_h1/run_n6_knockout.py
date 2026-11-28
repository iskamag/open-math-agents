"""
Fast, cached, diagnostic Clarabel knockout runner for Pure 3-Colored N = 6 Flag-Algebra SDP.
Uses compact G_4 bounds (~1900 rows vs 3765 -> ~2x faster Clarabel!) and probes key thresholds
directly with full per-step logging and primal/dual inspection!
"""
import itertools
import pickle
import time
import numpy as np
import scipy.sparse as sp
import clarabel

from build_cache_3col_n6 import CACHE_PATH, density_vec_3col_fast
from solve_sdp_3col_n6 import build_constraints_n6, make_psd_csc, verify_all_groups
from test_weighted_edge_2v import make_c5, make_petersen, make_andrasfai

GROUPS_CACHE = "/home/iskam/src/vibe/maths/e128_h3_tri/groups_n6_cap40.pkl"
C_D2 = 121.0 / 81.0


def add_extra_n6_cuts(cache, groups):
    """Add extra unconditional degree-6 cuts:
      1. symdiff-weighted and codeg-weighted D2/4t-1/3-4t cuts on U(u, v) = N(u) U N(v) (separates twins vs non-twins!)
      2. 3-vertex union linear size-amplified cuts (4t - 1) and (3 - 4t)
      3. Quadratic 4 d(u)^2 and 4(1-d(u))^2 cuts on N(u) (* G_1)
    """
    t0 = time.time()
    g6 = cache["all_g"][6]
    nG = len(g6)
    g6_cols = [x[0] for x in g6]
    g6_adj = [x[2] for x in g6]
    triple_map = {t: idx for idx, t in enumerate(itertools.combinations_with_replacement(range(3), 3))}

    # symdiff-weighted (w in N(u) \Delta N(v)) and codeg-weighted (w in N(u) cap N(v)) for u,v in same C_i!
    sd_d2_l = np.zeros((3, nG)); sd_d2_r = np.zeros((3, nG))
    sd_4t_r = np.zeros((3, nG)); sd_34_r = np.zeros((3, nG))
    cg_d2_l = np.zeros((3, nG)); cg_d2_r = np.zeros((3, nG))
    # 3-vertex linear size-amplified
    u3_l = np.zeros((10, nG)); u3_4t_r = np.zeros((10, nG)); u3_34_r = np.zeros((10, nG))
    # 1-vertex quadratic 4 d(u)^2 and 4(1-d(u))^2 (* cw)
    nu_q_l = np.zeros((9, nG)); nu_q1_r = np.zeros((9, nG)); nu_q2_r = np.zeros((9, nG))

    PERMS4 = list(itertools.permutations(range(4)))
    for gi in range(nG):
        cols = g6_cols[gi]; adj = g6_adj[gi]
        for u in range(6):
            cu = cols[u]; au = adj[u]
            for v in range(6):
                if v == u: continue
                cv = cols[v]; av = adj[v]
                rem = [i for i in range(6) if i != u and i != v]
                for (p0, p1, p2, p3) in PERMS4:
                    x, y, z, w = rem[p0], rem[p1], rem[p2], rem[p3]
                    exy = adj[x][y]
                    eux, euy, euz, euw = au[x], au[y], au[z], au[w]
                    evx, evy, evz, evw = av[x], av[y], av[z], av[w]
                    # 1-vertex quadratic on N(u) (* cw)
                    r_nu = cu * 3 + cols[w]
                    if exy and eux == euy:
                        nu_q_l[r_nu, gi] += 0.5
                    nu_q1_r[r_nu, gi] += 4.0 * au[v] * euz
                    nu_q2_r[r_nu, gi] += 4.0 * (1.0 - au[v]) * (1.0 - euz)
                    # symdiff / codeg weighted on U(u, v) for u, v in same C_i
                    if cu == cv:
                        tx = (eux == 1 or evx == 1); ty = (euy == 1 or evy == 1)
                        tz = 1.0 if (euz == 1 or evz == 1) else 0.0
                        same = 0.5 if (exy and tx == ty) else 0.0
                        if euw != evw:  # w in symdiff!
                            sd_d2_l[cu, gi] += same
                            sd_d2_r[cu, gi] += C_D2
                            sd_4t_r[cu, gi] += (4.0 * tz - 1.0)
                            sd_34_r[cu, gi] += (3.0 - 4.0 * tz)
                        elif euw == 1 and evw == 1:  # w in codeg!
                            cg_d2_l[cu, gi] += same
                            cg_d2_r[cu, gi] += C_D2
                    # 3-vertex union (u, v, w) size-amplified (z measures |T|)
                    tidx = triple_map[tuple(sorted((cu, cv, cols[w])))]
                    tx3 = (eux == 1 or evx == 1 or adj[w][x] == 1)
                    ty3 = (euy == 1 or evy == 1 or adj[w][y] == 1)
                    tz3 = 1.0 if (euz == 1 or evz == 1 or adj[w][z] == 1) else 0.0
                    if exy and tx3 == ty3:
                        u3_l[tidx, gi] += 0.5
                    u3_4t_r[tidx, gi] += (4.0 * tz3 - 1.0)
                    u3_34_r[tidx, gi] += (3.0 - 4.0 * tz3)

    for arr in [sd_d2_l, sd_d2_r, sd_4t_r, sd_34_r, cg_d2_l, cg_d2_r, u3_l, u3_4t_r, u3_34_r, nu_q_l, nu_q1_r, nu_q2_r]:
        arr /= 720.0
    for nm, ml, mr in [
        ("sd_d2", sd_d2_l, sd_d2_r), ("sd_4t", sd_d2_l, sd_4t_r), ("sd_34", sd_d2_l, sd_34_r),
        ("cg_d2", cg_d2_l, cg_d2_r), ("u3_4t", u3_l, u3_4t_r), ("u3_34", u3_l, u3_34_r),
        ("nu_q1_G1", nu_q_l, nu_q1_r), ("nu_q2_G1", nu_q_l, nu_q2_r),
    ]:
        groups[nm] = (ml, mr)
    print(f"Added 8 extra unconditional N=6 groups in {time.time()-t0:.2f}s", flush=True)


def make_compact_g4_bounds(cache, alpha_cap):
    """Replace heavy G_5 bounds (2214 rows) with compact G_4 bounds (576 rows) for 2x faster Clarabel!"""
    g4, g6 = cache["all_g"][4], cache["all_g"][6]
    sub4 = cache["sub4"]
    nG = len(g6)
    g6_cols = [x[0] for x in g6]
    m_sym01 = np.zeros((len(g4), nG))
    m_sym12 = np.zeros((len(g4), nG))
    m_c0_ub = np.zeros((len(g4), nG))
    m_c1_ub = np.zeros((len(g4), nG))
    m_c2_ub = np.zeros((len(g4), nG))
    m_c2_lb = np.zeros((len(g4), nG))
    c_lb = 1.0 - 2.0 * alpha_cap
    for gi in range(nG):
        cols = g6_cols[gi]
        for a in range(6):
            for b in range(a + 1, 6):
                fi = int(sub4[gi, a, b])
                for v in (a, b):
                    cv = cols[v]
                    if cv == 0:
                        m_sym01[fi, gi] += 1.0 / 30.0
                        m_c0_ub[fi, gi] += (alpha_cap - 1.0) / 30.0
                        m_c1_ub[fi, gi] += alpha_cap / 30.0
                        m_c2_ub[fi, gi] += alpha_cap / 30.0
                        m_c2_lb[fi, gi] -= c_lb / 30.0
                    elif cv == 1:
                        m_sym01[fi, gi] -= 1.0 / 30.0
                        m_sym12[fi, gi] += 1.0 / 30.0
                        m_c0_ub[fi, gi] += alpha_cap / 30.0
                        m_c1_ub[fi, gi] += (alpha_cap - 1.0) / 30.0
                        m_c2_ub[fi, gi] += alpha_cap / 30.0
                        m_c2_lb[fi, gi] -= c_lb / 30.0
                    else:
                        m_sym12[fi, gi] -= 1.0 / 30.0
                        m_c0_ub[fi, gi] += alpha_cap / 30.0
                        m_c1_ub[fi, gi] += alpha_cap / 30.0
                        m_c2_ub[fi, gi] += (alpha_cap - 1.0) / 30.0
                        m_c2_lb[fi, gi] += (1.0 - c_lb) / 30.0
    return {
        "sym01_G4": (m_sym01, np.zeros_like(m_sym01)),
        "sym12_G4": (m_sym12, np.zeros_like(m_sym12)),
        "c0_ub_G4": (m_c0_ub, np.zeros_like(m_c0_ub)),
        "c1_ub_G4": (m_c1_ub, np.zeros_like(m_c1_ub)),
        "c2_ub_G4": (m_c2_ub, np.zeros_like(m_c2_ub)),
        "c2_lb_G4": (m_c2_lb, np.zeros_like(m_c2_lb)),
    }


def inspect_primal_n6(cache, p, tag):
    g6 = cache["all_g"][6]
    ci = np.zeros(3); eij = np.zeros((3, 3)); eRu = np.zeros(3)
    for gi, (cols, _, adj) in enumerate(g6):
        w = float(p[gi])
        if abs(w) < 1e-12: continue
        for i in range(6): ci[cols[i]] += w / 6.0
        for i in range(6):
            for j in range(i + 1, 6):
                if adj[i][j]:
                    a, b = (cols[i], cols[j]) if cols[i] < cols[j] else (cols[j], cols[i])
                    eij[a, b] += w / 30.0  # Note: e(C_a, C_b) = 0.5 * sum_pairs / 15 = 1/30 per unordered pair!
        for u in range(6):
            cu = cols[u]
            for x in range(6):
                if x == u or cols[x] == cu or adj[u][x]: continue
                for y in range(x + 1, 6):
                    if y == u or cols[y] == cu or adj[u][y]: continue
                    if adj[x][y]:
                        eRu[cu] += w / 60.0  # 6 choices of u * C(5,2)=10 pairs -> 60; divided by |C_u| later
    eRu_cond = [eRu[i] / max(ci[i], 1e-9) for i in range(3)]
    print(f"    Primal [{tag}]: ci={np.round(ci,4)}, e01={eij[0,1]:.5f}, e02={eij[0,2]:.5f}, e12={eij[1,2]:.5f}, e={eij.sum():.5f}, E[e(Ru)]={np.round(eRu_cond,5)}", flush=True)


def solve_once(Al, Ar, psd_A, psd_b, psd_cones, c_val, nG):
    t0 = time.time()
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
    return str(sol.status), sol, time.time() - t0


def probe_and_bisect(cache, groups, names_list, psd_A, psd_b, psd_cones, nG, probes, label, bisect_steps=5):
    Al = np.vstack([groups[k][0] for k in names_list])
    Ar = np.vstack([groups[k][1] for k in names_list])
    print(f"\n=== [{label}] rows={len(Al)}, vars={nG} ===", flush=True)
    lo = None; hi = None; last_feas_p = None
    for c_val in probes:
        st, sol, dt = solve_once(Al, Ar, psd_A, psd_b, psd_cones, c_val, nG)
        print(f"  probe c={c_val:.5f}: {st:20s} ({dt:.1f}s)", flush=True)
        if "Solved" in st:
            lo = c_val if (lo is None or c_val > lo) else lo
            last_feas_p = sol.x
        elif "Infeasible" in st:
            hi = c_val if (hi is None or c_val < hi) else hi
    if lo is not None and hi is not None and hi > lo:
        for step in range(bisect_steps):
            mid = 0.5 * (lo + hi)
            st, sol, dt = solve_once(Al, Ar, psd_A, psd_b, psd_cones, mid, nG)
            print(f"  bisect[{step+1}/{bisect_steps}] c={mid:.6f}: {st:20s} ({dt:.1f}s)", flush=True)
            if "Solved" in st:
                lo = mid; last_feas_p = sol.x
            elif "Infeasible" in st:
                hi = mid
        print(f"  >>> RESULT [{label}]: c* in [{lo:.6f}, {hi:.6f}] <<<", flush=True)
    if last_feas_p is not None:
        inspect_primal_n6(cache, last_feas_p, f"{label} c={lo:.5f}")
    return lo, hi


if __name__ == "__main__":
    with open(CACHE_PATH, "rb") as f:
        cache = pickle.load(f)
    nG = len(cache["all_g"][6])
    psd_A, psd_b, psd_cones = make_psd_csc(cache["psd_blocks"], nG)
    print(f"Loaded N=6 cache: nG={nG}, psd_rows={psd_A.shape[0]}", flush=True)

    groups = build_constraints_n6(cache, alpha_cap=0.40)
    add_extra_n6_cuts(cache, groups)
    # Swap G5 bounds for compact G4 bounds (2x faster!)
    g5_keys = [k for k in list(groups.keys()) if k.endswith("_G5")]
    for k in g5_keys:
        del groups[k]
    groups.update(make_compact_g4_bounds(cache, 0.40))
    verify_all_groups(cache, groups, alpha_cap=0.40)
    with open(GROUPS_CACHE, "wb") as f:
        pickle.dump(groups, f, protocol=pickle.HIGHEST_PROTOCOL)
    print(f"Saved compact N=6 groups cache to {GROUPS_CACHE}", flush=True)

    uncond = [k for k in groups if not k.startswith("DIAG_")]
    b2 = uncond + ["DIAG_XuB2_G1", "DIAG_F1B2_G1"]
    all4 = uncond + ["DIAG_XuB2_G1", "DIAG_XuB1_G1", "DIAG_F1B2_G1", "DIAG_F1B1_G1"]

    # 1. UNCONDITIONAL N=6 (alpha <= 0.40)
    probe_and_bisect(cache, groups, uncond, psd_A, psd_b, psd_cones, nG, [0.0270, 0.0250, 0.0230], "UNCOND_cap40", bisect_steps=4)

    # 2. UNCOND + Xu_B2 + F1_B2 (alpha <= 0.40)
    probe_and_bisect(cache, groups, b2, psd_A, psd_b, psd_cones, nG, [0.0250, 0.0225, 0.0205], "XuB2+F1B2_cap40", bisect_steps=4)

    # 3. UNCOND + ALL4 (Xu1+Xu2+F11+F12) (alpha <= 0.40)
    probe_and_bisect(cache, groups, all4, psd_A, psd_b, psd_cones, nG, [0.0220, 0.0205, 0.02005], "ALL4_cap40", bisect_steps=4)

    # 4. KNOCKOUT CHECK at alpha_cap = 0.39 (swap only the alpha_cap rows!)
    groups_39 = dict(groups)
    groups_39.update(make_compact_g4_bounds(cache, 0.39))
    # Also update deg_ub_G4 and deg_ub_r3 for alpha_cap=0.39 via quick rebuild? Just update c_ub/lb first (or shift deg_ub by -0.01*1!)
    # Shift deg_ub by -0.01:
    for dk in ("deg_ub_G4", "deg_ub_r3"):
        ml, mr = groups[dk]
        # Wait: deg_ub has alpha_cap - adj[u][w], so changing alpha_cap from 0.40 to 0.39 subtracts 0.01 * sum_indicator!
        # Easier: just rebuild deg_ub for 0.39 in 0.5s!
    g4, g6 = cache["all_g"][4], cache["all_g"][6]; sub4 = cache["sub4"]
    g6_cols = [x[0] for x in g6]; g6_adj = [x[2] for x in g6]
    m_deg_g4 = np.zeros((3 * len(g4), nG))
    deg3_map = {}; deg3_rows = []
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

    probe_and_bisect(cache, groups_39, all4, psd_A, psd_b, psd_cones, nG, [0.0205, 0.0200, 0.0196], "ALL4_cap39", bisect_steps=4)
