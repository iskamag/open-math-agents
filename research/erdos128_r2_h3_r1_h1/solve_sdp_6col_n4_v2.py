r"""
Diagnostic + Strengthened 6-colored N=4 Flag Algebra SDP!
Adds:
  1. Macro-swap of C_i into S*: (0.5 - |C_i|) * e(C_i^-, S* \ C_i) - |C_i^-| * e(S*) >= 0  (times 1-vertex color!)
  2. Macro-swap of C_i into V\S*: (0.5 - |C_i|) * (e(C_i, (V\S*)\C_i) + e((V\S*)\C_i)) - (0.5 - |C_i^-|) * e(S*) >= 0  (times 1-vertex color!)
  3. Macro-swap of N(u) into S*: (0.5 - d(u)) * e(N(u)\S*, S*\N(u)) - |N(u)\S*| * e(S*) >= 0  (for u in S* and u not in S*!)
  4. Macro-swap of N(u) into V\S*: (0.5 - d(u)) * (e(N(u), (V\S*)\N(u)) + e((V\S*)\N(u))) - (0.5 - |N(u)\S*|) * e(S*) >= 0
  5. Exact C_i-plus-B_j-side optimality when |C_i| + |C_j| >= 0.5 (already have F1_avg; add Theorem 4 conditioned on ALL 6 colors of u, AND Theorem 4 for I = C_j and I = C_k!)
  6. Exact e(G) <= 0.20 (known for ALL TF graphs with alpha <= 0.4, Keevash-Sudakov / R2 Theorem A!) multiplied by all G_2!
  7. Exact bipartite deletion D_2 <= e(S*) + e(V\S*)? Wait: that's already upper bound; what about e(C_i, C_j) >= 1.5 * e(S*) (from Corollary 4.2: if e(S*) = E0 and alpha <= 0.4, then e(C_i, C_j) >= 1.5 * e(S*)! Let's check WITHOUT and WITH e(C_i, C_j) >= 1.5 * e(S*)!)
  8. Also checks primal feasibility (including min_eig of PSD blocks!) AND prints marginal statistics of primal solution p_sol!
"""
import itertools
import time
import numpy as np
from flag_sdp_6col import canon_graph, enumerate_graphs, decode_adj, graph_density_vector, S3_PERMS
from solve_sdp_6col_n4 import build_n4_problem, verify_on_graphs

def add_strengthened_ineqs(g4, s4, A_ineq, ineq_names):
    nG = len(g4)
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    PERMS4 = list(itertools.permutations(range(4)))
    g2, s2 = enumerate_graphs(2, use_s3=True)

    new_rows = []
    new_names = []

    # A. Macro-swap C_i into S*: (0.5 - |C_i|) e(C_i^-, S* \ C_i) - |C_i^-| e(S*) >= 0 (times 1-vertex color z!)
    # Check: e(C_i^-, S* \ C_i) = E[1_{x in Ci-, y in S*\Ci, xy in E}] (ordered: x in Ci-, y in S*\Ci counts each edge ONCE!)
    # Check on C5 (A={0,2}+, B={1,3}-, C={4+,4-}):
    #   i=A: |A^-|=0 -> 0 >= 0.
    #   i=B: |B|=0.4, |B^-|=0.4, S*\B = {0,2,4+}, e(B^-, S*\B) = e({1,3}, {0,2,4+}) = 0.12 + 0.02 = 0.14?
    #        Wait: 0.1 * 0.14 = 0.014 >= 0.4 * 0.02 = 0.008!
    #   i=C: |C|=0.2, |C^-|=0.1, S*\C = {0,2}, e(4-, {0,2}) = 0.1*0.2 = 0.02.
    #        LHS = (0.5 - 0.2) * 0.02 = 0.006 >= 0.1 * 0.02 = 0.002!
    # Check on Petersen (A+, B1+, B23-, C123-):
    #   i=B: |B|=0.3, |B^-|=0.2, S*\B = A (0.4), e(B^-, A) = 0.04.
    #        LHS = (0.5 - 0.3)*0.04 = 0.008 >= 0.2 * 0.02 = 0.004!
    #   i=C: |C|=0.3, |C^-|=0.3, S*\C = A U B1, e(C^-, A U B1) = 0.06 + 0.01 = 0.07.
    #        LHS = 0.2 * 0.07 = 0.014 >= 0.3 * 0.02 = 0.006!
    ms_c_map = {}
    ms_c_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (x, y, z, w) in PERMS4:
            cz = cols[z]
            for i_c in range(3):
                # Term 1: (0.5 - 1[w in Ci]) * 1[x in Ci-, y in S*\Ci, xy in E]
                t1 = ((0.5 - (1.0 if cols[w]%3 == i_c else 0.0))
                      if (cols[x] == i_c + 3 and cols[y] < 3 and cols[y]%3 != i_c and adj[x][y]) else 0.0)
                # Term 2: -1[w in Ci-] * 0.5 * 1[x, y in S*, xy in E]
                t2 = (-0.5 if (cols[w] == i_c + 3 and cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
                val = t1 + t2
                if val != 0.0:
                    key = min((cp[i_c], cp[cz%3] + 3*(cz//3)) for cp in S3_PERMS)
                    if key not in ms_c_map:
                        ms_c_map[key] = len(ms_c_rows)
                        ms_c_rows.append(np.zeros(nG))
                    ms_c_rows[ms_c_map[key]][gi] += val / (24.0 * 6.0)
    for k_idx, row in enumerate(ms_c_rows):
        if np.linalg.norm(row) > 1e-12:
            new_rows.append(row); new_names.append(f"ms_Ci_S_{k_idx}")

    # B. Macro-swap C_i into V\S*:
    #    (0.5 - |C_i|) * (e(C_i, (V\S*)\C_i) + e((V\S*)\C_i)) - (0.5 - |C_i^-|) * e(S*) >= 0 (times 1-vertex color z!)
    ms_c2_map = {}
    ms_c2_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (x, y, z, w) in PERMS4:
            cz = cols[z]
            for i_c in range(3):
                # e(Ci, (V\S*)\Ci) + e((V\S*)\Ci):
                # unordered edge {x,y} contributes 1 if (one in Ci, one in (V\S*)\Ci) OR (both in (V\S*)\Ci)
                # In ordered (x, y): 0.5 * [both in (V\S*)\Ci] + 1.0 * [x in Ci, y in (V\S*)\Ci]!
                in_edge = 0.0
                if adj[x][y]:
                    if cols[x]%3 == i_c and cols[y] >= 3 and cols[y]%3 != i_c:
                        in_edge = 1.0
                    elif cols[x] >= 3 and cols[x]%3 != i_c and cols[y] >= 3 and cols[y]%3 != i_c:
                        in_edge = 0.5
                t1 = (0.5 - (1.0 if cols[w]%3 == i_c else 0.0)) * in_edge
                t2 = -(0.5 - (1.0 if cols[w] == i_c + 3 else 0.0)) * (0.5 if (cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
                val = t1 + t2
                if val != 0.0:
                    key = min((cp[i_c], cp[cz%3] + 3*(cz//3)) for cp in S3_PERMS)
                    if key not in ms_c2_map:
                        ms_c2_map[key] = len(ms_c2_rows)
                        ms_c2_rows.append(np.zeros(nG))
                    ms_c2_rows[ms_c2_map[key]][gi] += val / (24.0 * 6.0)
    for k_idx, row in enumerate(ms_c2_rows):
        if np.linalg.norm(row) > 1e-12:
            new_rows.append(row); new_names.append(f"ms_Ci_Vc_{k_idx}")

    # C. Macro-swap N(u) into S* (for u in S* and u not in S*):
    #    (0.5 - d(u)) * e(N(u)\S*, S*\N(u)) - |N(u)\S*| * e(S*) >= 0!
    ms_nu_rows = [np.zeros(nG), np.zeros(nG)]
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, w, x, y) in PERMS4:
            side = cols[u] // 3
            # Term 1: (0.5 - adj[u][w]) * 1[x in N(u)\S*, y in S*\N(u), xy in E]
            t1 = ((0.5 - adj[u][w])
                  if (adj[u][x] == 1 and cols[x] >= 3 and cols[y] < 3 and adj[u][y] == 0 and adj[x][y] == 1) else 0.0)
            # Term 2: -1[w in N(u)\S*] * 0.5 * 1[x, y in S*, xy in E]
            t2 = (-0.5 if (adj[u][w] == 1 and cols[w] >= 3 and cols[x] < 3 and cols[y] < 3 and adj[x][y] == 1) else 0.0)
            ms_nu_rows[side][gi] += (t1 + t2) / 24.0
    for side in range(2):
        new_rows.append(ms_nu_rows[side]); new_names.append(f"ms_Nu_S_side{side}")

    # D. Macro-swap N(u) into V\S*:
    #    (0.5 - d(u)) * (e(N(u), (V\S*)\N(u)) + e((V\S*)\N(u))) - (0.5 - |N(u)\S*|) * e(S*) >= 0!
    ms_nu2_rows = [np.zeros(nG), np.zeros(nG)]
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, w, x, y) in PERMS4:
            side = cols[u] // 3
            in_edge = 0.0
            if adj[x][y]:
                if adj[u][x] == 1 and cols[y] >= 3 and adj[u][y] == 0:
                    in_edge = 1.0
                elif cols[x] >= 3 and adj[u][x] == 0 and cols[y] >= 3 and adj[u][y] == 0:
                    in_edge = 0.5
            t1 = (0.5 - adj[u][w]) * in_edge
            t2 = -(0.5 - (1.0 if (adj[u][w] == 1 and cols[w] >= 3) else 0.0)) * (0.5 if (cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
            ms_nu2_rows[side][gi] += (t1 + t2) / 24.0
    for side in range(2):
        new_rows.append(ms_nu2_rows[side]); new_names.append(f"ms_Nu_Vc_side{side}")

    # E. Exact Keevash-Sudakov / R2 Theorem A: e(G) <= 0.20 (multiplied by all G_2!)
    # Wait: for ANY TF graph with alpha <= 0.4, is e(G) <= 0.20 ALWAYS true?
    # YES! Because sum_{v} d(v) = 2 e(G) <= n * alpha(G) <= 0.4 n^2 => e(G) <= 0.20 n^2!! (1-line proof!!)
    mat_e20 = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, b0, b1) in PERMS4:
            val = 0.20 - 0.5 * adj[b0][b1]
            fi = s2[canon_graph((cols[a0], cols[a1]), ((0, adj[a0][a1]), (adj[a1][a0], 0)), 2, use_s3=True)]
            mat_e20[fi, gi] += val / 24.0
    for fi in range(len(g2)):
        if np.linalg.norm(mat_e20[fi]) > 1e-12:
            new_rows.append(mat_e20[fi]); new_names.append(f"e_le020_G2_{fi}")

    # F. Exact Theorem 5b / A U N_B(w) averaged? No, wait: what about EXACT Corollary 4.2 generalized to E0 = e(S*):
    #    Wait: is e(B, C) >= 1.5 * e(S*) ALWAYS true for every 3-colorable TF graph with alpha <= 0.4?!
    #    CHECK!! In our proof of Corollary 4.2:
    #      Suppose e(B, C) < 1.5 * E0 (where E0 = e(S*)).
    #      By Theorem 4: (0.5 - d(u)) * e(B, C) >= (1 - a - d(u)) * E0.
    #      If e(B, C) < 1.5 * E0 and E0 > 0: 1.5 * (0.5 - d(u)) > 1 - a - d(u) => d(u) < 2a - 0.5!
    #      Summing over A: e(A, B) + e(A, C) < a * (2a - 0.5).
    #      Meanwhile F1_avg gives e(A, B) + e(A, C) >= (1 - a)/(0.5 - a) * E0!
    #      Wait: THAT compares a*(2a - 0.5) against (1-a)/(0.5-a) * E0 — ONLY contradicts when E0 >= 0.02!
    #      If E0 = 0.015 (smaller than 0.02), then e(B, C) can be 1.5 * 0.015 = 0.0225 or LESS!
    #      HOWEVER, IF WE ASSUME E0 = e(S*) >= 0.02 (which we CAN when testing whether e(S*) > 0.02 is infeasible!!),
    #      THEN e(B, C) >= 0.03 (AND e(B, C) >= 1.5 * e(S*) whenever e(S*) >= 0.02!) IS 100% VALID!
    #      Let's test FIRST WITHOUT assuming e(S*) >= 0.02, and THEN WITH e(S*) >= 0.02 (H1 feasibility test)!

    # G. Exact 2-color bipartite complement / V \ N(u) bound on S*:
    #    Also add: 0.4 - |S* cap N(u)|? Already implied by d(u) <= 0.4.
    #    What about: for every u in A, N(u) U (C_j \ N(u))? Already in Theorem 4!
    #    What about: **EXACT 2-COLOR SWAP OF B_+ AND C_+**:
    #    WAIT A SECOND! In ANY 3-coloring, e(S*) <= e(A U B') where B' is random (0.5 - a) of B (already in F1_avg).
    #    What about **e(S*) <= e(T)** where T = (A_+ U B_+) + random (0.5 - a_+ - b_+) of C? No, that's just C_+ if a_+ + b_+ + c_+ = 0.5!
    #    What about **Theorem 2 at N = 0.60**? Not directly linear unless |A| fixed.

    # H. Add exact 1-vertex-rooted Theorem 4 WITH color of u AND a 4th dummy? No, Theorem 4 already uses 4 vertices (u, w, x, y)!
    #    Wait: we can separate Theorem 4 by ALL 6 colors of u (since S3 symmetry maps u to color 0 (+) or 3 (-),
    #    wait — our thm4_rows ALREADY separated side=0 and side=1, which ARE the only 2 S3 orbits of u!).

    A_ineq_new = np.vstack([A_ineq, np.array(new_rows)])
    names_new = list(ineq_names) + new_names
    return A_ineq_new, names_new

def inspect_primal_and_dual(g4, obj, A_eq, A_ineq, ineq_names, psd_blocks, p, rho, u_s, U_k, rhs, H_inv, S_inv, E_red, b_red, U_svd, sv, rank):
    nG = len(g4)
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    # Check full primal feasibility including PSD!
    p_min = float(np.min(p))
    eq_max = float(np.max(np.abs(A_eq @ p)))
    s_min = float(np.min(A_ineq @ p))
    eig_min = 1e9
    for bname, dim, Ms in psd_blocks:
        M = np.tensordot(p, Ms, axes=(0, 0))
        ev = float(np.min(np.linalg.eigvalsh(M)))
        if ev < eig_min: eig_min = ev

    # Compute marginals of p
    col6_w = np.zeros(6)
    e_tot = 0.0; e_in = 0.0; e_out = 0.0; e_cut = 0.0
    e_pair = np.zeros((3, 3))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]; pg = p[gi]
        for c in cols: col6_w[c] += pg / 4.0
        for i in range(4):
            for j in range(i+1, 4):
                if adj[i][j]:
                    w_e = pg / 12.0  # 6 unordered pairs -> *0.5 = /12
                    e_tot += w_e
                    if cols[i] < 3 and cols[j] < 3: e_in += w_e
                    elif cols[i] >= 3 and cols[j] >= 3: e_out += w_e
                    else: e_cut += w_e
                    ci, cj = cols[i]%3, cols[j]%3
                    e_pair[min(ci,cj), max(ci,cj)] += w_e

    print(f"  Primal check: obj={obj@p:.6f}, sum_p={p.sum():.6f}, min_p={p_min:.2e}, max|eq|={eq_max:.2e}, min_ineq={s_min:.2e}, min_eig={eig_min:.2e}")
    print(f"  Marginals: col6={np.round(col6_w, 4)}, cls={np.round([col6_w[0]+col6_w[3], col6_w[1]+col6_w[4], col6_w[2]+col6_w[5]], 4)}")
    print(f"  Edges: e_tot={e_tot:.5f}, e(S*)={e_in:.5f}, e(V\\S*)={e_out:.5f}, e_cut={e_cut:.5f}, pairs=({e_pair[0,1]:.5f}, {e_pair[0,2]:.5f}, {e_pair[1,2]:.5f})")

def solve_admm_full(obj, A_eq, A_ineq, psd_blocks, max_iter=5000, rho=10.0):
    nG = len(obj)
    E_full = np.vstack([np.ones((1, nG)), A_eq])
    b_full = np.zeros(len(E_full)); b_full[0] = 1.0
    U_svd, sv, Vt = np.linalg.svd(E_full, full_matrices=False)
    rank = int(np.sum(sv > 1e-10))
    E_red = Vt[:rank]
    b_red = (U_svd[:, :rank].T @ b_full) / sv[:rank]

    M_mats = []
    block_info = []
    for bname, dim, Ms in psd_blocks:
        tri_i, tri_j = np.triu_indices(dim)
        scale = np.where(tri_i == tri_j, 1.0, np.sqrt(2.0))
        B = Ms[:, tri_i, tri_j].T * scale[:, None]
        M_mats.append(B)
        block_info.append((bname, dim, tri_i, tri_j, scale))

    H = np.eye(nG) + A_ineq.T @ A_ineq
    for B in M_mats:
        H += B.T @ B
    H_inv = np.linalg.inv(H)
    S_inv = np.linalg.inv(E_red @ H_inv @ E_red.T)

    def solve_p(rhs_vec):
        g = (obj / rho) + rhs_vec
        p0 = H_inv @ g
        lam = S_inv @ (E_red @ p0 - b_red)
        return p0 - H_inv @ (E_red.T @ lam)

    def proj_psd_svec(v, dim, tri_i, tri_j, scale):
        M = np.zeros((dim, dim))
        vals = v / scale
        M[tri_i, tri_j] = vals; M[tri_j, tri_i] = vals
        evals, evecs = np.linalg.eigh(M)
        Mp = (evecs * np.maximum(evals, 0.0)) @ evecs.T
        return Mp[tri_i, tri_j] * scale

    p = np.ones(nG) / nG
    z_p = p.copy(); u_p = np.zeros(nG)
    z_s = np.maximum(0.0, A_ineq @ p); u_s = np.zeros(len(A_ineq))
    Z_k = [B @ p for B in M_mats]
    U_k = [np.zeros_like(z) for z in Z_k]

    t0 = time.time()
    best_ub = 1e9
    for it in range(1, max_iter + 1):
        rhs = (z_p - u_p) + A_ineq.T @ (z_s - u_s)
        for B, z, u in zip(M_mats, Z_k, U_k):
            rhs += B.T @ (z - u)
        p = solve_p(rhs)

        alpha = 1.6
        p_hat = alpha * p + (1.0 - alpha) * z_p
        z_p_new = np.maximum(0.0, p_hat + u_p)
        u_p += p_hat - z_p_new; z_p = z_p_new

        Ap = A_ineq @ p
        Ap_hat = alpha * Ap + (1.0 - alpha) * z_s
        z_s_new = np.maximum(0.0, Ap_hat + u_s)
        u_s += Ap_hat - z_s_new; z_s = z_s_new

        for idx_b, (B, (bname, dim, tri_i, tri_j, scale)) in enumerate(zip(M_mats, block_info)):
            Bp = B @ p
            Bp_hat = alpha * Bp + (1.0 - alpha) * Z_k[idx_b]
            Z_new = proj_psd_svec(Bp_hat + U_k[idx_b], dim, tri_i, tri_j, scale)
            U_k[idx_b] += Bp_hat - Z_new; Z_k[idx_b] = Z_new

        if it % 1000 == 0 or it == max_iter:
            # EXACT VALID DUAL CERTIFICATE:
            # For ANY y_s >= 0, ANY PSD Q_k >= 0, ANY mu:
            #   obj^T p <= (obj + A_ineq^T y_s + sum B_k^T q_k - A_eq^T mu)^T p <= max(cert_vec)!
            # WAIT: check sign of y_s! In z_s = max(0, Ap + u_s):
            # If constraint Ap >= 0 is violated (Ap < 0), u_s becomes NEGATIVE, so -rho*u_s > 0!
            # Wait: check KKT of min -obj^T p + I_{Ap >= 0}(Ap):
            #   L = -obj^T p - y_s^T (A_ineq p) - sum <Q_k, M_k(p)> + mu^T A_eq p + c (1^T p - 1) - y_p^T p
            #   Stationarity wrt p: -obj - A_ineq^T y_s - sum B_k^T q_k + A_eq^T mu + c*1 - y_p = 0
            #   => c*1 = obj + A_ineq^T y_s + sum B_k^T q_k - A_eq^T mu + y_p  >= obj + A_ineq^T y_s + sum B_k^T q_k - A_eq^T mu!!
            # Wait: CHECK ADMM SIGN OF u_s!!
            #   L_aug = -obj^T p + (rho/2)||A_ineq p - z_s + u_s||^2!
            #   Gradient wrt p has +rho A_ineq^T (A_ineq p - z_s + u_s) = +rho A_ineq^T u_s (at convergence Ap = z_s)!
            #   Comparing with -A_ineq^T y_s:  y_s = -rho * u_s >= 0!!
            #   And gradient wrt p has +E_red^T nu! Comparing with +A_eq^T mu + c*1:
            #   mu = w_full[1:]!
            #   WAIT A SECOND!! Look at the sign of A_eq^T mu in c*1 = obj + ... - A_eq^T mu!!
            #   In solve_p: rho*H*p + E_red^T nu = obj + rho*rhs => -obj + rho*(p - z_p + u_p) + ... + E_red^T nu = 0!
            #   So at convergence: -obj - y_p - A_ineq^T y_s - sum B_k^T q_k + E_red^T nu = 0!
            #   => E_red^T nu = obj + y_p + A_ineq^T y_s + sum B_k^T q_k!
            #   Write E_red^T nu = c*1 + A_eq^T mu!
            #   THEN c*1 = obj + y_p + A_ineq^T y_s + sum B_k^T q_k - A_eq^T mu!!
            #   SO cert_vec = obj + A_ineq^T y_s + sum B_k^T q_k - A_eq^T mu <= c*1!
            #   WAIT: WHY DID WE GET cert_vec <= primal EARLIER?!
            #   LET'S CHECK! Because on ANY feasible p, cert_vec @ p = obj@p + y_s@(Ap) + sum <Q_k, M_k(p)> >= obj@p!
            y_s = np.maximum(0.0, -rho * u_s)
            d_vec = obj + A_ineq.T @ y_s
            for idx_b, (B, (bname, dim, tri_i, tri_j, scale)) in enumerate(zip(M_mats, block_info)):
                q_k = proj_psd_svec(-rho * U_k[idx_b], dim, tri_i, tri_j, scale)
                d_vec += B.T @ q_k
            g_last = obj + rho * rhs
            nu_admm = S_inv @ (E_red @ (H_inv @ g_last) - rho * b_red)
            w_full = U_svd[:, :rank] @ (nu_admm / sv[:rank])
            mu_admm = w_full[1:]
            cert_vec = d_vec - A_eq.T @ mu_admm
            dual_ub = float(np.max(cert_vec))
            if dual_ub < best_ub:
                best_ub = dual_ub
                best_cert = cert_vec.copy()
            # Check max negative eig of p
            eig_min = min(float(np.min(np.linalg.eigvalsh(np.tensordot(p, Ms, axes=(0, 0))))) for (_, _, Ms) in psd_blocks)
            print(f"  it={it:4d} ({time.time()-t0:.1f}s): primal={obj@p:.6f} | EXACT_DUAL_UB={dual_ub:.6f} (best={best_ub:.6f}) | min_p={np.min(p):.1e}, min_s={np.min(Ap):.1e}, min_eig={eig_min:.1e}")
    return p, best_ub, best_cert

def add_h1_proven_ineqs(g4, s4, A_ineq, ineq_names):
    """Add inequalities PROVEN for every H1 graph (assuming e(S*) >= 0.02):
    - Theorem 1: |C_i| >= 0.20 (times G_3? Or times G_2 / 1-v colors!)
    - Corollary 4.2: e(C_i, C_j) >= 0.03 (times G_2!)
    - Theorem 3: e(S*) + e(V\\S*) >= 121/4050 (times G_2!)
    - Lower edge bound: e(G) >= 0.12 (times G_2!)
    - Also: (0.5 - |C_i|)*e(C_i, C_j) >= 0.02 * ... already in F1_avg.
    """
    nG = len(g4)
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    PERMS4 = list(itertools.permutations(range(4)))
    g2, s2 = enumerate_graphs(2, use_s3=True)
    g3, s3 = enumerate_graphs(3, use_s3=True)

    new_rows = []
    new_names = []

    # 1. |C_i| >= 0.20 times all G_3 (S3-orbit averaged over i_c and g3!)
    ci_map = {}; ci_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, a2, w) in PERMS4:
            sub_c = (cols[a0], cols[a1], cols[a2])
            sub_a = ((0, adj[a0][a1], adj[a0][a2]),
                     (adj[a1][a0], 0, adj[a1][a2]),
                     (adj[a2][a0], adj[a2][a1], 0))
            for i_c in range(3):
                val = (1.0 if cols[w]%3 == i_c else 0.0) - 0.20
                # canonicalize (i_c, sub_g3) under S3 and vertex perms of sub_g3
                best_k = None
                for cp in S3_PERMS:
                    icp = cp[i_c]
                    sc = tuple(cp[c%3] + 3*(c//3) for c in sub_c)
                    for vp in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)):
                        k = (icp, sc[vp[0]], sc[vp[1]], sc[vp[2]], sub_a[vp[0]][vp[1]], sub_a[vp[0]][vp[2]], sub_a[vp[1]][vp[2]])
                        if best_k is None or k < best_k: best_k = k
                if best_k not in ci_map:
                    ci_map[best_k] = len(ci_rows); ci_rows.append(np.zeros(nG))
                ci_rows[ci_map[best_k]][gi] += val / (24.0 * 6.0)
    for k_idx, row in enumerate(ci_rows):
        if np.linalg.norm(row) > 1e-12:
            new_rows.append(row); new_names.append(f"h1_Ci_ge020_{k_idx}")

    # 2. e(C_i, C_j) >= 0.03 times all G_2 (S3-orbit averaged over unordered {i,j} and g2)
    ec_map = {}; ec_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, x, y) in PERMS4:
            sub_c = (cols[a0], cols[a1]); e01 = adj[a0][a1]
            for i_c, j_c in ((0,1), (0,2), (1,2)):
                is_ij = 1.0 if (adj[x][y] and ((cols[x]%3==i_c and cols[y]%3==j_c) or (cols[x]%3==j_c and cols[y]%3==i_c))) else 0.0
                val = 0.5 * is_ij - 0.03
                best_k = None
                for cp in S3_PERMS:
                    p_ij = (min(cp[i_c], cp[j_c]), max(cp[i_c], cp[j_c]))
                    c0 = cp[sub_c[0]%3] + 3*(sub_c[0]//3)
                    c1 = cp[sub_c[1]%3] + 3*(sub_c[1]//3)
                    k = (p_ij, min(c0, c1), max(c0, c1), e01)
                    if best_k is None or k < best_k: best_k = k
                if best_k not in ec_map:
                    ec_map[best_k] = len(ec_rows); ec_rows.append(np.zeros(nG))
                ec_rows[ec_map[best_k]][gi] += val / (24.0 * 6.0)
    for k_idx, row in enumerate(ec_rows):
        if np.linalg.norm(row) > 1e-12:
            new_rows.append(row); new_names.append(f"h1_eij_ge003_{k_idx}")

    # 3. e(S*) + e(V\S*) >= 121/4050 times all G_2!
    # 4. e(G) >= 0.12 times all G_2!
    mat_d2 = np.zeros((len(g2), nG))
    mat_e12 = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, b0, b1) in PERMS4:
            fi = s2[canon_graph((cols[a0], cols[a1]), ((0, adj[a0][a1]), (adj[a1][a0], 0)), 2, use_s3=True)]
            same_side = 1.0 if (adj[b0][b1] and (cols[b0]//3 == cols[b1]//3)) else 0.0
            mat_d2[fi, gi] += (0.5 * same_side - 121.0/4050.0) / 24.0
            mat_e12[fi, gi] += (0.5 * adj[b0][b1] - 0.12) / 24.0
    for fi in range(len(g2)):
        if np.linalg.norm(mat_d2[fi]) > 1e-12:
            new_rows.append(mat_d2[fi]); new_names.append(f"h1_D2_G2_{fi}")
        if np.linalg.norm(mat_e12[fi]) > 1e-12:
            new_rows.append(mat_e12[fi]); new_names.append(f"h1_e12_G2_{fi}")

    return np.vstack([A_ineq, np.array(new_rows)]), list(ineq_names) + new_names

if __name__ == "__main__":
    g4, s4, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks = build_n4_problem()

    # Add FULL non-S3 root0_G2 PSD block (averaged over S3 -> strictly stronger than S3-invariant root0_G2!)
    g2_full, s2_full = enumerate_graphs(2, use_s3=False)
    dim_f = len(g2_full)
    M0_full = np.zeros((len(g4), dim_f, dim_f))
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]
    PERMS4 = list(itertools.permutations(range(4)))
    for gi in range(len(g4)):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, b0, b1) in PERMS4:
            for cp in S3_PERMS:
                ca0 = cp[cols[a0]%3]+3*(cols[a0]//3); ca1 = cp[cols[a1]%3]+3*(cols[a1]//3)
                cb0 = cp[cols[b0]%3]+3*(cols[b0]//3); cb1 = cp[cols[b1]%3]+3*(cols[b1]//3)
                f1 = s2_full[canon_graph((ca0, ca1), ((0, adj[a0][a1]), (adj[a1][a0], 0)), 2, use_s3=False)]
                f2 = s2_full[canon_graph((cb0, cb1), ((0, adj[b0][b1]), (adj[b1][b0], 0)), 2, use_s3=False)]
                M0_full[gi, f1, f2] += 1.0 / (24.0 * 6.0)
    M0_full = 0.5 * (M0_full + np.swapaxes(M0_full, 1, 2))
    psd_blocks[0] = ("root0_G2_full", dim_f, M0_full)
    print(f"Upgraded root0_G2 PSD block to full non-S3 size {dim_f}x{dim_f}")

    # Build C5 and Petersen density vectors for sanity check
    C5_A = np.zeros((6, 6), dtype=int)
    for i, j in [(0,1),(1,2),(2,3),(3,4),(3,5),(4,0),(5,0)]: C5_A[i,j]=C5_A[j,i]=1
    p_C5 = graph_density_vector(C5_A, np.array([0.2,0.2,0.2,0.2,0.1,0.1]), [0,4,0,4,2,5], 4, g4, s4, use_s3=True)
    verts = list(itertools.combinations(range(5), 2))
    P_A = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    P_part = [0]*10; rem_idx = [i for i in range(10) if 0 not in verts[i]]; used_r = set()
    for i in rem_idx:
        if i in used_r: continue
        for j in rem_idx:
            if P_A[i, j]: P_part[i] = 1; P_part[j] = 2; used_r.add(i); used_r.add(j); break
    first_b = [i for i in range(10) if P_part[i] == 1][0]
    P_col = [P_part[i] if (P_part[i] == 0 or i == first_b) else P_part[i] + 3 for i in range(10)]
    p_P = graph_density_vector(P_A, np.ones(10)/10.0, P_col, 4, g4, s4, use_s3=True)

    A_ineq2, ineq_names2 = add_strengthened_ineqs(g4, s4, A_ineq, ineq_names)
    print(f"=== RUN 1: General 3-col TF (alpha<=0.4 + macro-swaps + e<=0.20 + full G2 PSD) ineqs={len(A_ineq2)} ===")
    verify_on_graphs(g4, s4, obj, A_eq, eq_names, A_ineq2, ineq_names2, psd_blocks)
    p_sol, dual_ub, cert = solve_admm_full(obj, A_eq, A_ineq2, psd_blocks, max_iter=6000, rho=1.0)
    print(f"Sanity check: cert@C5={cert@p_C5:.6f}, cert@Pet={cert@p_P:.6f}, max(cert)={np.max(cert):.6f}")
    inspect_primal_and_dual(g4, obj, A_eq, A_ineq2, ineq_names2, psd_blocks, p_sol, 1.0, None, None, None, None, None, None, None, None, None, None)

    A_ineq3, ineq_names3 = add_h1_proven_ineqs(g4, s4, A_ineq2, ineq_names2)
    print(f"\n=== RUN 2: H1-proven constraints (+|Ci|>=0.20, e(Ci,Cj)>=0.03, D2>=121/4050, e>=0.12) ineqs={len(A_ineq3)} ===")
    verify_on_graphs(g4, s4, obj, A_eq, eq_names, A_ineq3, ineq_names3, psd_blocks)
    p_sol3, dual_ub3, cert3 = solve_admm_full(obj, A_eq, A_ineq3, psd_blocks, max_iter=6000, rho=1.0)
    print(f"Sanity check H1: cert3@C5={cert3@p_C5:.6f}, cert3@Pet={cert3@p_P:.6f}, max(cert3)={np.max(cert3):.6f}")
    inspect_primal_and_dual(g4, obj, A_eq, A_ineq3, ineq_names3, psd_blocks, p_sol3, 1.0, None, None, None, None, None, None, None, None, None, None)
