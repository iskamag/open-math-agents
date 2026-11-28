"""
Exact 6-colored (3-colorable TF + optimal sparse half S*) Flag Algebra SDP at N=4 (227 variables mod S3).
Builds:
  - All 227 6-colored TF graphs G_4 (mod S3)
  - Exact Cauchy-Schwarz PSD moment matrices M_sigma(p) for:
      * 0-vertex root (2-vertex flags, 2+2=4)
      * All 2-vertex roots sigma=(c1, c2, edge) (3-vertex flags, 3+3-2=4)
  - Exact linear constraints:
      1. sum p = 1, p >= 0
      2. |S*| = 1/2 (product with all 40 graphs in G_3 -> 40 equalities)
      3. KKT 1-swap: d_{S*}(v) - d_{S*}(u) >= 0 for u in S*, v not in S*,
         multiplied by every 3-vertex flag rooted at (u, v)
      4. Complement optimality: e(V \ S*) - e(S*) >= 0, multiplied by all 2-vertex graphs
      5. F1_avg optimality: (1/2 - |C_i|) e(C_i, C_j) - |C_j| e(S*) >= 0, multiplied by all 1-vertex colors
      6. Theorem 4 (Neighborhood-Complement): (1/2 - d(u)) e(C_j, C_k) - (1 - |C_i| - d(u)) e(S*) >= 0 for u in C_i+ and C_i-
      7. Independence bound: |C_i| <= 2/5 (times G_3) and d(u) <= 2/5 (times rooted 3-flags)
  - Verifies EVERY equality, inequality, and PSD block on C5 and Petersen FIRST!
  - Solves primal+dual SDP via ADMM and independently verifies the dual certificate!
"""
import itertools
import time
import numpy as np
from flag_sdp_6col import canon_graph, enumerate_graphs, decode_adj, graph_density_vector, S3_PERMS

def build_n4_problem():
    t0 = time.time()
    g3, s3 = enumerate_graphs(3, use_s3=True)
    g4, s4 = enumerate_graphs(4, use_s3=True)
    nG = len(g4)
    print(f"Enumerated |G3|={len(g3)}, |G4|={nG} in {time.time()-t0:.2f}s")

    # Precompute decoded adjacency matrices for g4
    g4_adj = [decode_adj(4, mask) for (_, mask, _) in g4]
    g4_cols = [cols for (cols, _, _) in g4]

    # Objective: e(S*) = 0.5 * E[1_{u,v in S*, uv in E}]
    obj = np.zeros(nG)
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        e_in = sum(adj[i][j] for i in range(4) for j in range(i+1, 4) if cols[i] < 3 and cols[j] < 3)
        obj[gi] = e_in / 12.0  # 4*3 = 12 ordered pairs; e_in counts unordered, so e_in / 6 * 0.5 = e_in / 12

    # Helper: for each G in G4, iterate over all 24 permutations of its 4 vertices (v0, v1, v2, v3)
    PERMS4 = list(itertools.permutations(range(4)))

    eq_rows = []
    eq_names = []
    ineq_rows = []   # constraint: row @ p >= 0
    ineq_names = []

    # 1. Exact |S*| = 1/2 times every F in G3 (40 equalities)
    # Wait: E[(1_{v3 in S*} - 0.5) * 1_{G[v0,v1,v2] ~ F}] = 0
    mat_sz = np.zeros((len(g3), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        # Only need to choose which 1 vertex is v3 (4 choices)!
        for v3 in range(4):
            rest = [i for i in range(4) if i != v3]
            sub_cols = tuple(cols[i] for i in rest)
            sub_adj = tuple(tuple(adj[i][j] for j in rest) for i in rest)
            fi = s3[canon_graph(sub_cols, sub_adj, 3, use_s3=True)]
            val = 0.5 if cols[v3] < 3 else -0.5
            mat_sz[fi, gi] += val / 4.0
    for fi in range(len(g3)):
        if np.linalg.norm(mat_sz[fi]) > 1e-12:
            eq_rows.append(mat_sz[fi]); eq_names.append(f"sz_G3_{fi}")

    # 2. KKT 1-swap: for u in S* (c<3), v not in S* (c>=3), and any 3rd vertex z,
    #    E[1_{rooted(u,v,z) ~ F} * 1_{w in S*} * (adj[v,w] - adj[u,w])] >= 0!
    # Enumerate canonical rooted 3-flags (u, v, z) mod S3 (keeping u as slot 0, v as slot 1, z as slot 2)
    kkt_map = {}
    kkt_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, v, z, w) in PERMS4:
            if cols[u] < 3 and cols[v] >= 3 and cols[w] < 3:
                diff = adj[v][w] - adj[u][w]
                if diff == 0:
                    continue
                # Canonicalize rooted (u, v, z) under S3 color perm ONLY (slots fixed!)
                key = min(
                    (cp[cols[u]%3], cp[cols[v]%3]+3, cp[cols[z]%3]+3*(cols[z]//3),
                     adj[u][v], adj[u][z], adj[v][z])
                    for cp in S3_PERMS
                )
                if key not in kkt_map:
                    kkt_map[key] = len(kkt_rows)
                    kkt_rows.append(np.zeros(nG))
                kkt_rows[kkt_map[key]][gi] += diff / 24.0
    for idx_k, row in enumerate(kkt_rows):
        if np.linalg.norm(row) > 1e-12:
            ineq_rows.append(row); ineq_names.append(f"kkt_{idx_k}")

    # 3. Complement optimality: e(V\S*) - e(S*) >= 0 multiplied by every 2-vertex graph F in G2
    g2, s2 = enumerate_graphs(2, use_s3=True)
    mat_comp = np.zeros((len(g2), nG))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, b0, b1) in PERMS4:
            if adj[b0][b1]:
                val = 0.0
                if cols[b0] >= 3 and cols[b1] >= 3: val = 1.0
                elif cols[b0] < 3 and cols[b1] < 3: val = -1.0
                if val != 0.0:
                    fi = s2[canon_graph((cols[a0], cols[a1]), ((0, adj[a0][a1]), (adj[a1][a0], 0)), 2, use_s3=True)]
                    mat_comp[fi, gi] += val / 24.0
    for fi in range(len(g2)):
        if np.linalg.norm(mat_comp[fi]) > 1e-12:
            ineq_rows.append(mat_comp[fi]); ineq_names.append(f"comp_G2_{fi}")

    # 4. F1_avg optimality: (0.5 - |C_i|) e(C_i, C_j) - |C_j| e(S*) >= 0
    #    Note: e(C_i, C_j) = E[1_{c(x)=i, c(y)=j, xy in E}] (ordered x in Ci, y in Cj -> counts each edge ONCE, just like e(S*) = 0.5*E[ordered in S*]!)
    #    WAIT: check scaling!!
    #    e(S*) = 0.5 * E[1_{x in S*, y in S*, xy in E}].
    #    e(C_i, C_j) = E[1_{x in Ci, y in Cj, xy in E}] (since Ci and Cj are disjoint, ordered (x in Ci, y in Cj) counts each edge ONCE!).
    #    Verify on C5: a=0.4, b=0.4, e(A, B) = 0.12 -> (0.5 - 0.4)*0.12 = 0.012; b*e(S*) = 0.4*0.02 = 0.008 -> 0.012 >= 0.008!
    #    On C5 (A, C): a=0.4, c=0.2, e(A, C) = 0.04 -> (0.5 - 0.4)*0.04 = 0.004; c*e(S*) = 0.2*0.02 = 0.004 -> EXACT EQUALITY!
    #    Multiplied by ANY 1-vertex color label z in 0..5 (mod S3 symmetry of (i, j, c_z)!)
    f1_map = {}
    f1_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        # Average over all ordered (x, y, z, w) and all ordered color pairs (i, j) with i != j
        # Actually group by S3-canonical (i, j, col_z)!
        for i_c in range(3):
            for j_c in range(3):
                if i_c == j_c: continue
                for cz in range(6):
                    # canonicalize (i_c, j_c, cz) under S3
                    key = min((cp[i_c], cp[j_c], cp[cz%3] + 3*(cz//3)) for cp in S3_PERMS)
                    if key not in f1_map:
                        f1_map[key] = len(f1_rows)
                        f1_rows.append(np.zeros(nG))
        for (x, y, z, w) in PERMS4:
            cz = cols[z]
            for i_c in range(3):
                for j_c in range(3):
                    if i_c == j_c: continue
                    # Term 1: (0.5 - 1[w in Ci]) * 1[x in Ci, y in Cj, xy in E]
                    t1 = ((0.5 - (1.0 if cols[w]%3 == i_c else 0.0))
                          if (cols[x]%3 == i_c and cols[y]%3 == j_c and adj[x][y]) else 0.0)
                    # Term 2: - 1[w in Cj] * 0.5 * 1[x, y in S*, xy in E]
                    t2 = (-0.5 if (cols[w]%3 == j_c and cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
                    val = t1 + t2
                    if val != 0.0:
                        key = min((cp[i_c], cp[j_c], cp[cz%3] + 3*(cz//3)) for cp in S3_PERMS)
                        f1_rows[f1_map[key]][gi] += val / (24.0 * 6.0)  # normalized
    for idx_f, row in enumerate(f1_rows):
        if np.linalg.norm(row) > 1e-12:
            ineq_rows.append(row); ineq_names.append(f"f1avg_{idx_f}")

    # 5. Theorem 4 (Neighborhood-Complement): for EVERY u in Ci (either Ci+ or Ci-):
    #    (0.5 - d(u)) e(Cj, Ck) - (1 - |Ci| - d(u)) e(S*) >= 0!
    #    Check scaling:
    #      (0.5 - 1[uw in E]) * 1[x in Cj, y in Ck, xy in E]   (ordered x in Cj, y in Ck counts each edge ONCE!)
    #      - 1[w not in Ci and uw not in E] * 0.5 * 1[x, y in S*, xy in E]
    #    WAIT: 1 - |Ci| - d(u) = P(w not in Ci AND uw not in E) because u in Ci => every neighbor of u is NOT in Ci!!
    #    CHECK THAT! Since Ci is independent, N(u) is disjoint from Ci, so V \ (Ci U N(u)) has EXACT size 1 - |Ci| - d(u)!
    thm4_rows = [np.zeros(nG), np.zeros(nG)]  # side=0 (u in S*), side=1 (u not in S*)
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, w, x, y) in PERMS4:
            ci = cols[u] % 3
            side = cols[u] // 3
            cj, ck = [c for c in range(3) if c != ci]
            # Term 1: (0.5 - adj[u][w]) * 1[x in Cj, y in Ck, xy in E]
            t1 = ((0.5 - adj[u][w]) if (cols[x]%3 == cj and cols[y]%3 == ck and adj[x][y]) else 0.0)
            # Term 2: -1[w not in Ci and not adj[u][w]] * 0.5 * 1[x, y in S*, xy in E]
            t2 = (-0.5 if (cols[w]%3 != ci and adj[u][w] == 0 and cols[x] < 3 and cols[y] < 3 and adj[x][y]) else 0.0)
            thm4_rows[side][gi] += (t1 + t2) / 24.0
    for side in range(2):
        ineq_rows.append(thm4_rows[side]); ineq_names.append(f"thm4_side{side}")

    # 6. Independence bounds: |C_i| <= 0.4 (times G_3) and d(u) <= 0.4 (times rooted 3-flags at u)!
    # 6a. (0.4 - 1[v3 in Ci]) * 1[G[v0,v1,v2] ~ F] >= 0 (average over i=0,1,2 -> wait: need EACH Ci separately?
    #     Under S3 symmetry, fixing color i=0 while canonicalizing F in G3 WITHOUT S3? Wait: if G4 is mod S3,
    #     then (0.4 - |C_i|) * 1_{F_fixed} averaged over S3 perm of (i, F_fixed) IS S3-invariant!)
    #     Let's do it cleanly: for each (i_c, F_fixed) mod S3!
    g3_nosym, s3_nosym = enumerate_graphs(3, use_s3=False)
    ind_c_map = {}
    ind_c_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for v3 in range(4):
            rest = [i for i in range(4) if i != v3]
            sub_cols = tuple(cols[i] for i in rest)
            sub_adj = tuple(tuple(adj[i][j] for j in rest) for i in rest)
            # canonicalize (i_c, sub_graph) under S3!
            for i_c in range(3):
                val = 0.4 - (1.0 if cols[v3]%3 == i_c else 0.0)
                # canonical key of (i_c, sub_cols, sub_adj) under S3
                key = min(
                    (cp[i_c], canon_graph(tuple(cp[c%3]+3*(c//3) for c in sub_cols), sub_adj, 3, use_s3=False))
                    for cp in S3_PERMS
                )
                if key not in ind_c_map:
                    ind_c_map[key] = len(ind_c_rows)
                    ind_c_rows.append(np.zeros(nG))
                ind_c_rows[ind_c_map[key]][gi] += val / 4.0
    for idx_i, row in enumerate(ind_c_rows):
        if np.linalg.norm(row) > 1e-12:
            ineq_rows.append(row); ineq_names.append(f"ci_le04_{idx_i}")

    # 6b. d(u) <= 0.4 multiplied by every 3-vertex flag rooted at u (u, z1, z2) mod S3!
    deg_map = {}
    deg_rows = []
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (u, z1, z2, w) in PERMS4:
            val = 0.4 - adj[u][w]
            # canonicalize rooted (u, {z1, z2}) under S3 and swap z1<->z2
            key = min(
                (cp[cols[u]%3]+3*(cols[u]//3),
                 min(
                     (cp[cols[z1]%3]+3*(cols[z1]//3), cp[cols[z2]%3]+3*(cols[z2]//3), adj[u][z1], adj[u][z2], adj[z1][z2]),
                     (cp[cols[z2]%3]+3*(cols[z2]//3), cp[cols[z1]%3]+3*(cols[z1]//3), adj[u][z2], adj[u][z1], adj[z1][z2])
                 ))
                for cp in S3_PERMS
            )
            if key not in deg_map:
                deg_map[key] = len(deg_rows)
                deg_rows.append(np.zeros(nG))
            deg_rows[deg_map[key]][gi] += val / 24.0
    for idx_d, row in enumerate(deg_rows):
        if np.linalg.norm(row) > 1e-12:
            ineq_rows.append(row); ineq_names.append(f"deg_le04_{idx_d}")

    # 7. Exact Cauchy-Schwarz PSD moment blocks at N=4!
    # 7a. 0-vertex root: 2-vertex flags (len(g2) = 12? Let's use g2_nosym mod S3? Wait: if we use g2 mod S3,
    #     remember sum_{F1, F2} Q_{F1, F2} * [F1 * F2] where F1, F2 are S3-invariant 2-vertex flags!
    #     Even better: use FULL non-S3 flags F1, F2, then average the product over S3 -> STILL PSD because average of PSD is PSD!)
    psd_blocks = []  # list of (name, dim, tensor of shape (nG, dim, dim))

    # Block 0: 0-vertex root with g2 (mod S3 -> S3-invariant flags, super clean & small!)
    dim0 = len(g2)
    M0 = np.zeros((nG, dim0, dim0))
    for gi in range(nG):
        cols = g4_cols[gi]; adj = g4_adj[gi]
        for (a0, a1, b0, b1) in PERMS4:
            f1 = s2[canon_graph((cols[a0], cols[a1]), ((0, adj[a0][a1]), (adj[a1][a0], 0)), 2, use_s3=True)]
            f2 = s2[canon_graph((cols[b0], cols[b1]), ((0, adj[b0][b1]), (adj[b1][b0], 0)), 2, use_s3=True)]
            M0[gi, f1, f2] += 1.0 / 24.0
    psd_blocks.append(("root0_G2", dim0, M0))

    # Blocks for 2-vertex roots sigma = (c0, c1, e01) mod S3 (fixed slots 0, 1; flags of size 3 -> 3+3-2=4)!
    # Enumerate S3-canonical 2-vertex labeled types sigma = (c0, c1, e01):
    # Note: we can fix c0 in {0, 3} (by S3, map c0%3 -> 0!), and c1%3 in {0, 1} (if c1%3 != 0, map to 1!)!
    # Let's enumerate all canonical ordered pairs (c0, c1, e01) under S3!
    sigma_list = []
    sigma_seen = set()
    for c0 in range(6):
        for c1 in range(6):
            for e01 in (0, 1):
                if e01 == 1 and (c0 % 3) == (c1 % 3):
                    continue
                key = min((cp[c0%3]+3*(c0//3), cp[c1%3]+3*(c1//3), e01) for cp in S3_PERMS)
                if key not in sigma_seen:
                    sigma_seen.add(key)
                    sigma_list.append(key)

    for sig in sigma_list:
        c0, c1, e01 = sig
        # List all valid 3rd-vertex flag extensions (c2, e02, e12) compatible with TF + 3-colorable
        exts = []
        for c2 in range(6):
            for e02 in (0, 1):
                if e02 == 1 and (c0 % 3) == (c2 % 3): continue
                for e12 in (0, 1):
                    if e12 == 1 and (c1 % 3) == (c2 % 3): continue
                    if e01 == 1 and e02 == 1 and e12 == 1: continue
                    exts.append((c2, e02, e12))
        ext_map = {e: idx for idx, e in enumerate(exts)}
        dim = len(exts)
        Ms = np.zeros((nG, dim, dim))
        for gi in range(nG):
            cols = g4_cols[gi]; adj = g4_adj[gi]
            for (v0, v1, v2, v3) in PERMS4:
                if adj[v0][v1] != e01:
                    continue
                # Find all S3 perms cp mapping (cols[v0], cols[v1]) to (c0, c1)
                for cp in S3_PERMS:
                    if cp[cols[v0]%3]+3*(cols[v0]//3) == c0 and cp[cols[v1]%3]+3*(cols[v1]//3) == c1:
                        f1 = ext_map[(cp[cols[v2]%3]+3*(cols[v2]//3), adj[v0][v2], adj[v1][v2])]
                        f2 = ext_map[(cp[cols[v3]%3]+3*(cols[v3]//3), adj[v0][v3], adj[v1][v3])]
                        Ms[gi, f1, f2] += 1.0 / (24.0 * 6.0)
        # Symmetrize & skip zero blocks
        Ms = 0.5 * (Ms + np.swapaxes(Ms, 1, 2))
        if np.linalg.norm(Ms) > 1e-12:
            psd_blocks.append((f"sig_{c0}_{c1}_e{e01}", dim, Ms))

    A_eq = np.array(eq_rows)
    A_ineq = np.array(ineq_rows)
    print(f"Built SDP: nG={nG}, eqs={len(eq_rows)}, ineqs={len(ineq_rows)}, psd_blocks={len(psd_blocks)} (dims={[b[1] for b in psd_blocks[:6]]}...)")
    return g4, s4, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks

def verify_on_graphs(g4, s4, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks):
    # C5
    C5_A = np.zeros((6, 6), dtype=int)
    for i, j in [(0,1),(1,2),(2,3),(3,4),(3,5),(4,0),(5,0)]:
        C5_A[i,j] = C5_A[j,i] = 1
    C5_w = np.array([0.2, 0.2, 0.2, 0.2, 0.1, 0.1])
    C5_col = [0, 4, 0, 4, 2, 5]
    # Petersen
    verts = list(itertools.combinations(range(5), 2))
    P_A = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    P_part = [0]*10
    rem_idx = [i for i in range(10) if 0 not in verts[i]]
    used_r = set()
    for i in rem_idx:
        if i in used_r: continue
        for j in rem_idx:
            if P_A[i, j]:
                P_part[i] = 1; P_part[j] = 2; used_r.add(i); used_r.add(j); break
    first_b = [i for i in range(10) if P_part[i] == 1][0]
    P_col = [P_part[i] if (P_part[i] == 0 or i == first_b) else P_part[i] + 3 for i in range(10)]
    P_w = np.ones(10) / 10.0

    for name, A_m, w, col in [("C5", C5_A, C5_w, C5_col), ("Petersen", P_A, P_w, P_col)]:
        p = graph_density_vector(A_m, w, col, 4, g4, s4, use_s3=True)
        eq_err = float(np.max(np.abs(A_eq @ p)))
        ineq_vals = A_ineq @ p
        min_ineq = float(np.min(ineq_vals))
        worst_ineq = ineq_names[int(np.argmin(ineq_vals))]
        min_eig = 1e9
        for bname, dim, Ms in psd_blocks:
            M = np.tensordot(p, Ms, axes=(0, 0))
            ev = float(np.min(np.linalg.eigvalsh(M)))
            if ev < min_eig: min_eig = ev
        print(f"Verify {name:8s}: sum_p={p.sum():.8f}, obj={obj@p:.8f}, max|eq|={eq_err:.2e}, min_ineq={min_ineq:+.2e} ({worst_ineq}), min_eig={min_eig:+.2e}")
        assert abs(p.sum() - 1.0) < 1e-10
        assert eq_err < 1e-10, f"EQ fail on {name}"
        assert min_ineq > -1e-10, f"INEQ fail on {name}: {worst_ineq} = {min_ineq}"
        assert min_eig > -1e-10, f"PSD fail on {name}"

def solve_dual_sdp_admm(obj, A_eq, A_ineq, psd_blocks, max_iter=3500, rho=5.0):
    """Solve the SDP via ADMM on the PRIMAL conic program (simultaneously yielding primal p and dual certificate!):
       max  obj^T p
       s.t. sum(p) = 1, A_eq p = 0, p >= 0,
            s_ineq = A_ineq p >= 0,
            S_k = sum_g p_g M_k[g] >= 0 (PSD).
    Rewrite as:
       min  -obj^T p + I_{sum p=1, A_eq p = 0}(p) + I_{p >= 0}(z_p) + I_{s >= 0}(z_s) + sum_k I_{PSD}(Z_k)
       s.t. p = z_p,  A_ineq p = z_s,  M_k(p) = Z_k.
    Notice the p-update is a SINGLE fixed nG x nG linear system (Cholesky factored ONCE!)!
    And the dual variables y_s <= 0 (-y_s >= 0!), Y_k <= 0 (-Y_k >= 0 PSD!) give a DIRECT EXACT DUAL CERTIFICATE!!
    """
    nG = len(obj)
    # Remove linearly dependent rows of [1^T; A_eq] via SVD
    E_full = np.vstack([np.ones((1, nG)), A_eq])
    b_full = np.zeros(len(E_full)); b_full[0] = 1.0
    U, sv, Vt = np.linalg.svd(E_full, full_matrices=False)
    rank = int(np.sum(sv > 1e-10))
    # Project equality system onto independent rows: Vt[:rank] @ p = (U[:, :rank].T @ b_full) / sv[:rank]
    E_red = Vt[:rank]
    b_red = (U[:, :rank].T @ b_full) / sv[:rank]

    # Flatten PSD blocks into symmetric vector representation (sqrt(2) on off-diagonals so inner prod = Frobenius!)
    M_mats = []
    block_info = []
    for bname, dim, Ms in psd_blocks:
        # Build (dim*(dim+1)//2, nG) matrix
        rows = []
        tri_i, tri_j = np.triu_indices(dim)
        scale = np.where(tri_i == tri_j, 1.0, np.sqrt(2.0))
        B = Ms[:, tri_i, tri_j].T * scale[:, None]  # (svec_dim, nG)
        M_mats.append(B)
        block_info.append((bname, dim, tri_i, tri_j, scale))

    # Build Gram matrix H = I + A_ineq^T A_ineq + sum_k B_k^T B_k
    H = np.eye(nG) + A_ineq.T @ A_ineq
    for B in M_mats:
        H += B.T @ B
    # KKT system for p-update:
    #   min 0.5 * rho * (||p - r_p||^2 + ||A_ineq p - r_s||^2 + sum ||B_k p - r_k||^2) - obj^T p
    #   s.t. E_red p = b_red
    #   => [rho*H, E_red^T; E_red, 0] [p; nu] = [obj + rho*rhs; b_red]
    # Pre-invert using Schur complement (since H is SPD!)
    H_inv = np.linalg.inv(H)
    S_schur = E_red @ H_inv @ E_red.T
    S_inv = np.linalg.inv(S_schur)

    def solve_p(rhs_vec):
        # Solve rho * H p + E_red^T nu = obj + rho * rhs_vec, E_red p = b_red
        g = (obj / rho) + rhs_vec
        p0 = H_inv @ g
        lam = S_inv @ (E_red @ p0 - b_red)
        return p0 - H_inv @ (E_red.T @ lam)

    # Initialize ADMM variables
    p = np.ones(nG) / nG
    z_p = p.copy(); u_p = np.zeros(nG)
    z_s = np.maximum(0.0, A_ineq @ p); u_s = np.zeros(len(A_ineq))
    Z_k = [B @ p for B in M_mats]
    U_k = [np.zeros_like(z) for z in Z_k]

    def proj_psd_svec(v, dim, tri_i, tri_j, scale):
        M = np.zeros((dim, dim))
        vals = v / scale
        M[tri_i, tri_j] = vals
        M[tri_j, tri_i] = vals
        evals, evecs = np.linalg.eigh(M)
        evals_pos = np.maximum(evals, 0.0)
        Mp = (evecs * evals_pos) @ evecs.T
        return Mp[tri_i, tri_j] * scale

    t_start = time.time()
    best_dual_ub = 1e9
    for it in range(1, max_iter + 1):
        # 1. p-update
        rhs = (z_p - u_p) + A_ineq.T @ (z_s - u_s)
        for B, z, u in zip(M_mats, Z_k, U_k):
            rhs += B.T @ (z - u)
        p = solve_p(rhs)

        # 2. z-updates (with over-relaxation alpha=1.6)
        alpha = 1.6
        p_hat = alpha * p + (1.0 - alpha) * z_p
        z_p_new = np.maximum(0.0, p_hat + u_p)
        u_p += p_hat - z_p_new
        z_p = z_p_new

        Ap = A_ineq @ p
        Ap_hat = alpha * Ap + (1.0 - alpha) * z_s
        z_s_new = np.maximum(0.0, Ap_hat + u_s)
        u_s += Ap_hat - z_s_new
        z_s = z_s_new

        for idx_b, (B, (bname, dim, tri_i, tri_j, scale)) in enumerate(zip(M_mats, block_info)):
            Bp = B @ p
            Bp_hat = alpha * Bp + (1.0 - alpha) * Z_k[idx_b]
            Z_new = proj_psd_svec(Bp_hat + U_k[idx_b], dim, tri_i, tri_j, scale)
            U_k[idx_b] += Bp_hat - Z_new
            Z_k[idx_b] = Z_new

        if it % 500 == 0 or it == max_iter:
            # Extract EXACT VALID DUAL CERTIFICATE!
            # Dual multipliers:
            #   y_s = max(0, -rho * u_s)  (nonnegative multiplier on A_ineq p >= 0)
            #   Q_k = proj_psd(-rho * U_k) (PSD matrix on M_k(p) >= 0)
            #   mu_eq = free multiplier on A_eq p = 0!
            # Wait: compute optimal mu_eq and c given y_s, Q_k? Actually ADMM's exact dual for E_red p = b_red is lam!
            # Even better: evaluate exact dual vector d = obj + A_ineq^T y_s + sum B_k^T q_k,
            # and subtract optimal linear combo of A_eq (note A_eq p = 0, so subtracting A_eq^T mu leaves value on feasible p unchanged!),
            # then MAX entry over all G in G4 IS A 100% RIGOROUS UPPER BOUND ON obj^T p!!
            y_s = np.maximum(0.0, -rho * u_s)
            d_vec = obj + A_ineq.T @ y_s
            for idx_b, (B, (bname, dim, tri_i, tri_j, scale)) in enumerate(zip(M_mats, block_info)):
                q_k = proj_psd_svec(-rho * U_k[idx_b], dim, tri_i, tri_j, scale)
                d_vec += B.T @ q_k
            # Fit mu_eq via least squares to make d_vec + A_eq^T mu_eq as flat (constant) as possible!
            # Minimize ||(d_vec - mean) + A_eq^T mu||_2^2!
            # Better: solve for (c, mu) minimizing ||A_eq^T mu + c*1 - d_vec||_2?
            # Actually we want min_mu max_i (d_vec + A_eq^T mu)_i; ADMM's own Lagrange multiplier on E_red gives a near-optimal mu!
            # Extract ADMM's exact equality multiplier nu from the last p-update:
            # rho * H p + E_red^T nu = obj + rho * rhs  =>  nu = S_inv @ (E_red @ (H_inv @ (obj + rho*rhs)) - rho * b_red)
            # Notice E_red spans [1^T; A_eq], so E_red^T nu = c_0 * 1 + A_eq^T mu!
            #Wait: project d_vec onto A_eq^T to flatten it, OR use ADMM's exact mu!
            # Compute least-squares projection onto span(A_eq^T) of (d_vec - mean(d_vec))?
            # Even better: use exact ADMM equality dual from KKT:
            g_last = obj + rho * rhs
            nu_admm = S_inv @ (E_red @ (H_inv @ g_last) - rho * b_red)
            # Split E_red^T nu_admm into constant * 1 + A_eq^T mu!
            # Wait: E_red^T nu_admm = (E_full^T w) = w_0 * 1 + A_eq^T w_{1:}!
            # Since E_red = Vt[:rank] = diag(1/sv) U[:,:rank]^T E_full,
            # E_red^T nu = E_full^T (U[:,:rank] (nu / sv[:rank]))!
            w_full = U[:, :rank] @ (nu_admm / sv[:rank])
            mu_admm = w_full[1:]  # exact multiplier on A_eq!
            cert_vec = d_vec - A_eq.T @ mu_admm
            dual_ub = float(np.max(cert_vec))
            if dual_ub < best_dual_ub:
                best_dual_ub = dual_ub
            p_feas = float(np.max(np.maximum(0.0, -p)))
            s_feas = float(np.max(np.maximum(0.0, -(A_ineq @ p))))
            print(f"  it={it:4d} ({time.time()-t_start:.1f}s): primal={obj@p:.6f} | EXACT_DUAL_UB={dual_ub:.6f} (best={best_dual_ub:.6f}) | p_neg={p_feas:.2e}, s_neg={s_feas:.2e}")
    return p, best_dual_ub

if __name__ == "__main__":
    g4, s4, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks = build_n4_problem()
    verify_on_graphs(g4, s4, obj, A_eq, eq_names, A_ineq, ineq_names, psd_blocks)
    print("\n=== Solving 6-colored N=4 Flag-Algebra SDP ===")
    p_sol, dual_ub = solve_dual_sdp_admm(obj, A_eq, A_ineq, psd_blocks, max_iter=3000, rho=3.0)
    print(f"\nFINAL 6-colored N=4 SDP RESULT: primal={obj@p_sol:.6f}, VERIFIED DUAL UPPER BOUND = {dual_ub:.6f} (target <= 0.020000)")
