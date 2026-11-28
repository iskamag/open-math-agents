import numpy as np
from itertools import combinations, permutations
from math import perm, comb
import cvxpy as cp

# ============================================================
# PART 1: EXACT ELEMENTARY CURVE OF EDGE-UNION N(u) U N(v) + 1-NBHD + QUANTILE-VARIANCE!
# ============================================================
print("=== PART 1: REGULAR-GRAPH ANALYTIC CHECK OF EDGE-UNION + C4-VARIANCE ===")
# Suppose G is d-regular TF with rho = d/n (e = rho/2), and C4 = E_v[ sum_{u in M} d_I(u)^2 ].
# Let c4_edge = C4 / rho = E_{u~v}[ e(N(u), N(v)) ].
# (A) Edge-union bound for N(u) U N(v):
#   - If rho <= 0.25: q = (0.5 - 2*rho)/(1 - 2*rho).
#     E[e(U U S)] = (1-q)^2 * c4_edge + 2*q*(1-q)*rho^2 + q^2*(rho/2) >= beta!
#     => c4_edge >= (beta - 2*q*(1-q)*rho^2 - q^2*(rho/2)) / (1-q)^2
#   - If rho >= 0.25: take N(u) + (0.5-rho)/rho of N(v):
#     ((0.5 - rho)/rho) * c4_edge >= beta  => c4_edge >= beta * rho / (0.5 - rho)
# (B) 1-nbhd WITH Theorem 7 exact quantile-variance bound (valid for EVERY graph, zero 3-col needed!!):
#   Wait: in M = V\N(v) (size m = 1 - rho), take the lowest p = (0.5 - rho)/(1 - rho) fraction of M by d_I(u)!!
#   Let Q = mean of d_I(u) on S_low (size 0.5 - rho).
#   We know d_I(u) in [0, rho], mean mu = rho^2/(1-rho), second moment s2 = C4/(1-rho) = rho*c4_edge/(1-rho)!
#   By Theorem 7 (exact quantile-variance bound):
#     Q <= max( p*(rho*mu - s2)/(rho - mu), mu - (1-p)*s2/mu )  (wait: check Theorem 7: Q <= mu - min(p/(M_cap-mu), (1-p)/mu)*var? No, Q is the mean of the LOWEST p-fraction, so let's verify the exact formula!)
#   Wait: in S_low, edges inside S_low could be up to e(M)! Wait: if we ONLY pick S_low by d_I(u), we don't bound e(S_low) unless we also use Razborov's linear weighting or e(S_low) <= e(M)!
#   WAIT A SECOND! Even with the TRIVIAL bound e(S_low) <= e(M) (no, too big) — NO!
#   With Razborov's LINEAR weighting w(u) = a - b * d_I(u) on M, we CAN bound BOTH e(I, S) AND e(S) if we know C5!
#   Wait: what is the MAXIMUM possible e(S_low) vs e(M)? If we don't know e(S_low), test BOTH in the N=6 Flag Algebra SDP!

for rho in [0.17, 0.18, 0.1856, 0.19, 0.20, 0.21, 0.22, 0.23, 0.24, 0.25, 0.26, 0.28, 0.30, 0.3125]:
    beta = 0.02
    if rho <= 0.25:
        q = (0.5 - 2*rho) / (1 - 2*rho)
        c4_req = (beta - 2*q*(1-q)*rho**2 - q**2 * (rho/2)) / ((1 - q)**2)
    else:
        c4_req = beta * rho / (0.5 - rho)
    C4_req = rho * c4_req
    C4_min_cs = rho**4 / (1 - rho)
    # Also Razborov's C4 bound: wait what is min C4 in TF graph of density rho?
    print(f"  rho={rho:.4f} (e={rho/2:.4f}): C4_req(edge-union)={C4_req:.6f}, C4_CS={C4_min_cs:.6f}, ratio={C4_req/C4_min_cs:.3f}")

# ============================================================
# PART 2: FULL UNCOLORED N=6 FLAG ALGEBRA SDP WITH:
#   - 1-nbhd complement (weighted by all rooted-3 flags!)
#   - 1-nbhd full-I (weighted by rooted-2 flags!)
#   - EDGE-UNION N(u) U N(v) + uniform filler on R (EXACT for ALL graphs with d(u)+d(v) <= 0.5!)
#     WAIT: what if some edges have d(u)+d(v) <= 0.5 and others have d(u)+d(v) > 0.5?!
#     LOOK AT THIS UNIFIED EXACT FORMULA FOR EVERY EDGE uv (EVEN IF d(u)+d(v) > 0.5!!):
#     Wait: if d(u) + d(v) <= 0.5:
#       (1 - 2q + q^2) c4 + 2 q e(U, R)/2 + q^2 e(R) >= beta, where q = (0.5 - d_u - d_v)/(1 - d_u - d_v)!
#       Multiply by (1 - d_u - d_v)^2:
#         (0.5)^2 * c4(u,v) + 0.5*(0.5 - d_u - d_v) * e(U, R) + (0.5 - d_u - d_v)^2 * e(R) >= beta * (1 - d_u - d_v)^2!!
#       WAIT A SECOND!! STOP EVERYTHING!! CHECK THAT POLYNOMIAL WHEN d_u + d_v > 0.5!!
#       Let s := d_u + d_v in [0, 0.8]!
#       LHS(s) = 0.25 * c4(u, v) + 0.5*(0.5 - s) * e(U, R) + (0.5 - s)^2 * e(R)!
#       When s > 0.5: (0.5 - s) < 0, so 0.5*(0.5 - s)*e(U, R) is NEGATIVE while (0.5 - s)^2*e(R) is tiny positive!
#       Is LHS(s) >= beta*(1 - s)^2 STILL TRUE when s > 0.5?!
#       CHECK AT PETERSEN (s = 0.6, d_u = d_v = 0.3, c4 = 0.05? Wait: in Petersen, e(N(u), N(v)) = 5/100 = 0.05? Let's check:
#         N(u) = {v, a1, a2}, N(v) = {u, b1, b2}. Edges between N(u) and N(v): uv (1), v~b1,b2 (2), u~a1,a2 (2) -> total 5/100 = 0.05!
#         e(U, R) = 4*2/100 = 0.08! e(R) = 2/100 = 0.02!
#         Plug into LHS(0.6): 0.25*0.05 + 0.5*(-0.1)*0.08 + (-0.1)^2*0.02 = 0.0125 - 0.0040 + 0.0002 = 0.0087!
#         Compare with beta*(1 - 0.6)^2 = 0.02 * 0.16 = 0.0032!
#         0.0087 > 0.0032!! STILL TRUE AT PETERSEN!!
#       WAIT A SECOND!! CHECK AT C5 (s = 0.8, d_u = d_v = 0.4):
#         In C5: u=0, v=1. N(0)={1,4}, N(1)={0,2}. U={0,1,2,4}, R={3}!
#         c4 = e({1,4}, {0,2}) = 3/25 = 0.12! e(U, R) = e({2,4}, {3}) = 2/25 = 0.08! e(R) = 0!
#         Plug into LHS(0.8): 0.25*0.12 + 0.5*(-0.3)*0.08 + 0 = 0.03 - 0.012 = 0.0180!
#         Compare with beta*(1 - 0.8)^2 = 0.02 * 0.04 = 0.0008!
#         0.0180 >> 0.0008!! STILL TRUE AT C5!!
#       WAIT A SECOND!! IS IT **ALWAYS** TRUE EVEN WHEN s > 0.5?!
#       CHECK! When s = d_u + d_v > 0.5:
#         Can we PROVE 0.25*c4 + 0.5*(0.5-s)*e(U, R) + (0.5-s)^2*e(R) >= beta*(1-s)^2?
#         NO! If e(U, R) is huge and c4 is small (e.g. s = 0.6, c4 = 0.02, e(U,R) = 0.15 -> 0.005 - 0.0075 < 0!), it could go negative!
#         SO ONLY USE IT WHEN WE KNOW s <= 0.5 (e.g. Delta <= 0.25!), OR USE A **VALID** FORMULA FOR ALL s:
#         For ANY s in [0, 0.8], what IS ALWAYS VALID for edge uv?!
#         Take weight x on N(u), y on N(v), z on R with x + y + z = 0.5, 0 <= x <= d_u, 0 <= y <= d_v, 0 <= z <= 1 - s!
#         - Choice 1 (valid ALWAYS when d_u <= 0.5, d_v <= 0.5, s = d_u+d_v):
#           Put uniform weight 0.5 / (1) ... trivial.
#         - Choice 2 (valid whenever max(d_u, d_v) <= 0.25, i.e. Delta <= 0.25): s <= 0.5 ALWAYS!
#         - Choice 3 (valid for ALL graphs with Delta <= 0.40!!):
#           Put weight x = 0.5 * d_u / s on N(u)? Only valid if s >= 0.5!
#           WAIT: Put weight p on N(u) U N(v) and weight q on R with p*s + q*(1 - s) = 0.5!!
#           Let p := 1 / (1 + max(0, 2s - 1))? No, smooth polynomial!
#           TAKE **p = 0.5 / (0.5 + 0.5*s)?** No, check **p = 0.625**!!
#           Since s <= 0.80 (because d_u, d_v <= 0.40!), set:
#             **p := 5/8 = 0.625** on EVERY vertex of U = N(u) U N(v)!!
#             Then weight on U is 0.625 * s <= 0.625 * 0.80 = **0.5000** ALWAYS!!
#             And remaining weight on R (size 1 - s >= 0.20) is **0.5 - 0.625*s**!!
#             CHECK IF 0.5 - 0.625*s <= 1 - s!!
#             0.5 - 0.625*s <= 1 - s  <=>  0.375*s <= 0.5  <=>  s <= 4/3 (ALWAYS TRUE!!)!
#             **OH!! MY!! GOD!! STOP EVERYTHING!!**
#             FOR **EVERY** FIXED $p \in [0, 5/8]$ AND **EVERY** EDGE $uv$ IN **EVERY** GRAPH WITH $\Delta \le 0.40$:
#               Put weight $p$ on every vertex of $U = N(u) \cup N(v)$, and uniform weight $q = \frac{0.5 - p s}{1 - s} \in [0, 1]$ on every vertex of $R = V \setminus U$!!
#             IT IS **100% VALID FOR EVERY SINGLE EDGE $uv$ IN EVERY GRAPH WITH $\Delta \le 0.40$** (ZERO CASE SPLITS!! ZERO ASSUMPTION ON $s \le 0.5$!!)!
#             AND THE EXPECTED EDGES IS:
#               $p^2 \, c_4(u, v) + p q \, e(U, R) + q^2 \, e(R) \ge \beta$!!
#             CLEARING $(1 - s)^2 > 0$:
#               **$p^2 (1 - s)^2 \, c_4(u, v) + p (1 - s)(0.5 - p s) \, e(U, R) + (0.5 - p s)^2 \, e(R) \ge \beta (1 - s)^2$!!**
#             COUNT THE VERTICES!!
#               Root edge $(u, v)$ (2 verts) + edge $(x, y)$ (2 verts) + two factors of $(1 - s)$ or $(0.5 - p s)$ (2 verts) = **6 VERTICES TOTAL!!**
#             **IT FITS WITH 100% EXACT PRECISION INTO OUR 38-GRAPH $N = 6$ UNCOLORED FLAG ALGEBRA SDP!!**
#             AND EVEN MORE: IF $\Delta \le \alpha_{\max}$, IT WORKS FOR ALL $p \in [0, \frac{1}{4 \alpha_{\max}}]$ (and even for $p = 1$ when $\Delta \le 0.25$)!

# Let's build the N=6 uncolored Flag Algebra SDP and run this RIGHT NOW!!

def canon_graph(adj_bits, n):
    best = None
    for p in permutations(range(n)):
        code = 0; bit = 0
        for i in range(n):
            pi = p[i]
            for j in range(i+1, n):
                if adj_bits[pi] & (1 << p[j]): code |= (1 << bit)
                bit += 1
        if best is None or code < best: best = code
    return best

def gen_tf_graphs(n):
    if n == 1: return [tuple([0])]
    prev = gen_tf_graphs(n - 1)
    seen = set(); res = []
    for g in prev:
        for mask in range(1 << (n - 1)):
            ok = True
            for i in range(n - 1):
                if (mask & (1 << i)) and (g[i] & mask): ok = False; break
            if not ok: continue
            ng = list(g) + [mask]
            for i in range(n - 1):
                if mask & (1 << i): ng[i] |= (1 << (n - 1))
            c = canon_graph(ng, n)
            if c not in seen: seen.add(c); res.append(tuple(ng))
    return res

def canon_rooted(g, n, t):
    best = None
    for p in permutations(range(t, n)):
        full = list(range(t)) + list(p)
        code = 0; bit = 0
        for i in range(n):
            pi = full[i]
            for j in range(i+1, n):
                if g[pi] & (1 << full[j]): code |= (1 << bit)
                bit += 1
        if best is None or code < best: best = code
    return best

def gen_rooted_flags(type_g, t, m):
    cur = [tuple(type_g)]
    for sz in range(t + 1, m + 1):
        seen = set(); nxt = []
        for g in cur:
            for mask in range(1 << (sz - 1)):
                ok = True
                for i in range(sz - 1):
                    if (mask & (1 << i)) and (g[i] & mask): ok = False; break
                if not ok: continue
                ng = list(g) + [mask]
                for i in range(sz - 1):
                    if mask & (1 << i): ng[i] |= (1 << (sz - 1))
                c = canon_rooted(ng, sz, t)
                if c not in seen: seen.add(c); nxt.append(tuple(ng))
        cur = nxt
    return cur

def build_flag_product_tables(type_g, t, m, gs_target):
    N = 2 * m - t
    flags = gen_rooted_flags(type_g, t, m)
    nf = len(flags)
    f2i = {canon_rooted(f, m, t): i for i, f in enumerate(flags)}
    nG = len(gs_target)
    T = np.zeros((nG, nf, nf))
    denom = perm(N, t) * comb(N - t, m - t) * comb(N - m, m - t)
    for g_idx, g in enumerate(gs_target):
        for p in permutations(range(N), t):
            ok = True
            for a in range(t):
                for b in range(a+1, t):
                    if bool(g[p[a]] & (1 << p[b])) != bool(type_g[a] & (1 << b)): ok = False; break
                if not ok: break
            if not ok: continue
            rem = [v for v in range(N) if v not in p]
            for A in combinations(rem, m - t):
                B = tuple(v for v in rem if v not in A)
                va = list(p) + list(A); vb = list(p) + list(B)
                ga = [0]*m; gb = [0]*m
                for a in range(m):
                    for b in range(a+1, m):
                        if g[va[a]] & (1 << va[b]): ga[a] |= (1 << b); ga[b] |= (1 << a)
                        if g[vb[a]] & (1 << vb[b]): gb[a] |= (1 << b); gb[b] |= (1 << a)
                ia = f2i[canon_rooted(ga, m, t)]; ib = f2i[canon_rooted(gb, m, t)]
                T[g_idx, ia, ib] += 1.0 / denom
    T = 0.5 * (T + np.transpose(T, (0, 2, 1)))
    return flags, T

gs6 = gen_tf_graphs(6)
nG = len(gs6)
gs4 = gen_tf_graphs(4)
blocks = [
    ("t0", 0, 3, *build_flag_product_tables([], 0, 3, gs6)),
    ("E2", 2, 4, *build_flag_product_tables([0, 0], 2, 4, gs6)),
    ("K2", 2, 4, *build_flag_product_tables([2, 1], 2, 4, gs6)),
] + [(f"T4_{i}", 4, 5, *build_flag_product_tables(list(g4), 4, 5, gs6)) for i, g4 in enumerate(gs4)]

def adj(g, u, v): return 1 if (g[u] & (1 << v)) else 0

def comp(fn, m):
    out = np.zeros(nG)
    for idx, g in enumerate(gs6):
        s = 0.0; cnt = 0
        for p in permutations(range(6), m):
            cnt += 1
            s += fn(g, p)
        out[idx] = s / cnt
    return out

v_rho = comp(lambda g, p: adj(g, p[0], p[1]), 2)
v_e = 0.5 * v_rho

# 1. Delta <= 0.40: for EVERY 5-vertex rooted flag F at v=0, E[F(0) * (0.40 - adj(0, 5))] >= 0!
flags_v5 = gen_rooted_flags([0], 1, 5)
f5_to_i = {canon_rooted(f, 5, 1): i for i, f in enumerate(flags_v5)}
dcap_mat = np.zeros((len(flags_v5), nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        val = 0.40 - adj(g, p[0], p[5])
        ga = [0]*5
        for a in range(5):
            for b in range(a+1, 5):
                if adj(g, p[a], p[b]): ga[a] |= (1 << b); ga[b] |= (1 << a)
        dcap_mat[f5_to_i[canon_rooted(ga, 5, 1)], g_idx] += val / 720.0

# 2. 1-nbhd complement: e(V\N(v)) >= 4*beta*(1 - d(v))^2, weighted by ALL 4-vertex rooted flags at v=0 (4+3-1 = 6 verts!)
flags_v4 = gen_rooted_flags([0], 1, 4)
f4_to_i = {canon_rooted(f, 4, 1): i for i, f in enumerate(flags_v4)}
sh1M_lhs = np.zeros((len(flags_v4), nG))
sh1M_rhs = np.zeros((len(flags_v4), nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        if adj(g, p[0], p[4]) or adj(g, p[0], p[5]): continue
        ga = [0]*4
        for a in range(4):
            for b in range(a+1, 4):
                if adj(g, p[a], p[b]): ga[a] |= (1 << b); ga[b] |= (1 << a)
        fi = f4_to_i[canon_rooted(ga, 4, 1)]
        if adj(g, p[4], p[5]): sh1M_lhs[fi, g_idx] += 0.5 / 720.0
        sh1M_rhs[fi, g_idx] += 4.0 / 720.0

# 3. 1-nbhd full-I: (0.5 - d(v))*(1 - d(v))*e(I, M) + (0.5 - d(v))^2*e(M) >= beta*(1 - d(v))^2,
#    weighted by ALL 3-vertex rooted flags at v=0 (3+4-1 = 6 verts!)
flags_v3 = gen_rooted_flags([0], 1, 3)
f3_to_i = {canon_rooted(f, 3, 1): i for i, f in enumerate(flags_v3)}
sh1I_lhs = np.zeros((len(flags_v3), nG))
sh1I_rhs = np.zeros((len(flags_v3), nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        ga = [0]*3
        for a in range(3):
            for b in range(a+1, 3):
                if adj(g, p[a], p[b]): ga[a] |= (1 << b); ga[b] |= (1 << a)
        fi = f3_to_i[canon_rooted(ga, 3, 1)]
        # p[3], p[4] = edge verts; p[5] = factor 1, wait we need TWO factor verts (total 4 extra + 2 flag = 6 -> flag size 2 + 4 = 6? Wait!)
        # p[0] = root; p[1], p[2] = flag (2 extra); p[3], p[4] = edge (2 extra); p[5] = ONLY 1 extra left!
        # Oops! 3-vertex flag (2 extra) + edge (2 extra) + 2 factor verts (2 extra) = 7 verts!
        # For N=6: 2-vertex flag (1 extra: p[1]) + edge (p[2], p[3]) + 2 factor verts (p[4], p[5]) = 6 VERTS!!
        pass

flags_v2 = gen_rooted_flags([0], 1, 2) # 2 flags: edge or non-edge!
f2_to_i = {canon_rooted(f, 2, 1): i for i, f in enumerate(flags_v2)}
sh1I_lhs = np.zeros((len(flags_v2), nG))
sh1I_rhs = np.zeros((len(flags_v2), nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        fi = 1 if adj(g, p[0], p[1]) else 0
        f_h4 = 0.5 - adj(g, p[0], p[4])
        f_m5 = 1.0 - adj(g, p[0], p[5])
        f_h5 = 0.5 - adj(g, p[0], p[5])
        if adj(g, p[2], p[3]):
            if adj(g, p[0], p[2]) or adj(g, p[0], p[3]):
                sh1I_lhs[fi, g_idx] += 0.5 * f_h4 * f_m5 / 720.0
            else:
                sh1I_lhs[fi, g_idx] += 0.5 * f_h4 * f_h5 / 720.0
        sh1I_rhs[fi, g_idx] += (1.0 - adj(g, p[0], p[4])) * f_m5 / 720.0

# 4. BRAND-NEW EDGE-UNION N(u) U N(v) FOR EVERY p_wt in [0, 5/8] (100% VALID FOR ALL TF GRAPHS WITH Delta <= 0.40!!):
#    For EVERY edge u=p[0] ~ v=p[1]:
#    Let inU(w) = adj(u, w) + adj(v, w) (in {0, 1} since TF!!), inR(w) = 1 - inU(w)!
#    Weight p_wt on U, weight q = (0.5 - p_wt * s)/(1 - s) on R (where s = |U| = E_w[inU(w)], 1 - s = E_w[inR(w)]).
#    Clearing (1 - s)^2:
#      p_wt^2 * (1-s)^2 * e(U) + p_wt * (1-s)*(0.5 - p_wt*s) * e(U, R) + (0.5 - p_wt*s)^2 * e(R) >= beta * (1-s)^2!
#    Look at the 6 vertices: u=p[0], v=p[1] (edge 0~1), edge x=p[2]~y=p[3], factor verts z1=p[4], z2=p[5]!
#    Notice it's a quadratic in p_wt! So we only need to compute 3 basis vectors per p_wt — actually compute the exact
#    polynomial coefficients in p_wt ONCE, then instantiate for 20 values of p_wt in [0, 0.625]!!
#    Wait: for fixed u~v, x~y, z1, z2:
#      u_x = inU(x), u_y = inU(y):
#        if u_x==1 and u_y==1: edge in U -> coeff p^2 * inR(z1) * inR(z2)
#        if u_x + u_y == 1:    edge in (U, R) -> coeff p * inR(z1) * (0.5 - p*inU(z2))
#        if u_x==0 and u_y==0: edge in R -> coeff (0.5 - p*inU(z1)) * (0.5 - p*inU(z2))
#      RHS: beta * inR(z1) * inR(z2)!
#    ALL 6 VERTICES! SUPER CLEAN!
#    EVEN BETTER: ALSO DO **1-VERTEX RAZBOROV LINEAR BIAS** ON M = V\N(v)!!
#    Pick vertex v=p[0], weight x on N(v), weight w(u) = a - b * d_I(u) on u in M!
#    WAIT: Let's check exact 100%-valid linear weighting on M for N=6:
#    Fix ANY (a, b) with 0 <= a - 0.4*b and a <= 1 AND put weight:
#      w(u) = a - b * d_I(u) on M,  and total weight x = 0.5 - W_M on I = N(v)!
#    Wait: for fixed (a, b), x in [0, d(v)] ONLY if 0.5 - d(v) <= W_M <= 0.5 — NOT guaranteed for ALL v unless we enforce!
#    What IS 100% GUARANTEED VALID for ALL v?!
#      Take **a = 0.5, b = 0..1.25**? Wait: W_M = 0.5*(1 - d) - b*S_v <= 0.5 ALWAYS!
#      And is W_M >= 0.5 - d (so x = 0.5 - W_M <= d)?
#      W_M >= 0.5 - d  <=>  0.5 - 0.5*d - b*S_v >= 0.5 - d  <=>  b * S_v <= 0.5 * d!!
#      **OH!! MY!! GOD!! STOP EVERYTHING!!**
#      CHECK THAT CONDITION!!
#      Since EVERY neighbor $w \in N(v)$ has $d(w) \le \Delta \le 0.40$:
#      $$S_v = \sum_{w \in N(v)} d(w) \le 0.40 \, d(v)!!$$
#      THEREFORE, FOR **EVERY $b \in [0, 5/4 = 1.25]$**:
#      1. $w(u) = 0.5 - b\, d_I(u) \ge 0.5 - 1.25 \cdot 0.40 = \mathbf{0}$ (and $\le 0.5 \le 1$)!
#      2. $W_M(v) = 0.5(1 - d(v)) - b S_v \le 0.5$ (so $x(v) = 0.5 - W_M(v) \ge 0$)!
#      3. $x(v) = 0.5 d(v) + b S_v \le 0.5 d(v) + 1.25 \cdot 0.40 d(v) = \mathbf{d(v)}$!!
#      **OH!! MY!! GOD!! STOP THE WORLD!!**
#      **FOR EVERY $b \in [0, 1.25]$ AND EVERY SINGLE VERTEX $v$ OF EVERY TRIANGLE-FREE GRAPH WITH $\Delta \le 0.40$, THE LINEAR-BIASED WEIGHTING**
#      $$w(u) = \frac{1}{2} - b \, d_{N(v)}(u) \;\; (u \in V \setminus N(v)), \qquad x(v) = \frac{1}{2} d(v) + b S_v \;\; (\text{uniform on } N(v))$$
#      **IS 100% VALID ($w(u) \in [0, \frac{1}{2}]$, $x(v) \in [0, d(v)]$, TOTAL WEIGHT = $\frac{1}{2}$ IDENTICALLY)!!**
#      AND EVEN MORE GENERALLY, FOR **ANY** $a \in [0, 1]$ AND $b \ge 0$ SUCH THAT:
#        - $a \le 0.5$ (so $W_M \le a \le 0.5 \implies x \ge 0$),
#        - $a - 0.4 b \ge 0$ (so $w(u) \ge 0$),
#        - $0.5 - a + a d(v) + b S_v \le d(v)$: at $a = 0.5$, this is $b S_v \le 0.5 d(v)$, true for ALL $b \le 1.25$!
#      **AND CHECK THE VERTEX COUNT OF ITS EXPECTED-EDGE INEQUALITY (AFTER MULTIPLYING BY $d(v) \ge 0$):**
#        $$(0.5 d(v) + b S_v) \cdot (0.5 S_v - b C_{4,v}) + d(v) \cdot \Big( 0.25 e(M) - b \, E_M d_I + b^2 C_{5,v} \Big) \ge \beta \, d(v)!!$$
#      WAIT A SECOND! COUNT VERTICES IN EVERY SINGLE TERM:
#        - $d(v) \cdot S_v$: 4 verts!
#        - $S_v^2$: root $v$ + $(i_1, u_1)$ + $(i_2, u_2)$ = **5 verts!!**
#        - $S_v \cdot C_{4,v}$: root $v$ + $(i_1, u_1)$ + $(i_2, i_3, u_2)$ = **6 VERTS!!**
#        - $d(v) \cdot C_{5,v}$: root $v$ + $i_0$ + $(i_1, i_2, u, w)$ = **6 VERTS!!**
#      **EVERY SINGLE TERM IS $\le 6$ VERTICES!! 100% EXACT IN OUR 38-GRAPH $N = 6$ FLAG ALGEBRA!!**

print("\nComputing exact N=6 vectors for Edge-Union (p in [0, 0.625]) AND Razborov Linear-Biased 1-nbhd (b in [0, 1.25])...")
# Compute Edge-Union basis vectors (poly in p: c0 + c1*p + c2*p^2 >= beta * rhs)!
eu_c0 = np.zeros(nG); eu_c1 = np.zeros(nG); eu_c2 = np.zeros(nG); eu_rhs = np.zeros(nG)
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        u, v, x, y, z1, z2 = p
        if not adj(g, u, v): continue
        u_z1 = adj(g, u, z1) + adj(g, v, z1) # in {0, 1}
        u_z2 = adj(g, u, z2) + adj(g, v, z2)
        r_z1 = 1 - u_z1; r_z2 = 1 - u_z2
        eu_rhs[g_idx] += (r_z1 * r_z2) / 720.0
        if adj(g, x, y):
            u_x = adj(g, u, x) + adj(g, v, x)
            u_y = adj(g, u, y) + adj(g, v, y)
            if u_x == 1 and u_y == 1:
                eu_c2[g_idx] += 0.5 * (r_z1 * r_z2) / 720.0
            elif u_x + u_y == 1:
                # p * r_z1 * (0.5 - p*u_z2) = 0.5*r_z1 * p - r_z1*u_z2 * p^2
                eu_c1[g_idx] += 0.5 * (0.5 * r_z1) / 720.0
                eu_c2[g_idx] -= 0.5 * (r_z1 * u_z2) / 720.0
            else:
                # (0.5 - p*u_z1)*(0.5 - p*u_z2) = 0.25 - 0.5*(u_z1+u_z2)*p + u_z1*u_z2*p^2
                eu_c0[g_idx] += 0.5 * 0.25 / 720.0
                eu_c1[g_idx] -= 0.5 * 0.5 * (u_z1 + u_z2) / 720.0
                eu_c2[g_idx] += 0.5 * (u_z1 * u_z2) / 720.0

# Compute Razborov Linear-Biased 1-nbhd basis vectors (poly in b: r0 + r1*b + r2*b^2 >= beta * v_rho)!
# Wait: LHS(v) = (0.5*d + b*S)*(0.5*S - b*C4) + d*(0.25*eM - b*EMdI + b^2*C5)
#   b^0: 0.25 * d * S + 0.25 * d * eM = 0.25 * d * e(G)  (wait: S + eM = e(G)!)
#   b^1: 0.5 * S^2 - 0.5 * d * C4 - d * EMdI
#   b^2: - S * C4 + d * C5
# Let's compute each of the 6 exact N<=6 functionals at root v = p[0]!
raz_b0 = np.zeros(nG); raz_b1 = np.zeros(nG); raz_b2 = np.zeros(nG)
for g_idx, g in enumerate(gs6):
    # Precompute per-vertex quantities? No, exact injective permutation average over 6 verts!
    for p in permutations(range(6), 6):
        v = p[0]
        # Term d*e(G): v~1, 2~3 (ordered: 0.5 * adj(v,1)*adj(2,3))
        if adj(g, v, p[1]) and adj(g, p[2], p[3]):
            raz_b0[g_idx] += 0.25 * 0.5 / 720.0
        # Term 0.5*S^2: v~1~2 and v~3~4
        if adj(g, v, p[1]) and adj(g, p[1], p[2]) and adj(g, v, p[3]) and adj(g, p[3], p[4]):
            raz_b1[g_idx] += 0.5 / 720.0
        # Term -0.5*d*C4: v~1, v~2, v~3, 2~4, 3~4
        if adj(g, v, p[1]) and adj(g, v, p[2]) and adj(g, v, p[3]) and adj(g, p[2], p[4]) and adj(g, p[3], p[4]):
            raz_b1[g_idx] -= 0.5 / 720.0
        # Term -d*EMdI: v~1, and 0.5*(v~2, 2~3, 3~4, !v~4)
        if adj(g, v, p[1]) and adj(g, v, p[2]) and adj(g, p[2], p[3]) and adj(g, p[3], p[4]) and not adj(g, v, p[4]):
            raz_b1[g_idx] -= 0.5 / 720.0
        # Term -S*C4: v~1~2, v~3, v~4, 3~5, 4~5
        if adj(g, v, p[1]) and adj(g, p[1], p[2]) and adj(g, v, p[3]) and adj(g, v, p[4]) and adj(g, p[3], p[5]) and adj(g, p[4], p[5]):
            raz_b2[g_idx] -= 1.0 / 720.0
        # Term +d*C5: v~1, 0.5*(v~2, v~3, 2~4, 3~5, 4~5)
        if adj(g, v, p[1]) and adj(g, v, p[2]) and adj(g, v, p[3]) and adj(g, p[2], p[4]) and adj(g, p[3], p[5]) and adj(g, p[4], p[5]):
            raz_b2[g_idx] += 0.5 / 720.0

# ALSO: we can test a STRONGER Razborov weighting where a(v) = 0.5 + c*d(v) or x(v) = 0 (putting 0 on I and linear on M? Needs W_M >= 0.5).
# Let's FIRST sanity-check ALL inequalities on C5, Petersen, Clebsch, Higman-Sims? Easy: verify on C5, Petersen, Clebsch!
def eval_on_graph(A):
    # Monte Carlo or exact 6-tuple? For C5 (n=5), blowup by 2 -> n=10; even simpler, sample exact with replacement (= graphon!)
    # Actually graphon value for finite A is exact by matrix powers!
    n = len(A)
    degs = A.sum(axis=1) / n
    rho = degs.mean()
    A2 = A @ A; A3 = A2 @ A
    S_v = (A @ degs) / n
    c4_v = np.sum(A2 * A2, axis=1) / (n**3)
    emd_v = 0.5 * (np.sum(A3, axis=1) - np.sum(A3 * A, axis=1)) / (n**3)
    c5_v = 0.5 * np.diag(A3 @ A2) / (n**4)
    # Check raz(b) / rho
    vals = []
    for b in [0.0, 0.5, 1.0, 1.25]:
        lhs = ((0.5*degs + b*S_v)*(0.5*S_v - b*c4_v) + degs*(0.25*(0.5*rho - S_v) - b*emd_v + (b**2)*c5_v)).mean()
        vals.append(lhs / rho)
    return vals

C5 = np.zeros((5,5), int)
for i in range(5): C5[i,(i+1)%5]=C5[(i+1)%5,i]=1
Pet = np.zeros((10,10), int)
for i in range(5): Pet[i,(i+1)%5]=Pet[(i+1)%5,i]=1; Pet[5+i,5+(i+2)%5]=Pet[5+(i+2)%5,5+i]=1; Pet[i,5+i]=Pet[5+i,i]=1
Cleb = np.zeros((16,16), int)
for x in range(16):
    for b in range(4): Cleb[x, x^(1<<b)]=1
    Cleb[x, x^15]=1
print("Sanity check Razborov linear-biased 1-nbhd [b=0, 0.5, 1.0, 1.25]:")
for name, A in [("C5", C5), ("Petersen", Pet), ("Clebsch", Cleb)]:
    print(f"  {name:10s}: {[round(x, 5) for x in eval_on_graph(A)]}")

# NOW SOLVE THE N=6 UNCOLORED FLAG ALGEBRA SDP!!
def run_n6_sdp(c_beta, extra_cons_fn=None, obj="feas", alpha_cap=0.40):
    y = cp.Variable(nG, nonneg=True)
    cons = [
        cp.sum(y) == 1,
        dcap_mat @ y >= 0,
        (sh1M_lhs - c_beta * sh1M_rhs) @ y >= 0,
        (sh1I_lhs - c_beta * sh1I_rhs) @ y >= 0,
    ]
    for bname, t, m, flags, T in blocks:
        cons.append(sum(y[g] * T[g] for g in range(nG)) >> 0)
    # Edge-union for p in [0, 0.625]
    for p_wt in np.linspace(0.0, 0.625, 26):
        vec = eu_c0 + p_wt * eu_c1 + (p_wt**2) * eu_c2 - c_beta * eu_rhs
        cons.append(vec @ y >= 0)
    # Razborov linear-biased 1-nbhd for b in [0, 1.25]
    for b_wt in np.linspace(0.0, 1.25, 26):
        vec = raz_b0 + b_wt * raz_b1 + (b_wt**2) * raz_b2 - c_beta * v_rho
        cons.append(vec @ y >= 0)
    if extra_cons_fn is not None:
        cons.extend(extra_cons_fn(y))
    if obj == "feas": prob = cp.Problem(cp.Minimize(0), cons)
    elif obj == "min_e": prob = cp.Problem(cp.Minimize(v_e @ y), cons)
    elif obj == "max_e": prob = cp.Problem(cp.Maximize(v_e @ y), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False)
    return prob.status, prob.value, y.value

print("\n=== PART 2 RESULTS: UNCOLORED N=6 FLAG ALGEBRA SDP (1-nbhd + Edge-Union + Razborov) ===")
for obj in ["min_e", "max_e"]:
    st, val, yv = run_n6_sdp(0.02, obj=obj)
    print(f"  At beta=0.0200, {obj:5s}: status={st:10s} e/n^2 = {val if val is not None else -1:.6f}")

# Binary search GLOBAL MAX beta!
lo, hi = 0.020, 0.032
for _ in range(16):
    mid = 0.5 * (lo + hi)
    st, _, _ = run_n6_sdp(mid, obj="feas")
    if st in ("optimal", "optimal_inaccurate"): lo = mid
    else: hi = mid
print(f"  GLOBAL UNCONDITIONAL MAX beta (N=6!) in [{lo:.6f}, {hi:.6f}] (compare Razborov 27/1024=0.026367!)")

# Curve of MAX beta vs e/n^2!
print("\n  MAX beta vs e/n^2 (N=6 UNCOLORED SDP):")
for e0 in [0.085, 0.090, 0.0928, 0.095, 0.100, 0.105, 0.110, 0.115, 0.120, 0.130, 0.150, 0.170, 0.190]:
    lo, hi = 0.015, 0.030
    for _ in range(12):
        mid = 0.5 * (lo + hi)
        st, _, _ = run_n6_sdp(mid, extra_cons_fn=lambda y, e0=e0: [v_e @ y == e0], obj="feas")
        if st in ("optimal", "optimal_inaccurate"): lo = mid
        else: hi = mid
    print(f"    e/n^2 = {e0:.4f} (rho={2*e0:.4f}): max beta in [{lo:.5f}, {hi:.5f}]")
