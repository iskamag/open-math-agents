import numpy as np
from itertools import combinations, permutations
from math import perm, comb
import cvxpy as cp

# ============================================================
# PART 1: ELEMENTARY CHECK OF ASYMMETRIC EDGE-HALF INEQUALITY & tau_3=1 EDGE BOUND!
# ============================================================
print("=== PART 1A: REGULAR-GRAPH BOUND FROM ASYMMETRIC EDGE-HALF + EDGE-UNION ===")
# Asymmetric edge half: beta <= rho/8 - c4/4  (where c4 = C4/rho >= rho^3/(1-rho))
# Check max of h(rho) = rho*(1 - rho - 2*rho^2) / (8*(1 - rho)):
rhos = np.linspace(0.15, 0.40, 2501)
hs = rhos * (1 - rhos - 2*rhos**2) / (8 * (1 - rhos))
imax = np.argmax(hs)
print(f"  Pure 5-line asymmetric edge-half + CS: max beta = {hs[imax]:.6f} at rho = {rhos[imax]:.4f} (compare 1/36 = 0.027778!)")
# Wait: where does h(rho) <= 0.0200?
lo_cross = rhos[np.where(hs > 0.02)[0][0]]
hi_cross = rhos[np.where(hs > 0.02)[0][-1]]
print(f"  Beats 0.0200 for rho <= {lo_cross:.4f} (e <= {lo_cross/2:.4f}) and rho >= {hi_cross:.4f} (e >= {hi_cross/2:.4f})!")

# WAIT A SECOND!! LOOK AT hi_cross!! WHAT IS hi_cross?!
# Check h(0.39): 0.39 * (1 - 0.39 - 0.3042) / (8*0.61) = 0.39*0.3058/4.88 = 0.02444
# Check h(0.40): 0.40 * (1 - 0.40 - 0.32) / (8*0.60) = 0.40*0.28/4.80 = 0.02333
# Check lo_cross: at rho = 0.172 -> h(0.172) = 0.01999! So e <= 0.0860!

print("\n=== PART 1B: EXACT FINITE-n CHECK FOR tau_3(G)=1 (G - v is 3-colorable) ===")
# Suppose G on n >= 12 vertices has vertex v such that G - v = A U B U C (a >= b >= c, a+b+c = n-1).
# By alpha < 2n/5: 5a <= 2n - 1, 5b <= 2n - 1.
# Check min of e(G - v) / n^2 from Lemma 0 on (A, B), (A, C), (B, C)!
# Note k = n // 2. We need b + c >= k and a < k.
# e(A,B) > b/(k-a) * E0, e(A,C) > c/(k-a) * E0, e(B,C) > c/(k-b) * E0 (and v has d(v) >= 3 since chi(G) >= 4!).
for n in range(12, 60):
    k = n // 2
    min_e = 1e9
    best_abc = None
    for a in range(1, (2*n - 1)//5 + 1):
        for b in range(1, a + 1):
            c = (n - 1) - a - b
            if c < 0 or c > b: continue
            if a >= k or b + c < k:
                # wait: check if b + c < k can happen!
                # b + c = n - 1 - a >= n - 1 - (2n-1)/5 = (3n - 4)/5.
                # For n >= 12: (3n-4)/5 >= n/2 <=> 6n - 8 >= 5n <=> n >= 8! Always b+c >= k!
                print(f"  WARN n={n} a={a} b={b} c={c}")
                continue
            # Integer lower bounds: 50*(k-a)*e_AB > b*n^2 => e_AB >= (b*n^2) // (50*(k-a)) + 1
            eAB = (b * n * n) // (50 * (k - a)) + 1
            eAC = (c * n * n) // (50 * (k - a)) + 1
            eBC = (c * n * n) // (50 * (k - b)) + 1
            tot = eAB + eAC + eBC + 3 # +3 for d(v) >= 3 since chi(G) >= 4!
            if tot < min_e:
                min_e = tot; best_abc = (a, b, c)
    if 25 * min_e <= 3 * n * n:
        print(f"  n={n:2d}: 25*min_e = {25*min_e} <= 3*n^2 = {3*n*n} (ratio e/n^2 = {min_e/n/n:.5f}, abc={best_abc})")
print("  (Checked all n in 12..59 for 25*e > 3*n^2 when tau_3(G) = 1!)")

# ============================================================
# PART 2: N=6 UNCOLORED FLAG ALGEBRA SDP WITH ASYMMETRIC EDGE HALF!
# ============================================================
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

v_rho = np.array([sum(x.bit_count() for x in g) / 30.0 for g in gs6])
v_e = 0.5 * v_rho

# Delta <= 0.40 on rooted-5 flags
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

# 1-nbhd complement (weighted by rooted-4 flags)
flags_v4 = gen_rooted_flags([0], 1, 4)
f4_to_i = {canon_rooted(f, 4, 1): i for i, f in enumerate(flags_v4)}
sh1M_lhs = np.zeros((len(flags_v4), nG)); sh1M_rhs = np.zeros((len(flags_v4), nG))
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

# 1-nbhd full-I (weighted by rooted-2 flags)
sh1I_lhs = np.zeros((2, nG)); sh1I_rhs = np.zeros((2, nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        fi = 1 if adj(g, p[0], p[1]) else 0
        f_h4 = 0.5 - adj(g, p[0], p[4]); f_m5 = 1.0 - adj(g, p[0], p[5]); f_h5 = 0.5 - adj(g, p[0], p[5])
        if adj(g, p[2], p[3]):
            if adj(g, p[0], p[2]) or adj(g, p[0], p[3]): sh1I_lhs[fi, g_idx] += 0.5 * f_h4 * f_m5 / 720.0
            else: sh1I_lhs[fi, g_idx] += 0.5 * f_h4 * f_h5 / 720.0
        sh1I_rhs[fi, g_idx] += (1.0 - adj(g, p[0], p[4])) * f_m5 / 720.0

# BRAND-NEW ASYMMETRIC EDGE HALF (1 on N(u), 0 on N(v), q_1 = (0.5 - d_u)/(1 - d_u - d_v) on R)!
# Exact formula for ordered edge u=p[0] ~ v=p[1]:
#   (0.5 - d_u)*(1 - d_u - d_v)*e(N(u), R) + (0.5 - d_u)^2*e(R) >= beta * (1 - d_u - d_v)^2!
# ALSO generalize to ANY weight p_u in [0, 1] on N(u) and weight p_v in [0, 1] on N(v) with p_u*d_u + p_v*d_v <= 0.5!
# Specifically, valid for ALL graphs with Delta <= 0.40 whenever 0.4*(p_u + p_v) <= 0.5, i.e. p_u + p_v <= 1.25!!
# CHECK THAT!!
#   (p_u = 1.0, p_v = 0.0): p_u + p_v = 1.0 <= 1.25! (OUR ASYMMETRIC EDGE HALF!!)
#   (p_u = 1.0, p_v = 0.25): p_u + p_v = 1.25! (EVEN SHARPER!!)
#   (p_u = 0.625, p_v = 0.625): symmetric edge-union!
#   (p_u = 0.0, p_v = 0.0): pure R complement! Wait: is |R| = 1 - d_u - d_v >= 0.5? ONLY if d_u + d_v <= 0.5!
#   Wait: when is q = (0.5 - p_u*d_u - p_v*d_v)/(1 - d_u - d_v) in [0, 1] for ALL d_u, d_v in [0, 0.4]?!
#   - q >= 0 <=> p_u*d_u + p_v*d_v <= 0.5 <=> 0.4*(p_u + p_v) <= 0.5 <=> p_u + p_v <= 1.25!
#   - q <= 1 <=> 0.5 - p_u*d_u - p_v*d_v <= 1 - d_u - d_v <=> (1 - p_u)*d_u + (1 - p_v)*d_v <= 0.5
#            <=> 0.4*((1-p_u) + (1-p_v)) <= 0.5 <=> 2 - (p_u + p_v) <= 1.25 <=> p_u + p_v >= 0.75!!
#   **OH!! MY!! GOD!!**
#   FOR **EVERY** PAIR $(p_u, p_v) \in [0, 1]^2$ WITH $\mathbf{0.75 \le p_u + p_v \le 1.25}$:
#   $q = \frac{0.5 - p_u d_u - p_v d_v}{1 - d_u - d_v}$ IS **100% GUARANTEED IN $[0, 1]$ FOR EVERY SINGLE EDGE $(u, v)$ IN EVERY GRAPH WITH $\Delta \le 0.40$**!!
#   (Including $(1, 0)$ -> sum=1.0! $(1, 0.25)$ -> sum=1.25! $(0.75, 0)$ -> sum=0.75! $(0.625, 0.625)$ -> sum=1.25! $(0.375, 0.375)$ -> sum=0.75!!)
#   Compute the 6-term quadratic basis in (p_u, p_v): 1, p_u, p_v, p_u^2, p_u*p_v, p_v^2 (or by u<->v symmetry just p_u, p_v)!

print("\nComputing exact 2-parameter (p_u, p_v) Edge-Half basis on N=6 (valid for ALL 0.75 <= p_u + p_v <= 1.25)...")
# Basis: C_const, C_pu, C_pv, C_pu2, C_pupv, C_pv2, and RHS!
# Actually by u<->v symmetry: C_pu == C_pv, C_pu2 == C_pv2! Let's compute all 6 explicitly to be 100% bug-free!
eh_0 = np.zeros(nG); eh_u = np.zeros(nG); eh_v = np.zeros(nG)
eh_uu = np.zeros(nG); eh_uv = np.zeros(nG); eh_vv = np.zeros(nG); eh_rhs = np.zeros(nG)

for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        u, v, x, y, z1, z2 = p
        if not adj(g, u, v): continue
        u1 = adj(g, u, z1); v1 = adj(g, v, z1); r1 = 1 - u1 - v1
        u2 = adj(g, u, z2); v2 = adj(g, v, z2); r2 = 1 - u2 - v2
        eh_rhs[g_idx] += (r1 * r2) / 720.0
        if not adj(g, x, y): continue
        ux = adj(g, u, x); vx = adj(g, v, x); rx = 1 - ux - vx
        uy = adj(g, u, y); vy = adj(g, v, y); ry = 1 - uy - vy
        # Weight of edge (x,y) is 0.5 * W(x)*W(y) where W(w) = p_u*u_w*r + p_v*v_w*r + (0.5 - p_u*u_z - p_v*v_z)*r_w
        # Factor z1 into W(x), factor z2 into W(y)!
        # W(x; z1) = (0.5*rx) + (ux*r1 - rx*u1)*p_u + (vx*r1 - rx*v1)*p_v
        # W(y; z2) = (0.5*ry) + (uy*r2 - ry*u2)*p_u + (vy*r2 - ry*v2)*p_v
        a0 = 0.5 * rx; au = ux * r1 - rx * u1; av = vx * r1 - rx * v1
        b0 = 0.5 * ry; bu = uy * r2 - ry * u2; bv = vy * r2 - ry * v2
        c = 0.5 / 720.0
        eh_0[g_idx] += c * a0 * b0
        eh_u[g_idx] += c * (a0 * bu + au * b0)
        eh_v[g_idx] += c * (a0 * bv + av * b0)
        eh_uu[g_idx] += c * au * bu
        eh_uv[g_idx] += c * (au * bv + av * bu)
        eh_vv[g_idx] += c * av * bv

# Collect grid of valid (p_u, p_v) in [0,1]^2 with 0.75 <= p_u + p_v <= 1.25 (and p_u >= p_v by sym)
eh_vecs = []
for pu in np.linspace(0.375, 1.0, 14):
    for pv in np.linspace(0.0, pu, 14):
        if 0.75 - 1e-9 <= pu + pv <= 1.25 + 1e-9:
            vec = eh_0 + pu*eh_u + pv*eh_v + (pu**2)*eh_uu + (pu*pv)*eh_uv + (pv**2)*eh_vv
            eh_vecs.append((pu, pv, vec))
print(f"Built {len(eh_vecs)} exact 2-parameter (p_u, p_v) Edge-Half inequalities!")

# Also include Razborov linear-biased 1-nbhd (b in [0, 1.25])
raz_b0 = np.zeros(nG); raz_b1 = np.zeros(nG); raz_b2 = np.zeros(nG)
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        v = p[0]
        if adj(g, v, p[1]) and adj(g, p[2], p[3]): raz_b0[g_idx] += 0.125 / 720.0
        if adj(g, v, p[1]) and adj(g, p[1], p[2]) and adj(g, v, p[3]) and adj(g, p[3], p[4]): raz_b1[g_idx] += 0.5 / 720.0
        if adj(g, v, p[1]) and adj(g, v, p[2]) and adj(g, v, p[3]) and adj(g, p[2], p[4]) and adj(g, p[3], p[4]): raz_b1[g_idx] -= 0.5 / 720.0
        if adj(g, v, p[1]) and adj(g, v, p[2]) and adj(g, p[2], p[3]) and adj(g, p[3], p[4]) and not adj(g, v, p[4]): raz_b1[g_idx] -= 0.5 / 720.0
        if adj(g, v, p[1]) and adj(g, p[1], p[2]) and adj(g, v, p[3]) and adj(g, v, p[4]) and adj(g, p[3], p[5]) and adj(g, p[4], p[5]): raz_b2[g_idx] -= 1.0 / 720.0
        if adj(g, v, p[1]) and adj(g, v, p[2]) and adj(g, v, p[3]) and adj(g, p[2], p[4]) and adj(g, p[3], p[5]) and adj(g, p[4], p[5]): raz_b2[g_idx] += 0.5 / 720.0

def solve_n6(c_beta, extra_cons_fn=None, obj="feas"):
    y = cp.Variable(nG, nonneg=True)
    cons = [
        cp.sum(y) == 1,
        dcap_mat @ y >= 0,
        (sh1M_lhs - c_beta * sh1M_rhs) @ y >= 0,
        (sh1I_lhs - c_beta * sh1I_rhs) @ y >= 0,
    ]
    for bname, t, m, flags, T in blocks:
        cons.append(sum(y[g] * T[g] for g in range(nG)) >> 0)
    for pu, pv, vec in eh_vecs:
        cons.append((vec - c_beta * eh_rhs) @ y >= 0)
    for b_wt in np.linspace(0.0, 1.25, 11):
        cons.append((raz_b0 + b_wt*raz_b1 + (b_wt**2)*raz_b2 - c_beta*v_rho) @ y >= 0)
    if extra_cons_fn is not None:
        cons.extend(extra_cons_fn(y))
    if obj == "feas": prob = cp.Problem(cp.Minimize(0), cons)
    elif obj == "min_e": prob = cp.Problem(cp.Minimize(v_e @ y), cons)
    elif obj == "max_e": prob = cp.Problem(cp.Maximize(v_e @ y), cons)
    try:
        prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
        if prob.status in ("optimal", "optimal_inaccurate"):
            return True, prob.value, y.value
        elif prob.status in ("infeasible", "infeasible_inaccurate"):
            return False, None, None
    except Exception:
        pass
    prob.solve(solver=cp.SCS, verbose=False, eps=1e-6, max_iters=10000)
    return (prob.status in ("optimal", "optimal_inaccurate")), prob.value, y.value

print("\n=== PART 2 RESULTS: UNCOLORED N=6 SDP WITH 2-PARAM (p_u, p_v) EDGE-HALF! ===")
ok_min, val_min, y_min = solve_n6(0.02, obj="min_e")
ok_max, val_max, y_max = solve_n6(0.02, obj="max_e")
print(f"  At beta=0.0200: min_e = {val_min:.6f} (old R2.H3.R1 = 0.092800!), max_e = {val_max:.6f}")

# Global unconditional max beta!
lo, hi = 0.020, 0.030
for _ in range(15):
    mid = 0.5 * (lo + hi)
    ok, _, _ = solve_n6(mid, obj="feas")
    if ok: lo = mid
    else: hi = mid
print(f"  GLOBAL UNCONDITIONAL MAX beta (N=6!) in [{lo:.6f}, {hi:.6f}] (Krivelevich 1/36=0.027778, Razborov 27/1024=0.026367!)")

# Curve of max beta vs e/n^2!
print("\n  MAX beta vs e/n^2:")
for e0 in [0.090, 0.0928, 0.095, 0.100, 0.105, 0.110, 0.120, 0.130, 0.150, 0.170, 0.190]:
    lo, hi = 0.015, 0.0285
    for _ in range(12):
        mid = 0.5 * (lo + hi)
        ok, _, _ = solve_n6(mid, extra_cons_fn=lambda y, e0=e0: [v_e @ y == e0], obj="feas")
        if ok: lo = mid
        else: hi = mid
    print(f"    e/n^2 = {e0:.4f} (rho={2*e0:.4f}): max beta in [{lo:.5f}, {hi:.5f}]")
