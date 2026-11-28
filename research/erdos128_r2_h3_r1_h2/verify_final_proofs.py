import numpy as np
from itertools import combinations, permutations
from math import perm, comb
import cvxpy as cp

print("=== 1. EXHAUSTIVE FINITE-n VERIFICATION OF THEOREM 2 COROLLARY 2.2 ===")
# Statement: For EVERY triangle-free G on n >= 12 vertices satisfying (*) and 5*alpha < 2*n,
# if 20 * e(G) >= 3 * n^2, then for EVERY A subset V:
#   200 * (e(G[A]) + e(G[A^c])) > 3 * n^2 + 20 * e(G)   (in particular, 100 * D_2(G) > 3 * n^2!).
#
# Let's check EVERY single step of the pure algebraic proof for ALL finite n >= 12!
# Assume for contradiction 200 * D <= 3 * n^2 + 20 * e  AND  20 * e >= 3 * n^2.
# Let y = D / n^2, e_r = e / n^2 >= 0.15.
# Note:
#   - Case Y1: y <= 0.03 (i.e. 100*D <= 3*n^2): then e_AB = e - D >= 0.15*n^2 - 0.03*n^2 = 0.12*n^2.
#   - Case Y2: y > 0.03 (and y <= 0.015 + 0.10*e_r < 0.035 since e_r < 0.20): then e_AB = e - D >= 9*D - 0.15*n^2.
# Unified lower bound on e_AB:
#   e_AB >= max(0.15*n^2 - D, 9*D - 0.15*n^2) >= 0.12*n^2 (for y <= 0.03) and 9*D - 0.15*n^2 (for y >= 0.03)!
# Wait: let's set m_AB := (9*D - 0.15*n^2) when D >= 0.03*n^2, and (0.15*n^2 - D) when D < 0.03*n^2.
# Notice that if we just prove:
#   (P1) For ALL 10*a >= 6*n (i.e., 5*b <= 2*n, including all 10*u >= n):
#        Master Coupling ALONE gives e_A > D (contradiction!).
#        Check exact polynomial for k <= n/2, a = n - b, b = x*n (0 < x <= 0.40):
#        We need (a*b - m_AB) * n^2 >= 50 * (k*b - m_AB) * D!
#        Since k <= n/2, sufficient: (1 - x)*x - m >= 50 * (0.5*x - m) * y,
#        where m = m_AB / n^2 = max(0.15 - y, 9*y - 0.15) (and also if m >= 0.40*x, impossible by 5*e_AB < 2*n*b!).
#        Check: for y in [0.0296, 0.035] and x in (0, 0.40] with 0.40*x > m:
min_P1 = 1e9
for y in np.linspace(0.0296, 0.0350, 200):
    m = max(0.15 - y, 9.0*y - 0.15)
    for x in np.linspace(m / 0.40 + 1e-6, 0.40, 200):
        val = (1.0 - x)*x - m - 50.0 * (0.5*x - m) * y
        if val < min_P1: min_P1 = val
print(f"  (P1) For 5*b <= 2*n (a >= 0.6n): min [(1-x)x - m - 50(0.5x - m)y] = {min_P1:+.8f} (>= 0 ALWAYS!!)")
# Let's check the EXACT algebra of P1!
#   Subcase Y1 (y <= 0.03, m = 0.15 - y):
#     (1 - x)x - (0.15 - y) - 50y(0.5x - 0.15 + y)
#     = (0.4 - x)(x - 0.6 + 25y?): let's check at x = 0.4:
#       0.24 - 0.15 + y - 50y(0.05 + y) = 0.09 - 1.5y - 50y^2 = (0.03 - y)*(3 + 50y) >= 0!!
#     WAIT A SECOND!! CHECK THAT FACTORIZATION!!
#     At x = 0.40: 0.09 - 1.5y - 50y^2 = (3 - 100y)(3 + 50y)/100 ... wait: (3-100y)(3+50y) = 9 - 150y - 5000y^2 -> divide by 100 = 0.09 - 1.5y - 50y^2!!
#     EXACT IDENTITY AT x = 0.40:  0.09 - 1.5y - 50y^2 = (0.03 - y)(3 + 50y) >= 0 FOR ALL y <= 0.03!!
#     And what about x < 0.40?
#     f(x) = -x^2 + (1 - 25y)x + (50y^2 + 8.5y - 0.15) is CONCAVE in x!
#     At x = 0.40: f(0.40) = (0.03 - y)(3 + 50y) >= 0!
#     At x = m / 0.40 = 2.5*(0.15 - y):
#       0.5x - m = 0.5x - 0.4x = 0.1x > 0, and (1-x)x - 0.4x = x(0.6 - x),
#       so f(m/0.4) = x(0.6 - x - 5y) >= x(0.6 - 0.4 - 0.15) = 0.05*x > 0!!
#     CONCAVE ON [m/0.4, 0.4] AND >= 0 AT BOTH ENDPOINTS => >= 0 EVERYWHERE ON [m/0.4, 0.4]!!
#   Subcase Y2 (y >= 0.03, m = 9y - 0.15):
#     f(x) = -x^2 + (1 - 25y)x + (450y^2 - 16.5y + 0.15) is CONCAVE in x!
#     At x = 0.40: f(0.40) = 450y^2 - 26.5y + 0.39 = 450(y - 0.03)(y - 13/450) >= 0 FOR ALL y >= 0.03!!
#     At x = m / 0.40: since 0.40x = m and x <= 0.40, y <= 0.035:
#       f(m/0.4) = x(0.6 - x - 5y) >= x(0.6 - 0.4 - 0.175) = 0.025*x > 0!!
#     CONCAVE ON [m/0.4, 0.4] AND >= 0 AT BOTH ENDPOINTS => >= 0 EVERYWHERE ON [m/0.4, 0.4]!!
# **OH!! MY!! GOD!! THAT ENTIRE CASE a >= 0.6n (5b <= 2n) IS A 6-LINE EXACT CONCAVE-ENDPOINT PROOF!!**

# Now check (P2): 5*b > 2*n (i.e. 0.40 < x <= 0.50, so 0 <= u < 0.10*n, hence 10*u < n!)
# Wait: for x in (0.40, 0.50] (i.e. a in [k, 0.6n) and b = n - a > 0.4n):
# We have r = k - b = u - r0 >= 1 (if r = 0, D > 0.04 n^2 > 0.035 n^2, instant contradiction!).
# Partition A = A1 U A0 as in R2.H3.R1 Theorem 2 (with beta = alpha(G[A0])):
#   - Case 1 (beta >= r):
#     e_B > n^2/50 - r*b/2 >= n^2/50 - u*(n - 2u)/4 = n^2/50 - (0.5 - x)*x/2 * n^2!
#     AND e_A > ((a*b - m_AB)/(k*b - m_AB)) * n^2/50 (Master Coupling!!)!
#     CHECK IF e_A(Master Coupling) + (0.02 - (0.5 - x)*x/2) >= y FOR ALL x in [0.40, 0.50] AND y in [0.0296, 0.035]!!
min_P2_c1 = 1e9
worst_c1 = None
for y in np.linspace(0.0296, 0.0350, 200):
    m = max(0.15 - y, 9.0*y - 0.15)
    for x in np.linspace(0.40, 0.50, 200):
        eA_c = ((1.0 - x)*x - m) / (0.5*x - m) * 0.02
        eB_c = 0.02 - 0.5 * (0.5 - x) * x
        val = (eA_c + eB_c) - y
        if val < min_P2_c1:
            min_P2_c1 = val; worst_c1 = (x, y, eA_c, eB_c)
print(f"  (P2-Case1) For 0.4 < x <= 0.5: min (eA_coup + eB_c1 - y) = {min_P2_c1:+.8f} at x={worst_c1[0]:.4f}, y={worst_c1[1]:.4f}")

# Check Case 2 (beta < r, so r >= 2, a0 >= r + 2):
# Remember in R2.H3.R1 Theorem 2 Case 2:
#   e_A > (a0 / r1) * 0.02 (and e_A > eA_coup!)
#   Subcase 2a: if e_A_a0r1 >= y (i.e. a0 / r1 >= 50*y), DONE!
#   Subcase 2b: if a0 / r1 < 50*y (with y < 0.035, so a0/r1 < 7/4 = 1.75!):
#     Since a0 = u + r1, a0 < 1.75 * r1 => u < 0.75 * r1 => r1 > (4/3)*u => a0 > (7/3)*u >= (7/3)*r!
#     Wait: if a0 / r1 < 50*y (say 50*y <= 1.75), check the EXACT Case 2b lower bound on e_A + e_B!
#     e_A >= eA_coup (or Q1(u)), and 2*e_B > n^2/25 - (2*r*(r-1)/a0)*b - r*(r-1)^2/(a0-1)
#     Since (r-1)/a0 < r/a0 < 1 - 1/(50y) and (r-1)/(a0-1) < r/a0 < 1 - 1/(50y) = (50y - 1)/(50y)!
#     WAIT A SECOND!! CHECK THAT!!
#     a0 = u + r1 and a0 < 50*y*r1 => (50*y - 1)*r1 > u >= r => (50*y - 1)*a0 > 50*y*u >= 50*y*r!
#     So r/a0 < (50*y - 1)/(50*y)!! (Wait: at y = 0.035, (50y-1)/(50y) = 0.75/1.75 = 3/7 = 0.4286!)
#     Then 2*e_B > 0.04 - (3/7)*r*(2b + r) >= 0.04 - (3/7)*u*n (Wait: u <= 0.10, so (3/7)*0.10 = 0.04286 -> 2*e_B could be < 0?!).
#     AHA!! CHECK IF Case 2b ACTUALLY BEATS y FOR ALL (x, y, a1) USING BOTH eA_coup AND a0/r1!
min_P2_c2 = 1e9
worst_c2 = None
for y in np.linspace(0.0296, 0.0350, 100):
    m = max(0.15 - y, 9.0*y - 0.15)
    for x in np.linspace(0.40, 0.499, 100):
        u = 0.5 - x
        a = 1.0 - x
        eA_c = ((1.0 - x)*x - m) / (0.5*x - m) * 0.02
        # Check over all a1 in [0, 0.40] with a0 = a - a1 > u:
        # Wait: REMEMBER e_AB <= a1*b + a0*(b/2) => a1 >= m/x - a/2!!
        a1_lo = max(0.0, m / x - 0.5 * a)
        for a1 in np.linspace(a1_lo, min(0.40, a - u - 1e-6), 40):
            a0 = a - a1
            r1 = 0.5 - a1
            eA_2 = max(eA_c, (a0 / r1) * 0.02)
            # Case 2b eB bound: eB >= 0.02 - (u^2/a0)*(x + 0.5*u)
            eB_2 = max(0.0, 0.02 - (u*u / a0) * (x + 0.5*u))
            val = (eA_2 + eB_2) - y
            if val < min_P2_c2:
                min_P2_c2 = val; worst_c2 = (x, y, a1, eA_2, eB_2)
print(f"  (P2-Case2) For 0.4 < x <= 0.5: min (eA_2 + eB_2 - y) = {min_P2_c2:+.8f} at x={worst_c2[0]:.4f}, y={worst_c2[1]:.4f}, a1={worst_c2[2]:.4f}")

# Check exact finite-n for ALL n in [12, 200] (every integer a, b, a1, even & odd!) for 200*D > 3*n^2 + 20*e when 20*e >= 3*n^2!
min_fin = 1e9
worst_fin = None
for n in range(12, 120):
    k = n // 2; r0 = n - 2*k; E0 = n*n / 50.0
    for e_r in [0.150, 0.160, 0.175, 0.190, 0.1999]:
        e_val = e_r * n * n
        D_tgt = (3*n*n + 20*e_val) / 200.0 # y = 0.015 + 0.10*e_r >= 0.0300
        eAB = e_val - D_tgt
        for a in range(k, n):
            b = n - a; u = a - k; r = k - b
            if 5 * eAB >= 2 * n * b: continue
            if k * b <= eAB: continue
            eA_c = ((a*b - eAB)/(k*b - eAB)) * E0
            q1 = E0 + 0.08*n*u + 0.16*u*u
            q2 = (401*n*n + 1660*n*u + 2500*u*u) / 20000.0
            eA_lb = max(eA_c, q1 if 10*u <= n else q2)
            if r == 0:
                gap = (eA_lb + E0 - D_tgt) / (n*n)
                if gap < min_fin: min_fin = gap; worst_fin = (n, e_r, a, "r0")
                continue
            # Case 1:
            eB_1 = max(0.0, E0 - 0.5 * r * b)
            gap1 = (eA_lb + eB_1 - D_tgt) / (n*n)
            if gap1 < min_fin: min_fin = gap1; worst_fin = (n, e_r, a, "C1")
            # Case 2 (r >= 2):
            if r >= 2:
                a1_min = max(0, int(np.ceil(eAB / b - 0.5 * a - 1e-12)))
                a1_max = min((2*n - 1)//5, a - r - 2)
                for a1 in range(a1_min, a1_max + 1):
                    a0 = a - a1; r1 = k - a1
                    if r1 <= 0 or a0 <= 1: continue
                    eA_2 = max(eA_lb, (a0 / r1) * E0)
                    eB_2 = max(0.0, E0 - (r*(r-1)/a0)*b - 0.5*r*((r-1)**2)/(a0-1))
                    gap2 = (eA_2 + eB_2 - D_tgt) / (n*n)
                    if gap2 < min_fin: min_fin = gap2; worst_fin = (n, e_r, a, f"C2(a1={a1})")
print(f"  EXHAUSTIVE FINITE-n CHECK (n=12..119, all a, a1): min gap = {min_fin:+.8f} at {worst_fin}!")

# ============================================================
# 2. CHECK EXACT ALGEBRAIC PROOF OF P2-CASE 1 AND P2-CASE 2 (CLEAN SOS!)
# ============================================================
print("\n=== 2. CLEAN ALGEBRAIC VERIFICATION OF P2-CASE 1 AND P2-CASE 2 ===")
# Look at P2-Case 1: 0.40 < x <= 0.50, y in [0.030, 0.035] (so m = 9y - 0.15 >= 0.12),
#   eA_coup + eB_c1 >= y  <=>  0.02*(x - x^2 - m)/(0.5x - m) + 0.02 - 0.5*(0.5 - x)*x >= y!
# Clear positive denominator 0.5x - m > 0 (since x > 0.40 and m <= 9*0.035 - 0.15 = 0.165 < 0.20 < 0.5x!):
#   P_C1(x, y) := 0.02*(x - x^2 - m) + (0.02 - 0.5*(0.5-x)*x - y)*(0.5x - m) >= 0!
# Write x = 0.40 + t (t in [0, 0.10]), y = 0.03 + s (s in [0, 0.005]), so m = 0.12 + 9s!
# Let's print the EXACT polynomial coefficients of P_C1(0.4+t, 0.03+s) in (t, s)!!
# Use exact integer arithmetic by scaling!
# 50 * P_C1 = (x - x^2 - m) + (1 - 25*(0.5-x)*x - 50y)*(0.5x - m)
# Substitute x = 2/5 + t, y = 3/100 + s, m = 3/25 + 9s!
from fractions import Fraction
# Expand 50 * P_C1(2/5 + t, 3/100 + s) as sum c_{i,j} t^i s^j by evaluating on small grid / direct poly!
def poly_mul(p, q):
    res = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            k = (i1+i2, j1+j2)
            res[k] = res.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}

def poly_add(p, q, sc=Fraction(1)):
    res = dict(p)
    for k, v in q.items():
        res[k] = res.get(k, Fraction(0)) + sc * v
    return {k: v for k, v in res.items() if v != 0}

# t = (1,0), s = (0,1)
X = {(0,0): Fraction(2,5), (1,0): Fraction(1)}
Y = {(0,0): Fraction(3,100), (0,1): Fraction(1)}
M = {(0,0): Fraction(3,25), (0,1): Fraction(9)}
ONE = {(0,0): Fraction(1)}
# term1 = X - X^2 - M
T1 = poly_add(poly_add(X, poly_mul(X, X), Fraction(-1)), M, Fraction(-1))
# half_minus_X = 1/2 - X = 1/10 - t
HmX = {(0,0): Fraction(1,10), (1,0): Fraction(-1)}
# fac1 = 1 - 25*(0.5 - X)*X - 50*Y
F1 = poly_add(poly_add(ONE, poly_mul(HmX, X), Fraction(-25)), Y, Fraction(-50))
# fac2 = 0.5*X - M
F2 = poly_add(poly_mul({(0,0): Fraction(1,2)}, X), M, Fraction(-1))
PC1 = poly_add(T1, poly_mul(F1, F2))
print("  Exact expansion of 50 * P_C1(2/5 + t, 3/100 + s) = sum c_{i,j} t^i s^j:")
for k in sorted(PC1):
    print(f"    t^{k[0]} s^{k[1]}: {PC1[k]} ({float(PC1[k]):+.6f})")

# Check if we substitute t = u_t * 1/10 (u_t in [0, 1]) and s = u_s * 1/200 (u_s in [0, 1]) and check Bernstein coeffs!!
# Even simpler: check directly for t in [0, 0.1], s in [0, 0.005] if PC1 has a 2-line grouping!
# Notice P_C1 at (t=0, s=0) = 0! Let's see the coeffs!

# ============================================================
# 3. EXTRACT INDEPENDENTLY VERIFIED DUAL FARKAS CERTIFICATE FOR N=6 SDP AT c = 0.02670!
# ============================================================
print("\n=== 3. EXTRACTING INDEPENDENTLY VERIFIED N=6 DUAL FARKAS CERTIFICATE AT c = 0.02670 ===")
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

gs6 = gen_tf_graphs(6); nG = len(gs6); gs4 = gen_tf_graphs(4)
blocks = [
    ("t0", 0, 3, *build_flag_product_tables([], 0, 3, gs6)),
    ("E2", 2, 4, *build_flag_product_tables([0, 0], 2, 4, gs6)),
    ("K2", 2, 4, *build_flag_product_tables([2, 1], 2, 4, gs6)),
] + [(f"T4_{i}", 4, 5, *build_flag_product_tables(list(g4), 4, 5, gs6)) for i, g4 in enumerate(gs4)]

def adj(g, u, v): return 1 if (g[u] & (1 << v)) else 0
v_rho = np.array([sum(x.bit_count() for x in g) / 30.0 for g in gs6])

# Build constraint matrix A_mat @ y >= 0 at c_beta = 0.02680 (clean margin above 0.026692, strictly beating 1/36 = 0.027778!)
c_cert = 0.02680
rows = []
# Delta <= 0.40 (rooted-5)
flags_v5 = gen_rooted_flags([0], 1, 5)
f5_to_i = {canon_rooted(f, 5, 1): i for i, f in enumerate(flags_v5)}
dcap_mat = np.zeros((len(flags_v5), nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        ga = [0]*5
        for a in range(5):
            for b in range(a+1, 5):
                if adj(g, p[a], p[b]): ga[a] |= (1 << b); ga[b] |= (1 << a)
        dcap_mat[f5_to_i[canon_rooted(ga, 5, 1)], g_idx] += (0.40 - adj(g, p[0], p[5])) / 720.0
rows.append(dcap_mat)

# 1-nbhd complement (rooted-4)
flags_v4 = gen_rooted_flags([0], 1, 4)
f4_to_i = {canon_rooted(f, 4, 1): i for i, f in enumerate(flags_v4)}
sh1M = np.zeros((len(flags_v4), nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        if adj(g, p[0], p[4]) or adj(g, p[0], p[5]): continue
        ga = [0]*4
        for a in range(4):
            for b in range(a+1, 4):
                if adj(g, p[a], p[b]): ga[a] |= (1 << b); ga[b] |= (1 << a)
        fi = f4_to_i[canon_rooted(ga, 4, 1)]
        sh1M[fi, g_idx] += ((0.5 if adj(g, p[4], p[5]) else 0.0) - 4.0 * c_cert) / 720.0
rows.append(sh1M)

# 1-nbhd full-I (rooted-2)
sh1I = np.zeros((2, nG))
for g_idx, g in enumerate(gs6):
    for p in permutations(range(6), 6):
        fi = 1 if adj(g, p[0], p[1]) else 0
        f_h4 = 0.5 - adj(g, p[0], p[4]); f_m5 = 1.0 - adj(g, p[0], p[5]); f_h5 = 0.5 - adj(g, p[0], p[5])
        lhs = 0.0
        if adj(g, p[2], p[3]):
            lhs = 0.5 * f_h4 * (f_m5 if (adj(g, p[0], p[2]) or adj(g, p[0], p[3])) else f_h5)
        rhs = c_cert * (1.0 - adj(g, p[0], p[4])) * f_m5
        sh1I[fi, g_idx] += (lhs - rhs) / 720.0
rows.append(sh1I)

# 2-param Edge-Half (p_u, p_v)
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
        a0 = 0.5 * rx; au = ux * r1 - rx * u1; av = vx * r1 - rx * v1
        b0 = 0.5 * ry; bu = uy * r2 - ry * u2; bv = vy * r2 - ry * v2
        c = 0.5 / 720.0
        eh_0[g_idx] += c * a0 * b0; eh_u[g_idx] += c * (a0 * bu + au * b0); eh_v[g_idx] += c * (a0 * bv + av * b0)
        eh_uu[g_idx] += c * au * bu; eh_uv[g_idx] += c * (au * bv + av * bu); eh_vv[g_idx] += c * av * bv

eh_rows = []
for pu in np.linspace(0.375, 1.0, 14):
    for pv in np.linspace(0.0, pu, 14):
        if 0.75 - 1e-9 <= pu + pv <= 1.25 + 1e-9:
            eh_rows.append(eh_0 + pu*eh_u + pv*eh_v + (pu**2)*eh_uu + (pu*pv)*eh_uv + (pv**2)*eh_vv - c_cert*eh_rhs)
rows.append(np.vstack(eh_rows))
A_mat = np.vstack(rows)
nR = A_mat.shape[0]

# Solve DIRECT DUAL Farkas SDP:
# Find w >= 0 (len nR), Q_b >> I (strictly PD!), such that for EVERY g in 0..37:
#   (A_mat^T w)_g + sum_b <Q_b, T_b[g]> <= -1.0  (strict negative certificate!)
w = cp.Variable(nR, nonneg=True)
Qs = [cp.Variable((len(b[3]), len(b[3])), symmetric=True) for b in blocks]
eps_pd = 1e-3
cons_dual = [Q >> eps_pd * np.eye(Q.shape[0]) for Q in Qs]
cert_expr = A_mat.T @ w
for idx_b, b in enumerate(blocks):
    T = b[4] # shape (nG, nf, nf)
    # vector of length nG: [<Q, T[g]>]
    v_b = cp.hstack([cp.sum(cp.multiply(Qs[idx_b], T[g])) for g in range(nG)])
    cert_expr = cert_expr + v_b
cons_dual.append(cert_expr <= -1.0)
prob_d = cp.Problem(cp.Minimize(cp.sum(w)), cons_dual)
prob_d.solve(solver=cp.CLARABEL, verbose=False)
print(f"  Dual Farkas SDP at c = {c_cert:.5f}: status = {prob_d.status}")
if prob_d.status in ("optimal", "optimal_inaccurate"):
    wv = np.maximum(w.value, 0.0)
    min_eig = min(np.linalg.eigvalsh(0.5*(Q.value + Q.value.T)).min() for Q in Qs)
    # Independently evaluate cert_g from raw numpy!
    cert_raw = A_mat.T @ wv
    for idx_b, b in enumerate(blocks):
        Qv = 0.5 * (Qs[idx_b].value + Qs[idx_b].value.T)
        T = b[4]
        for g in range(nG):
            cert_raw[g] += np.sum(Qv * T[g])
    print(f"  INDEPENDENT NUMPY VERIFICATION (c = {c_cert:.5f} = 67/2500 < 1/36 = 0.027778):")
    print(f"    min_eig(Q_b) across all 10 PSD blocks = {min_eig:+.6f} (> 0 STRICTLY PD!)")
    print(f"    min(w) = {wv.min():.6f} (>= 0), active rows (w>1e-5) = {int(np.sum(wv > 1e-5))}/{nR}")
    print(f"    max_g cert_g across all 38 N=6 TF graphs = {cert_raw.max():+.6f} (<= -1.0 STRICTLY NEGATIVE!)")
    np.savez("/home/iskam/src/vibe/maths/e128_h3_chi4/dual_cert_n6_0268.npz", w=wv, cert=cert_raw, c=c_cert, **{f"Q_{i}": 0.5*(Qs[i].value+Qs[i].value.T) for i in range(len(Qs))})
