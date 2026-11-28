import numpy as np
from itertools import combinations, permutations
from math import perm, comb
import cvxpy as cp

# ============================================================
# PART 1: ELEMENTARY D_2(G) LOWER BOUND D_LB(e) VS UPPER BOUND e - 4e^2!
# ============================================================
print("=== PART 1: ELEMENTARY ALL-FINITE-n SQUEEZE D_LB(e) VS e - 4e^2 ===")
# For a graph with e = e(G)/n^2, alpha < 0.40, and every 0.5-subset having > 0.02 edges:
# Take ANY bipartition (A, B) with |A| = a in [0.5, 1], |B| = b = 1 - a, u = a - 0.5.
# Set D = e(A) + e(B), so e(A, B) = e - D.
# Wait: we have MULTIPLE elementary lower bounds on e(A) and e(B):
# (1) e(A) >= F(a)  (our R2.H3.R1 / Bellman potential, e.g. Q1(u) = 0.02 + 0.08u + 0.16u^2 for u<=0.1, Q2(u) for u>0.1)
# (2) NEW 3-LINE BOUND from max_{v in B} d_A(v) >= (e - D)/b:
#     Let d* = (e - D)/b. Since N_A(v) is indep in A, d* < 0.40 (so D > e - 0.40*b!).
#     Also taking N_A(v) (size d*) + (0.5 - d*) uniform from A \ N_A(v) (size a - d*):
#       e(A) > ((a - d*) / (0.5 - d*)) * 0.02  (and EVEN BETTER: since e_2 = e(A) - e_1,
#       remember e_1 = sum_{x in N_A(v)} d_A(x) and e_2 = e(A \ N_A(v)) >= 0; wait we used p*e_1 + p^2*e_2 <= p*e(A)!)
#     WAIT A SECOND! Can we ALSO apply the EXACT SAME trick to A_1 = {x in A : 2 d_B(x) > b}?!
#     YES! Remember Theorem 2 of R2.H3.R1:
#       - Case 1 (alpha(A_0) >= u): e(B) > 0.02 - u*b/2!
#         Wait: PLUS e(A) > max(F(a), ((a - d*)/(0.5 - d*))*0.02)!
#       - Case 2 (alpha(A_0) < u): even better, e(A) + e(B) has the Case 2 lower bound!
#       - Wait: ALSO, in Case 1, we didn't just have d_B(x) <= b/2 for x in A_0:
#         we ALSO know sum_{x in A} d_B(x) = e(A, B) = e - D!
#         HOLD ON!! IF e(A, B) IS HUGE (near 0.4*b, i.e. average d_B(x) over A is big!),
#         then A_1 MUST BE LARGE (so A_0 is SMALL!), OR wait:
#         Take the LOWEST-d_B independent set in A? Even simpler:
#         For EVERY independent set I subset A of size <= u? No, for A_1 = {x in A : d_B(x) > b/2}:
#         e(A, B) = e(A_1, B) + e(A_0, B) <= a_1 * b + a_0 * (b/2) = (a_1 + a/2)*b!
#         Wait: if a = 0.55, b = 0.45, e(A, B) = 0.155, then e(A, B)/b = 0.3444, while a/2 = 0.275,
#         so a_1 >= 0.3444 - 0.275 = 0.0694!
#         AND remember A_1 is INDEPENDENT, so e(A) > (a_0 / (0.5 - a_1)) * 0.02 = ((a - a_1)/(0.5 - a_1)) * 0.02!!
#         WHOA!! THAT GIVES ANOTHER LOWER BOUND ON e(A) WHEN a_1 IS LARGE!!
#         In fact, let's check BOTH d* = (e-D)/b AND a_1 >= (e-D)/b - a/2!
#         Wait: a_1 >= d* - a/2 <= d*, so d* itself is ALWAYS >= a_1, hence (a - d*)/(0.5 - d*) is ALREADY stronger than (a - a_1)/(0.5 - a_1)!!
#         EVEN BETTER: For ANY v in B, N_A(v) is independent of size d_A(v), AND e(A) >= (a - d_A(v))/(0.5 - d_A(v)) * 0.02!
#         What if we ALSO know e(A \ N_A(v))? No, wait: for v in B with d_A(v) >= d*, what about e(B)?!
#
# Let's compute the exact squeeze D_LB(e) vs e - 4*e^2 for e in [0.15, 0.20]!

def D_LB_elem(e):
    # Minimize D over all a in [0.5, 0.99] such that all inequalities can hold simultaneously!
    best_D = 1.0
    best_a = 0.5
    for a in np.linspace(0.50, 0.90, 801):
        b = 1.0 - a
        u = a - 0.5
        # Binary search for smallest D >= 0 consistent with e and a:
        lo, hi = 0.0, e
        for _ in range(40):
            D = 0.5 * (lo + hi)
            # Check feasibility of D at this (e, a):
            # 1) d* = (e - D)/b < 0.40
            dstar = (e - D) / b
            if dstar >= 0.40:
                lo = D; continue
            # 2) Lower bound on e(A):
            q1 = 0.02 + 0.08*u + 0.16*u*u
            q2 = 401/20000 + 83/1000*u + 0.125*u*u
            eA_lb = min(q1, q2)
            if dstar < 0.50:
                eA_lb = max(eA_lb, ((a - dstar) / (0.5 - dstar)) * 0.02)
            # 3) Lower bound on e(B) if u == 0: e(B) >= 0.02
            if u < 1e-12:
                eB_lb = 0.02
                if eA_lb + eB_lb > D:
                    lo = D; continue
            else:
                # Theorem 2 Case 1 vs Case 2:
                # In Case 1 (alpha(A_0) >= u): e(B) >= max(0, 0.02 - u*b/2)
                eB_c1 = max(0.0, 0.02 - 0.5 * u * b)
                # Wait: can Case 2 have smaller e(A) + e(B)?
                # In Case 2 (alpha(A_0) < u): e(A) >= (a_0 / (0.5 - a_1)) * 0.02 = ((a - a_1)/(0.5 - a_1))*0.02
                # AND e(B) >= 0.02 - (u/a_0)*u*b - (u/a_0)^2 * (a_0 * u / 2) = 0.02 - (u^2/a_0)*(b + u/2)
                # Check min over a_1 in [max(0, dstar - a/2), min(0.4, a - u)]:
                c2_min = 1.0
                a1_lo = max(0.0, dstar - 0.5 * a)
                a1_hi = min(0.40, a - u - 1e-9)
                if a1_lo <= a1_hi:
                    for a1 in np.linspace(a1_lo, a1_hi, 25):
                        a0 = a - a1
                        eA_2 = max(eA_lb, (a0 / (0.5 - a1)) * 0.02)
                        eB_2 = max(0.0, 0.02 - (u * u / a0) * (b + 0.5 * u))
                        if eA_2 + eB_2 < c2_min:
                            c2_min = eA_2 + eB_2
                D_req = min(eA_lb + eB_c1, c2_min)
                if D_req > D:
                    lo = D; continue
            hi = D
        if hi < best_D:
            best_D = hi; best_a = a
    return best_D, best_a

print(f"{'e/n^2':>8s} | {'D_LB(e)':>9s} {'at a':>6s} | {'e-4e^2':>9s} {'gap':>9s} | {'0.04-D_LB':>9s}")
for e in [0.150, 0.160, 0.170, 0.175, 0.180, 0.185, 0.190, 0.192, 0.195, 0.197, 0.198, 0.199, 0.1995, 0.1999]:
    dlb, ba = D_LB_elem(e)
    ub = e - 4 * e * e
    print(f"{e:8.4f} | {dlb:9.6f} {ba:6.3f} | {ub:9.6f} {ub - dlb:+9.6f} | {0.04 - dlb:+9.6f}")

# WAIT A SECOND!! CHECK WHAT HAPPENS AT e = 0.199 WITH e - 4e^2 vs D_LB!!
# ALSO CHECK: What if we don't just drop e_2 in p*e_1 + p^2*e_2 <= p*e(A)?!
# In fact, for v in B with N_A(v) = I_v: e(A) = e_1 + e_2, where e_1 = e(I_v, A\I_v) and e_2 = e(A\I_v)!
# Even better: AVERAGING OVER ALL v in B, what is sum_{v in B} e(N_A(v), A\N_A(v))?!
# Every edge xy in E(A) has x and y with DISJOINT neighborhoods in B (TRIANGLE-FREE!!)!
# So for EVERY edge xy in E(A), at most d_B(x) + d_B(y) <= b vertices v in B hit {x, y}!
# Wait: v in B has xy in e_1(v) iff v hits EXACTLY ONE of x, y (which is AUTOMATICALLY equivalent to hitting at least one, since TF!)
# So sum_{v in B} e_1(v) = sum_{xy in E(A)} (d_B(x) + d_B(y)) <= b * e(A)!!
# WAIT A SECOND!! STOP EVERYTHING!!
# READ THAT EQUATION AGAIN!!
#   sum_{v in B} e_1(v) <= b * e(A)  ==>  AVERAGE OF e_1(v) OVER v in B IS <= e(A) (trivial),
#   WAIT: WHAT ABOUT e_2(v) = e(A) - e_1(v)?!
#   Wait: if d_B(x) + d_B(y) = b, then e_1(v) = e(A) and e_2(v) = 0 (like Petersen, where every edge in A = 3K_2 has d_B(x)+d_B(y) = 2+2 = 4 = b!).
#   What if e(A) is NOT tight? Let's check BOTH e(A) and the 2-colored N=5 Flag Algebra SDP WITH (*)!

# ============================================================
# PART 2: NON-SYMMETRIC 2-COLORED (MAX-CUT) N=5 FLAG ALGEBRA SDP WITH (*)!!
# ============================================================
print("\n=== PART 2: NON-SYMMETRIC 2-COLORED (MAX-CUT) N=5 FLAG ALGEBRA SDP WITH (*) ===")
# Fix |A| = a >= 0.5 >= b = |B|! (NO A<->B symmetry!)
# First count non-symmetric 2-colored TF graphs on N=5!

def canon_2col_ns(adj_bits, cols, n):
    best = None
    for p in permutations(range(n)):
        ccode = 0
        for i in range(n):
            if cols[p[i]]: ccode |= (1 << i)
        ecode = 0; bit = 0
        for i in range(n):
            pi = p[i]
            for j in range(i+1, n):
                if adj_bits[pi] & (1 << p[j]):
                    ecode |= (1 << bit)
                bit += 1
        key = (ccode, ecode)
        if best is None or key < best:
            best = key
    return best

def gen_2col_ns(n):
    cur = [((0,), (0,)), ((0,), (1,))]
    for sz in range(2, n + 1):
        seen = set(); nxt = []
        for g, cols in cur:
            for new_c in (0, 1):
                for mask in range(1 << (sz - 1)):
                    ok = True
                    for i in range(sz - 1):
                        if (mask & (1 << i)) and (g[i] & mask):
                            ok = False; break
                    if not ok: continue
                    ng = list(g) + [mask]
                    for i in range(sz - 1):
                        if mask & (1 << i): ng[i] |= (1 << (sz - 1))
                    nc = list(cols) + [new_c]
                    k = canon_2col_ns(ng, nc, sz)
                    if k not in seen:
                        seen.add(k); nxt.append((tuple(ng), tuple(nc)))
        cur = nxt
    return cur

def canon_2col_rooted(g, cols, n, t):
    best = None
    for p in permutations(range(t, n)):
        full = list(range(t)) + list(p)
        ccode = 0
        for i in range(n):
            if cols[full[i]]: ccode |= (1 << i)
        ecode = 0; bit = 0
        for i in range(n):
            pi = full[i]
            for j in range(i+1, n):
                if g[pi] & (1 << full[j]):
                    ecode |= (1 << bit)
                bit += 1
        key = (ccode, ecode)
        if best is None or key < best:
            best = key
    return best

def gen_2col_rooted(tg, tcols, t, m):
    cur = [(tuple(tg), tuple(tcols))]
    for sz in range(t + 1, m + 1):
        seen = set(); nxt = []
        for g, cols in cur:
            for new_c in (0, 1):
                for mask in range(1 << (sz - 1)):
                    ok = True
                    for i in range(sz - 1):
                        if (mask & (1 << i)) and (g[i] & mask):
                            ok = False; break
                    if not ok: continue
                    ng = list(g) + [mask]
                    for i in range(sz - 1):
                        if mask & (1 << i): ng[i] |= (1 << (sz - 1))
                    nc = list(cols) + [new_c]
                    k = canon_2col_rooted(ng, nc, sz, t)
                    if k not in seen:
                        seen.add(k); nxt.append((tuple(ng), tuple(nc)))
        cur = nxt
    return cur

def build_2col_ns_tables(tg, tcols, t, m, gs_target):
    N = 2 * m - t
    flags = gen_2col_rooted(tg, tcols, t, m)
    nf = len(flags)
    f2i = {canon_2col_rooted(f[0], f[1], m, t): i for i, f in enumerate(flags)}
    nG = len(gs_target)
    T = np.zeros((nG, nf, nf))
    denom = perm(N, t) * comb(N - t, m - t) * comb(N - m, m - t)
    for g_idx, (g, cols) in enumerate(gs_target):
        for p in permutations(range(N), t):
            ok = True
            for a in range(t):
                if cols[p[a]] != tcols[a]:
                    ok = False; break
            if not ok: continue
            for a in range(t):
                for b in range(a+1, t):
                    if bool(g[p[a]] & (1 << p[b])) != bool(tg[a] & (1 << b)):
                        ok = False; break
                if not ok: break
            if not ok: continue
            rem = [v for v in range(N) if v not in p]
            for A in combinations(rem, m - t):
                B = tuple(v for v in rem if v not in A)
                va = list(p) + list(A); vb = list(p) + list(B)
                ga = [0]*m; gb = [0]*m
                ca = [cols[v] for v in va]; cb = [cols[v] for v in vb]
                for a in range(m):
                    for b in range(a+1, m):
                        if g[va[a]] & (1 << va[b]):
                            ga[a] |= (1 << b); ga[b] |= (1 << a)
                        if g[vb[a]] & (1 << vb[b]):
                            gb[a] |= (1 << b); gb[b] |= (1 << a)
                ia = f2i[canon_2col_rooted(ga, ca, m, t)]
                ib = f2i[canon_2col_rooted(gb, cb, m, t)]
                T[g_idx, ia, ib] += 1.0 / denom
    T = 0.5 * (T + np.transpose(T, (0, 2, 1)))
    return flags, T

gs5 = gen_2col_ns(5)
nG = len(gs5)
print(f"Non-symmetric 2-colored TF graphs at N=5: {nG}")

blocks = []
blocks.append(("V0", 1, 3, *build_2col_ns_tables([0], [0], 1, 3, gs5)))
blocks.append(("V1", 1, 3, *build_2col_ns_tables([0], [1], 1, 3, gs5)))
gs3 = gen_2col_ns(3)
for idx3, (tg, tc) in enumerate(gs3):
    blocks.append((f"T3_{idx3}", 3, 4, *build_2col_ns_tables(list(tg), list(tc), 3, 4, gs5)))
print(f"Built {len(blocks)} PSD blocks (max dim {max(len(b[3]) for b in blocks)})")

def adj(g, u, v): return 1 if (g[u] & (1 << v)) else 0

def comp(fn, m):
    out = np.zeros(nG)
    for idx, (g, cols) in enumerate(gs5):
        s = 0.0; cnt = 0
        for p in permutations(range(5), m):
            cnt += 1
            s += fn(g, cols, p)
        out[idx] = s / cnt
    return out

v_a = comp(lambda g, c, p: 1.0 if c[p[0]] == 0 else 0.0, 1)
v_b = 1.0 - v_a
v_e = 0.5 * comp(lambda g, c, p: adj(g, p[0], p[1]), 2)
v_eA = 0.5 * comp(lambda g, c, p: 1.0 if (adj(g, p[0], p[1]) and c[p[0]] == 0 and c[p[1]] == 0) else 0.0, 2)
v_eB = 0.5 * comp(lambda g, c, p: 1.0 if (adj(g, p[0], p[1]) and c[p[0]] == 1 and c[p[1]] == 1) else 0.0, 2)
v_D2 = v_eA + v_eB

# 1. Local max-cut optimality for BOTH colors (color 0: d_B >= d_A; color 1: d_A >= d_B)
#    Weighted by all rooted-4 flags!
loc_rows = []
for root_c in (0, 1):
    flags_v4 = gen_2col_rooted([0], [root_c], 1, 4)
    f4_to_i = {canon_2col_rooted(f[0], f[1], 4, 1): i for i, f in enumerate(flags_v4)}
    mat = np.zeros((len(flags_v4), nG))
    for g_idx, (g, cols) in enumerate(gs5):
        for p in permutations(range(5), 5):
            if cols[p[0]] != root_c: continue
            if not adj(g, p[0], p[4]): continue
            sign = 1.0 if cols[p[4]] != root_c else -1.0
            ga = [0]*4; ca = [cols[p[a]] for a in range(4)]
            for a in range(4):
                for b in range(a+1, 4):
                    if adj(g, p[a], p[b]):
                        ga[a] |= (1 << b); ga[b] |= (1 << a)
            mat[f4_to_i[canon_2col_rooted(ga, ca, 4, 1)], g_idx] += sign / 120.0
    loc_rows.append(mat)
loc_mat = np.vstack(loc_rows)

# 2. Global 1-nbhd cut: e(V\N(v)) - D_2 >= 0, weighted by all rooted-3 flags!
ncut_rows = []
for root_c in (0, 1):
    flags_v3 = gen_2col_rooted([0], [root_c], 1, 3)
    f3_to_i = {canon_2col_rooted(f[0], f[1], 3, 1): i for i, f in enumerate(flags_v3)}
    mat = np.zeros((len(flags_v3), nG))
    for g_idx, (g, cols) in enumerate(gs5):
        for p in permutations(range(5), 5):
            if cols[p[0]] != root_c: continue
            if not adj(g, p[3], p[4]): continue
            in_M = (not adj(g, p[0], p[3])) and (not adj(g, p[0], p[4]))
            in_D2 = (cols[p[3]] == cols[p[4]])
            diff = (1.0 if in_M else 0.0) - (1.0 if in_D2 else 0.0)
            if diff == 0.0: continue
            ga = [0]*3; ca = [cols[p[a]] for a in range(3)]
            for a in range(3):
                for b in range(a+1, 3):
                    if adj(g, p[a], p[b]):
                        ga[a] |= (1 << b); ga[b] |= (1 << a)
            mat[f3_to_i[canon_2col_rooted(ga, ca, 3, 1)], g_idx] += 0.5 * diff / 120.0
    ncut_rows.append(mat)
ncut_mat = np.vstack(ncut_rows)

# 3. SPARSE-HALF (*) INEQUALITIES ON (A, B) WITH |A| = a >= 0.5!!
#    (a) Random half inside A:  e(A) >= 4*c * a^2  (degree 2 vs degree 2!)
#        Exact polynomial: v_eA - 4*c * E[c[0]==0, c[1]==0] >= 0!
#        Multiply by ANY 3-vertex flag? Even just global!
v_a2 = comp(lambda g, c, p: 1.0 if (c[p[0]]==0 and c[p[1]]==0) else 0.0, 2)
#    (b) Random half inside V \ N(v) (for EVERY v, since d(v) <= 0.4 < 0.5):
#        e(V \ N(v)) >= 4*c * (1 - d(v))^2!
#        Weighted by ALL rooted-2 flags (size 2+3-1=4) OR rooted-3 flags (size 3+3-1=5)!
#        Wait: e(V\N(v)) = 0.5 * E_{1,2}[ adj(1,2) * !0~1 * !0~2 ],
#        (1 - d(v))^2 = E_{1,2}[ !0~1 * !0~2 ]!
#        BOTH are 3-vertex rooted at v=0!! So weighted by ALL rooted-3 flags (3+3-1=5)!!
#    (c) FULL N(v) + uniform (0.5 - d(v)) on V \ N(v) (for EVERY v):
#        (0.5 - d(v)) * (0.5 * S_v + (0.5 - d(v)) * e(G)) >= c * (1 - d(v))^2!
#        Degree 4 rooted at v=0 -> weighted by rooted-2 flags (size 2+4-1=5)!
#    (d) OUR BRAND-NEW MAX-CUT SPARSE HALF INSIDE A!!
#        For EVERY vertex v (BOTH v in A and v in B!!):
#        N_A(v) is independent inside A, size d_A(v) <= d(v) <= 0.4 < 0.5 <= a!
#        Put ALL of N_A(v) + (0.5 - d_A(v)) uniform from A \ N_A(v) (size a - d_A(v)):
#        Expected edges = p * e(N_A(v), A\N_A(v)) + p^2 * e(A\N_A(v)) >= c, where p = (0.5 - d_A(v))/(a - d_A(v))!
#        Clear (a - d_A(v))^2:
#          (0.5 - d_A(v)) * (a - d_A(v)) * e(N_A(v), A\N_A(v))
#        + (0.5 - d_A(v))^2 * e(A \ N_A(v))
#        - c * (a - d_A(v))^2 >= 0!!
#        COUNT VERTICES!!
#          d_A(v) = 1 extra vert; a = 1 extra vert; edge in A = 2 extra verts!
#          1 + 1 + 2 = 4 extra verts + root v = **5 VERTICES TOTAL!!**
#        **OH!! MY!! GOD!! IT FITS EXACTLY INTO N = 5!!**
#        Let's ALSO check: putting 0 on N_A(v) and 0.5 on A\N_A(v) is only valid if a - d_A(v) >= 0.5, so SKIP that one (not always valid!),
#        while putting ALL of N_A(v) is ALWAYS 100% VALID because d_A(v) <= d(v) <= 0.4 < 0.5 <= a!!

print("Building exact N=5 sparse-half (*) functionals (global + N(v) + NEW N_A(v) inside A)...")
# (b) e(V\N(v)) - 4*c*(1 - d(v))^2 >= 0, weighted by rooted-3 flags!
sh_M_lhs = []
sh_M_rhs = []
for root_c in (0, 1):
    flags_v3 = gen_2col_rooted([0], [root_c], 1, 3)
    f3_to_i = {canon_2col_rooted(f[0], f[1], 3, 1): i for i, f in enumerate(flags_v3)}
    ml = np.zeros((len(flags_v3), nG)); mr = np.zeros((len(flags_v3), nG))
    for g_idx, (g, cols) in enumerate(gs5):
        for p in permutations(range(5), 5):
            if cols[p[0]] != root_c: continue
            in_M = (not adj(g, p[0], p[3])) and (not adj(g, p[0], p[4]))
            if not in_M: continue
            ga = [0]*3; ca = [cols[p[a]] for a in range(3)]
            for a in range(3):
                for b in range(a+1, 3):
                    if adj(g, p[a], p[b]):
                        ga[a] |= (1 << b); ga[b] |= (1 << a)
            fi = f3_to_i[canon_2col_rooted(ga, ca, 3, 1)]
            if adj(g, p[3], p[4]):
                ml[fi, g_idx] += 0.5 / 120.0
            mr[fi, g_idx] += 4.0 / 120.0
    sh_M_lhs.append(ml); sh_M_rhs.append(mr)
sh_M_lhs = np.vstack(sh_M_lhs); sh_M_rhs = np.vstack(sh_M_rhs)

# (c) Full N(v) + uniform (0.5 - d(v)) on M:
#     (0.5 - d(v))*(1 - d(v))*e(I, M) + (0.5 - d(v))^2*e(M) >= c*(1 - d(v))^2
#     Notice: e(I, M) = 0.5*E_{1,2}[ adj(1,2)*(adj(0,1)+adj(0,2)) ] (since TF, can't have both 0~1 and 0~2 if 1~2!)
#     e(M) = 0.5*E_{1,2}[ adj(1,2)*!0~1*!0~2 ]
#     1 - d(v) = E_3[!0~3];  0.5 - d(v) = E_3[0.5 - adj(0,3)]!
#     So for fixed root v = p[0], extra verts p[1], p[2] (for edge), p[3], p[4] (for factors 0.5-d and 1-d or 0.5-d):
#     Weighted by color of v (c[0]=0 or 1)!
sh_fullI_lhs = np.zeros((2, nG))
sh_fullI_rhs = np.zeros((2, nG))
for g_idx, (g, cols) in enumerate(gs5):
    for p in permutations(range(5), 5):
        rc = cols[p[0]]
        f1 = 0.5 - adj(g, p[0], p[3])
        f2_1md = 1.0 - adj(g, p[0], p[4])
        f2_half = 0.5 - adj(g, p[0], p[4])
        if adj(g, p[1], p[2]):
            if adj(g, p[0], p[1]) or adj(g, p[0], p[2]):
                sh_fullI_lhs[rc, g_idx] += 0.5 * f1 * f2_1md / 120.0
            else:
                sh_fullI_lhs[rc, g_idx] += 0.5 * f1 * f2_half / 120.0
        sh_fullI_rhs[rc, g_idx] += (1.0 - adj(g, p[0], p[3])) * f2_1md / 120.0

# (d) BRAND-NEW N_A(v) INSIDE A!!
#     For fixed v = p[0] (color 0 or 1):
#     Let indA(u) = 1 if cols[u]==0 else 0.
#     d_A(v) = E_u[ indA(u) * adj(v, u) ]
#     a - d_A(v) = E_u[ indA(u) * (1 - adj(v, u)) ]
#     0.5 - d_A(v) = E_u[ 0.5 - indA(u)*adj(v, u) ]
#     Edge in A: cols[1]==0, cols[2]==0, adj(1,2):
#       - in e(N_A(v), A\N_A(v)) iff adj(0,1) or adj(0,2)
#       - in e(A\N_A(v)) iff !adj(0,1) and !adj(0,2)
sh_NA_lhs = np.zeros((2, nG))
sh_NA_rhs = np.zeros((2, nG))
for g_idx, (g, cols) in enumerate(gs5):
    for p in permutations(range(5), 5):
        rc = cols[p[0]]
        iA3 = 1.0 if cols[p[3]] == 0 else 0.0
        iA4 = 1.0 if cols[p[4]] == 0 else 0.0
        f_half = 0.5 - iA3 * adj(g, p[0], p[3])
        f_am = iA4 * (1.0 - adj(g, p[0], p[4]))
        f_half4 = 0.5 - iA4 * adj(g, p[0], p[4])
        if cols[p[1]] == 0 and cols[p[2]] == 0 and adj(g, p[1], p[2]):
            if adj(g, p[0], p[1]) or adj(g, p[0], p[2]):
                sh_NA_lhs[rc, g_idx] += 0.5 * f_half * f_am / 120.0
            else:
                sh_NA_lhs[rc, g_idx] += 0.5 * f_half * f_half4 / 120.0
        sh_NA_rhs[rc, g_idx] += (iA3 * (1.0 - adj(g, p[0], p[3]))) * f_am / 120.0

# Also include d(v) <= 0.40 (for all v, weighted by rooted-3 flags? Even simple rooted-1/2/3):
v_d_cap = np.zeros((2, nG)) # E[ c=rc, (0.4 - d(v)) ] >= 0? Better: E[ c=rc, d(v)*(0.4 - d(v)) ] >= 0!
# Better: for EVERY rooted-4 flag F at v (color 0 or 1), E[ F(v) * (0.4 - d(v)) ] >= 0!
dcap_rows = []
for root_c in (0, 1):
    flags_v4 = gen_2col_rooted([0], [root_c], 1, 4)
    f4_to_i = {canon_2col_rooted(f[0], f[1], 4, 1): i for i, f in enumerate(flags_v4)}
    mat = np.zeros((len(flags_v4), nG))
    for g_idx, (g, cols) in enumerate(gs5):
        for p in permutations(range(5), 5):
            if cols[p[0]] != root_c: continue
            val = 0.40 - adj(g, p[0], p[4])
            ga = [0]*4; ca = [cols[p[a]] for a in range(4)]
            for a in range(4):
                for b in range(a+1, 4):
                    if adj(g, p[a], p[b]):
                        ga[a] |= (1 << b); ga[b] |= (1 << a)
            mat[f4_to_i[canon_2col_rooted(ga, ca, 4, 1)], g_idx] += val / 120.0
    dcap_rows.append(mat)
dcap_mat = np.vstack(dcap_rows)

# NOW SOLVE THE 2-COLORED MAX-CUT + SPARSE-HALF (*) SDP!!
def solve_2col_sdp(c_beta=0.02, obj="min_e", extra_cons_fn=None):
    y = cp.Variable(nG, nonneg=True)
    cons = [
        cp.sum(y) == 1,
        v_a @ y >= 0.50,
        loc_mat @ y >= 0,
        ncut_mat @ y >= 0,
        dcap_mat @ y >= 0,
        v_eA @ y >= 4.0 * c_beta * (v_a2 @ y),
        (sh_M_lhs - c_beta * sh_M_rhs) @ y >= 0,
        (sh_fullI_lhs - c_beta * sh_fullI_rhs) @ y >= 0,
        (sh_NA_lhs - c_beta * sh_NA_rhs) @ y >= 0,
        v_D2 @ y >= 0.0296, # Already proved in R2.H3.R1!
    ]
    for bname, t, m, flags, T in blocks:
        cons.append(sum(y[g] * T[g] for g in range(nG)) >> 0)
    if extra_cons_fn is not None:
        cons.extend(extra_cons_fn(y))
    if obj == "min_e":
        prob = cp.Problem(cp.Minimize(v_e @ y), cons)
    elif obj == "max_e":
        prob = cp.Problem(cp.Maximize(v_e @ y), cons)
    elif obj == "feas":
        prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False)
    return prob.status, prob.value, y.value

print("\nTesting c_beta = 0.0200 (Erdos #128 threshold) in 2-col N=5 Max-Cut + (*) SDP:")
for obj in ["min_e", "max_e"]:
    st, val, yv = solve_2col_sdp(c_beta=0.02, obj=obj)
    if yv is not None:
        print(f"  {obj:6s}: status={st:10s} e/n^2={v_e@yv:.6f}  a={v_a@yv:.4f}  eA={v_eA@yv:.5f}  eB={v_eB@yv:.5f}  D2={v_D2@yv:.5f}")
    else:
        print(f"  {obj:6s}: status={st}")

# Binary search GLOBAL MAX c_beta (WITHOUT D_2 >= 0.0296, pure unconditional bound on Erdos #128!!):
print("\nBinary search UNCONDITIONAL max beta in 2-col N=5 Max-Cut SDP (NO D2>=0.0296 assumption!):")
lo, hi = 0.020, 0.032
for _ in range(14):
    mid = 0.5 * (lo + hi)
    y = cp.Variable(nG, nonneg=True)
    cons = [
        cp.sum(y) == 1, v_a @ y >= 0.50,
        loc_mat @ y >= 0, ncut_mat @ y >= 0, dcap_mat @ y >= 0,
        v_eA @ y >= 4.0 * mid * (v_a2 @ y),
        (sh_M_lhs - mid * sh_M_rhs) @ y >= 0,
        (sh_fullI_lhs - mid * sh_fullI_rhs) @ y >= 0,
        (sh_NA_lhs - mid * sh_NA_rhs) @ y >= 0,
    ]
    for bname, t, m, flags, T in blocks:
        cons.append(sum(y[g] * T[g] for g in range(nG)) >> 0)
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False)
    if prob.status in ("optimal", "optimal_inaccurate"):
        lo = mid
    else:
        hi = mid
print(f"  UNCONDITIONAL N=5 2-col Max-Cut SDP max beta in [{lo:.6f}, {hi:.6f}] (compare Razborov 27/1024 = 0.026367, Sarid = 0.026200!)")
