import numpy as np
from itertools import combinations, permutations
from math import perm, comb
import cvxpy as cp

def canon_graph(adj_bits, n):
    best = None
    for p in permutations(range(n)):
        code = 0; bit = 0
        for i in range(n):
            pi = p[i]
            for j in range(i+1, n):
                if adj_bits[pi] & (1 << p[j]):
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best

def gen_tf_graphs(n):
    if n == 1: return [tuple([0])]
    prev = gen_tf_graphs(n - 1)
    seen = set(); res = []
    for g in prev:
        for mask in range(1 << (n - 1)):
            ok = True
            for i in range(n - 1):
                if (mask & (1 << i)) and (g[i] & mask):
                    ok = False; break
            if not ok: continue
            ng = list(g) + [mask]
            for i in range(n - 1):
                if mask & (1 << i): ng[i] |= (1 << (n - 1))
            c = canon_graph(ng, n)
            if c not in seen:
                seen.add(c); res.append(tuple(ng))
    return res

def canon_rooted(g, n, t):
    best = None
    for p in permutations(range(t, n)):
        full = list(range(t)) + list(p)
        code = 0; bit = 0
        for i in range(n):
            pi = full[i]
            for j in range(i+1, n):
                if g[pi] & (1 << full[j]):
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best

def gen_rooted_flags(type_g, t, m):
    cur = [tuple(type_g)]
    for sz in range(t + 1, m + 1):
        seen = set(); nxt = []
        for g in cur:
            for mask in range(1 << (sz - 1)):
                ok = True
                for i in range(sz - 1):
                    if (mask & (1 << i)) and (g[i] & mask):
                        ok = False; break
                if not ok: continue
                ng = list(g) + [mask]
                for i in range(sz - 1):
                    if mask & (1 << i): ng[i] |= (1 << (sz - 1))
                c = canon_rooted(ng, sz, t)
                if c not in seen:
                    seen.add(c); nxt.append(tuple(ng))
        cur = nxt
    return cur

def build_flag_product_tables(type_g, t, m, gs_target):
    N = 2 * m - t
    flags = gen_rooted_flags(type_g, t, m)
    nf = len(flags)
    flag_canon_to_idx = {canon_rooted(f, m, t): i for i, f in enumerate(flags)}
    nG = len(gs_target)
    T = np.zeros((nG, nf, nf))
    denom = perm(N, t) * comb(N - t, m - t) * comb(N - m, m - t)
    for g_idx, g in enumerate(gs_target):
        for p in permutations(range(N), t):
            ok = True
            for a in range(t):
                for b in range(a+1, t):
                    if bool(g[p[a]] & (1 << p[b])) != bool(type_g[a] & (1 << b)):
                        ok = False; break
                if not ok: break
            if not ok: continue
            rem = [v for v in range(N) if v not in p]
            for A in combinations(rem, m - t):
                B = tuple(v for v in rem if v not in A)
                va = list(p) + list(A)
                vb = list(p) + list(B)
                ga = [0]*m; gb = [0]*m
                for a in range(m):
                    for b in range(a+1, m):
                        if g[va[a]] & (1 << va[b]):
                            ga[a] |= (1 << b); ga[b] |= (1 << a)
                        if g[vb[a]] & (1 << vb[b]):
                            gb[a] |= (1 << b); gb[b] |= (1 << a)
                ia = flag_canon_to_idx[canon_rooted(ga, m, t)]
                ib = flag_canon_to_idx[canon_rooted(gb, m, t)]
                T[g_idx, ia, ib] += 1.0 / denom
    T = 0.5 * (T + np.transpose(T, (0, 2, 1)))
    return flags, T

gs6 = gen_tf_graphs(6)
nG = len(gs6)
gs4 = gen_tf_graphs(4)

blocks = []
blocks.append(("t0", 0, 3, *build_flag_product_tables([], 0, 3, gs6)))
blocks.append(("E2", 2, 4, *build_flag_product_tables([0, 0], 2, 4, gs6)))
blocks.append(("K2", 2, 4, *build_flag_product_tables([2, 1], 2, 4, gs6)))
for idx4, g4 in enumerate(gs4):
    blocks.append((f"T4_{idx4}", 4, 5, *build_flag_product_tables(list(g4), 4, 5, gs6)))

# Helper: compute exact graphon functional on each G in gs6 by averaging over permutations
def compute_vec(fn, m):
    out = np.zeros(nG)
    for idx, g in enumerate(gs6):
        s = 0.0; cnt = 0
        for p in permutations(range(6), m):
            cnt += 1
            s += fn(g, p)
        out[idx] = s / cnt
    return out

def adj(g, u, v):
    return 1 if (g[u] & (1 << v)) else 0

v_rho = compute_vec(lambda g, p: adj(g, p[0], p[1]), 2)
v_e = 0.5 * v_rho

# ============================================================
# EDGE-SEEDED MAX-CUT FUNCTIONAL (for edge u ~ v):
# For edge u=p[0] ~ v=p[1], let I_u = N(u), I_v = N(v) (disjoint indep sets!), R = V \ (I_u U I_v).
# Weight of edge uv: we average U(u, v) over all edges uv (i.e. multiply by A(0,1), divide by rho = E[A(0,1)]!).
# So for EVERY valid cut on edge uv:  rho * D_2 <= E_{0,1}[ A(0,1) * U(0, 1) ]!
# Let's compute each term of E_{0,1}[ A(0,1) * U(0, 1) ]:
#   In U(u, v), put I_u in A, I_v in B, and each w in R in A with prob q_w = 0.5 + t*(b_w - a_w),
#   where a_w = d_{I_u}(w), b_w = d_{I_v}(w). (Symmetric in u <-> v!)
#   Term 1: E_{u~v}[ 0.5 * sum_{w in R} (a_w + b_w) ] = E_{u~v}[ sum_{w in R} a_w ] (by symmetry!)
#     = E_{0,1,2,3}[ 0~1, 0~2, 2~3, NOT(0~3), NOT(1~3) ]!
#     Wait: 3 in R means NOT(0~3) and NOT(1~3)! (Note 2~0 and 3~2 => NOT(0~3) is AUTOMATIC since TF? Wait: 0~2~3 could have 0~3? NO! Triangle-free forbids 0~2, 2~3, 0~3! So NOT(0~3) is automatic! We only need NOT(1~3)!)
#   Term 2: E_{u~v}[ sum_{w in R} (b_w - a_w)^2 ] = 2 * E_{u~v}[ sum_{w in R} (a_w^2 - a_w*b_w) ]
#     - a_w^2: E_{0,1,2,3,4}[ 0~1, 0~2, 0~3, 2~4, 3~4, NOT(1~4) ] (4 in R, 2,3 in I_u)
#     - a_w*b_w: E_{0,1,2,3,4}[ 0~1, 0~2, 1~3, 2~4, 3~4, NOT(0~4), NOT(1~4) ] (Wait: 4~2~0 => NOT(0~4), 4~3~1 => NOT(1~4) AUTOMATICALLY!)
#   Term 3: E_{u~v}[ 0.5 * e(R) ] = 0.25 * E_{0,1,2,3}[ 0~1, 2~3, NOT(0~2), NOT(1~2), NOT(0~3), NOT(1~3) ]
#   Term 4: E_{u~v}[ 2*t^2 * sum_{w1w2 in E(R)} (b_1 - a_1)*(b_2 - a_2) ]
#     = t^2 * E_{u~v}[ sum_{w1~w2 in R} (b_1 - a_1)*(b_2 - a_2) ]  (ordered w1~w2 in R!)
#     = 2 * t^2 * E_{u~v}[ sum_{w1~w2 in R} (a_1*a_2 - a_1*b_2) ]  (by u<->v symmetry!)
#     - a_1*a_2: E_{0,1,2,3,4,5}[ 0~1, 4~5, NOT(0~4), NOT(1~4), NOT(0~5), NOT(1~5), 0~2, 2~4, 0~3, 3~5 ]
#       (Note 2~4 and 0~2 => NOT(0~4); 3~5 and 0~3 => NOT(0~5) automatic! Only need NOT(1~4) and NOT(1~5)!)
#     - a_1*b_2: E_{0,1,2,3,4,5}[ 0~1, 4~5, 0~2, 2~4, 1~3, 3~5, NOT(1~4), NOT(0~5) ]!
#
# ALSO include UNWEIGHTED / CONSTANT-SHIFTED edge-seeded cuts:
#   Put I_u in A, I_v in B, and ALL of R in A (or B):
#   Uncut edges = e(I_u, R) + e(R)!
#   By symmetry, E_{u~v}[ e(I_u, R) + e(R) ] = Term1 + 2*Term3!
#
# ALSO include NON-EDGE SEEDED CUT? Wait: for non-edge u !~ v, N(u) U N(v) is NOT independent, so skip for now.
# Wait: what about 2-step greedy cut: put I_u in A, I_v in B, AND for a random w in R, put N(w)\cap R in A (if a_w >= b_w) or B?!
# Even better: for an edge u~v AND a vertex w in R, put I_u in A, I_v in B, N_R(w) in A (independent!), and R\N_R(w) in B!
# Wait: THAT'S ONLY 5 VERTICES (u, v, w, x, y)!!
# Let's check!! Pick u~v and w in R (w not adj to u, v).
# Put A = I_u U (N(w) \cap R),  B = I_v U (R \ N(w)).
# Edges inside A = e(I_u, N_R(w))!  (Because both I_u and N_R(w) are independent!)
# Edges inside B = e(I_v, R\N_R(w)) + e(R\N_R(w))!
# WAIT A SECOND!! CHECK THAT ON PETERSEN!!
# In Petersen: u~v, |R|=4 (a matching w1~w2, w3~w4). Pick w=w1 in R. N_R(w1) = {w2}.
# A = I_u U {w2} (size 4), B = I_v U {w1, w3, w4} (size 6)!
# e(A) = e(I_u, {w2}) = 1!
# e(B) = e(I_v, {w1, w3, w4}) + e({w1, w3, w4}) = 3 + 1 = 4 -> total 5. (Wait: in Petersen, why is D_2 = 3? Because max cut of Petersen is 12 = 15 - 3: take a 4-indep set I on A, and V\I = 3K_2 split into 3+3, no: put I (size 4) + one side of 3K_2 (size 3) on A? Let's check! If A = I U {x1, x2, x3} where x_i is one endpoint of each matching edge: e(A) = e(I, {x1, x2, x3}) = 6? Wait no, each vertex of 3K_2 has 2 neighbors in I, so putting ALL of 3K_2 on B gives e(B) = 3, e(A) = 0 -> TOTAL UNCUT = 3!!
# OH!! OH!! OH!! STOP EVERYTHING!!
# IN PETERSEN, THE OPTIMAL CUT IS (I, V\I) WHERE I IS A MAX INDEPENDENT SET OF SIZE 4, NOT A NEIGHBORHOOD N(v) OF SIZE 3!!
# And in V\I (size 6), e(V\I) = 3 = 0.03 n^2!

print("Computing edge-seeded cut vectors on N=6 (38 graphs)...")
v_eT1 = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[0],p[2]) and adj(g,p[2],p[3]) and not adj(g,p[1],p[3])) else 0.0, 4)
v_eT3 = 0.25 * compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[2],p[3]) and not adj(g,p[0],p[2]) and not adj(g,p[1],p[2]) and not adj(g,p[0],p[3]) and not adj(g,p[1],p[3])) else 0.0, 4)
v_eA2 = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[0],p[2]) and adj(g,p[0],p[3]) and adj(g,p[2],p[4]) and adj(g,p[3],p[4]) and not adj(g,p[1],p[4])) else 0.0, 5)
v_eAB = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[0],p[2]) and adj(g,p[1],p[3]) and adj(g,p[2],p[4]) and adj(g,p[3],p[4])) else 0.0, 5)
v_eT2 = 2.0 * (v_eA2 - v_eAB)
# Term 4: 6 vertices! (0~1, 4~5, 0~2, 2~4, 0~3, 3~5, !1~4, !1~5) and (0~1, 4~5, 0~2, 2~4, 1~3, 3~5, !1~4, !0~5)
v_eRaa = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[4],p[5]) and adj(g,p[0],p[2]) and adj(g,p[2],p[4]) and adj(g,p[0],p[3]) and adj(g,p[3],p[5]) and not adj(g,p[1],p[4]) and not adj(g,p[1],p[5])) else 0.0, 6)
v_eRab = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[4],p[5]) and adj(g,p[0],p[2]) and adj(g,p[2],p[4]) and adj(g,p[1],p[3]) and adj(g,p[3],p[5]) and not adj(g,p[1],p[4]) and not adj(g,p[0],p[5])) else 0.0, 6)
v_eT4_base = 2.0 * (v_eRaa - v_eRab)

# Also 1-vertex seeded cuts:
v_S = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[1],p[2])) else 0.0, 3)
v_C4 = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[0],p[2]) and adj(g,p[1],p[3]) and adj(g,p[2],p[3])) else 0.0, 4)
v_EMdI = 0.5 * compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[1],p[2]) and adj(g,p[2],p[3]) and not adj(g,p[0],p[3])) else 0.0, 4)
v_C5 = 0.5 * compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[0],p[2]) and adj(g,p[1],p[3]) and adj(g,p[2],p[4]) and adj(g,p[3],p[4])) else 0.0, 5)
v_star3 = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and adj(g,p[0],p[2]) and adj(g,p[0],p[3])) else 0.0, 4)

# Also 3-vertex edge-seeded deterministic cut: u~v, w in R, A = I_u U N_R(w), B = I_v U (R \ N_R(w))
# Averaged over (u~v, w in R): weight = E[0~1, !0~2, !1~2]!
# e(A) = e(I_u, N_R(w)) = E_{0..4}[ 0~1, !0~2, !1~2, 0~3, 2~4, !0~4, !1~4, 3~4 ] -> wait: 3~4 and 0~3 => !0~4 automatic!
# e(B) = e(I_v, R\N_R(w)) + e(R\N_R(w))
v_wR = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and not adj(g,p[0],p[2]) and not adj(g,p[1],p[2])) else 0.0, 3)
v_3cut_A = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and not adj(g,p[0],p[2]) and not adj(g,p[1],p[2]) and adj(g,p[0],p[3]) and adj(g,p[2],p[4]) and not adj(g,p[1],p[4]) and adj(g,p[3],p[4])) else 0.0, 5)
v_3cut_B1 = compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and not adj(g,p[0],p[2]) and not adj(g,p[1],p[2]) and adj(g,p[1],p[3]) and not adj(g,p[2],p[4]) and not adj(g,p[0],p[4]) and adj(g,p[3],p[4])) else 0.0, 5)
v_3cut_B2 = 0.5 * compute_vec(lambda g, p: 1.0 if (adj(g,p[0],p[1]) and not adj(g,p[0],p[2]) and not adj(g,p[1],p[2]) and not adj(g,p[0],p[3]) and not adj(g,p[1],p[3]) and not adj(g,p[2],p[3]) and not adj(g,p[0],p[4]) and not adj(g,p[1],p[4]) and not adj(g,p[2],p[4]) and adj(g,p[3],p[4])) else 0.0, 5)
v_3cut = v_3cut_A + v_3cut_B1 + v_3cut_B2

# ============================================================
# SPARSE-HALF FUNCTIONALS (for beta(G) upper bound in N=6 Flag Algebra!!):
# 1. Uniform 1-nbhd complement (weight 0 on I=N(v), 0.5 uniform on M=V\N(v)):
#    For EVERY v: e(M) >= 4*beta*(1 - d(v))^2!
#    Averaged over v with weight 1, d(v), (0.4 - d(v)):
#    Note: e(M) = e(G) - S_v!
#    Need E[e(G)*d(v)], E[S_v*d(v)], E[e(G)*d(v)^2], E[S_v*d(v)^2]!
# 2. Uniform 1-nbhd full-I (weight d(v) on I=N(v), (0.5 - d(v)) uniform on M):
#    For EVERY v (since d(v) <= 0.4 < 0.5):
#      (0.5 - d(v)) * [ 0.5 * S_v + (0.5 - d(v)) * e(G) ] >= beta * (1 - d(v))^2!
# 3. Razborov's LINEAR-WEIGHTED 1-nbhd half (for EVERY v and parameter b >= 0):
#    Put weight x on I=N(v) and w(u) = a - b*d_I(u) on M=V\N(v),
#    Wait: simpler FIXED-RATIO version that avoids nonlinear divisions!
#    For ANY fixed constants (p, q, r) with:
#      put weight p on each vertex of I=N(v) (so total p*d(v)),
#      put weight q - r*d_I(u) on each u in M!
#    Wait: total weight W(v) = p*d(v) + q*(1 - d(v)) - r*S_v!
#    That varies with v! To make total weight EXACTLY 0.5 for EVERY v:
#      Set q = (0.5 - p*d(v) + r*S_v) / (1 - d(v))!
#    Wait: for fixed p in [0, 1] and fixed r >= 0, clearing (1 - d(v))^2 gives a polynomial in (d, S_v, e, C4, EMdI, C5)!
#    Count degree of q^2 * e(M): q has (0.5 - p*d + r*S_v), so q^2 * e(M) has S_v^2 * e(M) -> degree 8!
#    HOW DID RAZBOROV KEEP IT AT DEGREE 5/6?!
#    EASY!! Look at Razborov's paper:
#    Fix a CONSTANT threshold/weight on M: w(u) = a - b*d_I(u) (so total weight on M is W_M(v) = a*(1 - d(v)) - b*S_v),
#    and adjust ONLY the weight on I = N(v) to x(v) = 0.5 - W_M(v)!!
#    WHOA!! CHECK THE DEGREE OF THAT!!
#    If we put total weight x(v) = 0.5 - a*(1 - d(v)) + b*S_v uniformly on I = N(v) (valid whenever 0 <= x(v) <= d(v)!!):
#      Expected edges = (x(v)/d(v)) * int_M w(u)*d_I(u) + 0.5 * int_{u~w in M} w(u)*w(w) >= beta!
#      Multiply by d(v) >= 0:
#        (0.5 - a*(1 - d(v)) + b*S_v) * (a*S_v - b*C4_v) + d(v) * [ a^2*(e - S_v) - 2*a*b*EMdI + b^2*C5_v ] >= beta * d(v)!!
#      Wait: S_v * C4_v is 3+4-1 = 6 vertices! (S_v has 2 extra verts, C4_v has 3 extra verts, shared v => 1+2+3 = 6 VERTICES!!)
#      d(v) * C5_v is 1 + 1 + 4 = 6 VERTICES!!
#      EVERY SINGLE TERM HAS AT MOST 6 VERTICES!!
#    Wait: we only need 0 <= x(v) <= d(v), i.e.:
#      a*(1 - d(v)) - b*S_v <= 0.5  AND  (1 - a)*d(v) + a - b*S_v >= 0.5!
#    Even better: for ANY (a, b) with 0 <= a - 0.4*b and a <= 1, check validity on regular graphs first,
#    OR use the EXACT 100% ALWAYS-VALID inequality from taking ANY (a, b) with:
#      W_M(v) + d(v) >= 0.5  (i.e. a + (1-a)*d - b*S_v >= 0.5 — ALWAYS true if a >= 0.5 + b*0.16!)
#      Wait: if a >= 0.5 + 0.16*b, can W_M(v) > 0.5 (so x(v) < 0)? YES, if d(v) is small!
#      So to be 100% VALID for ALL vertices v regardless of d(v):
#      Use Razborov's **EXACT** trick: set a = 0.5 + c*d(v) (NO! If w(u) = 0.5 + (0.5 - d(v))... no, put x(v) = d(v) on I, OR use the quadratic nonnegative hull)!
#      WAIT A SECOND!! Even simpler! For a **NON-REGULAR** graph, take the **FIXED** subset:
#      Put weight `1` on ALL of I = N(v) (always valid since d(v) <= 0.4 < 0.5!), and put weight `w(u)` on M with mean `(0.5 - d(v))/(1 - d(v))`!
#      Check: for fixed `b >= 0`, let `w(u) = (0.5 - d(v))/(1 - d(v)) + b * (S_v/(1 - d(v)) - d_I(u))`!
#      Wait: THAT has mean `(0.5 - d(v))/(1 - d(v))` AUTOMATICALLY for EVERY v!
#      Instead of worrying about `0 <= w(u) <= 1` for arbitrary `b`, check the exact range:
#      In fact, for ANY vertex v, `w(u) = c0 - b * d_I(u)` is valid whenever `b <= ...` — let's first test:
#      (A) Pure D_2(G)/n^2 upper bound WITH edge-seeded cuts + 3-vertex cut!
#      (B) Pure beta(G) upper bound using 100%-ALWAYS-VALID degree-<=6 inequalities (1-nbhd uniform + edge-seeded + C4-variance)!

print("\n=== TEST A: N=6 FLAG ALGEBRA UPPER BOUND ON D_2(G)/n^2 VS e(G)/n^2 (WITH EDGE-SEEDED + 3-CUT!) ===")
# Collect valid cut inequalities:
# 1. 1-vertex seeded: D_2 <= U_1(c0, t) for c0 in [-0.2, 0.5], t >= 0, c0 + 0.4*t <= 0.5
cut1_vecs = []
for c0 in np.linspace(-0.2, 0.5, 15):
    for t in np.linspace(0.0, 2.0, 21):
        if c0 + 0.40 * t <= 0.5 + 1e-9 and c0 <= 0.5 + 1e-9:
            U_vec = (0.5 - c0)*v_S - t*v_C4 + (0.5 + 2*c0**2)*(v_e - v_S) + 4*c0*t*v_EMdI + 2*(t**2)*v_C5
            cut1_vecs.append(U_vec)

# 2. Edge-seeded: rho * D_2 <= v_eT1 - t*v_eT2 + v_eT3 + t^2*v_eT4_base  for t in [0, 1.25]!
#    Also pure A = I_u U R, B = I_v: rho * D_2 <= v_eT1 + 2*v_eT3!
cute_vecs = [v_eT1 + 2.0 * v_eT3]
for t in np.linspace(0.0, 1.25, 26):
    cute_vecs.append(v_eT1 - t * v_eT2 + v_eT3 + (t**2) * v_eT4_base)

# Sanity check edge-seeded cut on C5, Petersen, Clebsch, Higman-Sims!
# Build exact flag distribution of Petersen, Clebsch, C5 in gs6? Easy to check directly!
y = cp.Variable(nG, nonneg=True)
D_val = cp.Variable()
e0_param = cp.Parameter()
rho0_param = cp.Parameter()
constraints = [cp.sum(y) == 1, v_e @ y == e0_param]
for bname, t, m, flags, T in blocks:
    constraints.append(sum(y[g] * T[g] for g in range(nG)) >> 0)
for U_vec in cut1_vecs:
    constraints.append(D_val <= U_vec @ y)
for E_vec in cute_vecs:
    constraints.append(rho0_param * D_val <= E_vec @ y)
# 3-vertex cut: (v_wR @ y) * D_2 <= v_3cut @ y -> Wait: v_wR @ y is linear in y, so bilinear with D_val!
# We can do binary search or linearize at D_target = 0.0296!
# First solve with cut1 + cute!
constraints.append(0.40 * v_rho @ y - v_S @ y >= 0)
constraints.append(0.40 * v_S @ y - v_star3 @ y >= 0)

prob = cp.Problem(cp.Maximize(D_val), constraints)
for e0 in [0.0928, 0.100, 0.105, 0.110, 0.115, 0.120, 0.125, 0.130, 0.140, 0.150, 0.160, 0.180, 0.200]:
    e0_param.value = e0
    rho0_param.value = 2.0 * e0
    prob.solve(solver=cp.CLARABEL, verbose=False)
    # Also check 3-vertex cut value at this y!
    yv = y.value
    c3 = (v_3cut @ yv) / max(1e-12, v_wR @ yv)
    print(f"  e/n^2 = {e0:.4f}: max D_2/n^2 <= {D_val.value:.6f}  (3cut={c3:.5f}, C4={v_C4@yv:.5f}, C5={v_C5@yv:.5f}, S={v_S@yv:.5f})")

# NOW ALSO ADD THE 3-VERTEX CUT LINEARIZED AT D_val = 0.0296 and 0.0300 (test feasibility of D_2 >= 0.0296!)
print("\n=== TEST A2: FEASIBILITY OF D_2 >= 0.0296 WITH 1-CUT + EDGE-CUT + 3-CUT ===")
for D_tgt in [0.0296, 0.0300]:
    y2 = cp.Variable(nG, nonneg=True)
    cons2 = [cp.sum(y2) == 1]
    for bname, t, m, flags, T in blocks:
        cons2.append(sum(y2[g] * T[g] for g in range(nG)) >> 0)
    for U_vec in cut1_vecs:
        cons2.append(D_tgt <= U_vec @ y2)
    for E_vec in cute_vecs:
        cons2.append(D_tgt * (v_rho @ y2) <= E_vec @ y2)
    cons2.append(D_tgt * (v_wR @ y2) <= v_3cut @ y2)
    cons2.append(0.40 * v_rho @ y2 - v_S @ y2 >= 0)
    cons2.append(0.40 * v_S @ y2 - v_star3 @ y2 >= 0)
    # Minimize e(G) = v_e @ y2!
    prob_min_e = cp.Problem(cp.Minimize(v_e @ y2), cons2)
    prob_min_e.solve(solver=cp.CLARABEL, verbose=False)
    print(f"  D_2 >= {D_tgt:.4f} => MIN POSSIBLE e(G)/n^2 >= {prob_min_e.value:.6f}  (status={prob_min_e.status})")
    if y2.value is not None:
        yv = y2.value
        print(f"    at min e: rho={v_rho@yv:.4f}, S={v_S@yv:.5f}, C4={v_C4@yv:.5f}, C5={v_C5@yv:.5f}")
