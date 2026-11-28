import numpy as np
from itertools import combinations, permutations
import cvxpy as cp

# ============================================================
# PART 1: Can we prove F(N) > N / (50*(n-N)) on [n/2, 3n/5] and D_2 > 3/100?
# ============================================================
print("=== PART 1: EXACT HYPERBOLA F_hyp(x) = x / (50*(1-x)) ON [0.5, 0.6] ===")
# Wait: earlier in solve_bellman, why did F*(0.6) give 0.029966 instead of 0.030000?
# Let's check phi_M(d) for F_hyp(x) = 0.02 * x / (1 - x) at x = 0.60, M = 0.0300!
x = 0.60
u = 0.10
M = 0.0300
dbar = 2 * M / x # = 0.10 = u!
ds = np.linspace(0, 0.40, 401)
phi = np.zeros_like(ds)
for i, d in enumerate(ds):
    if d == 0:
        phi[i] = 0.0
    elif d <= u:
        F_xd = 0.02 * (x - d) / (1.0 - (x - d))
        phi[i] = M - F_xd - d**2
    else:
        phi[i] = ((M - 0.02) / u) * d - d**2

print(f"At x=0.60, M=0.03, dbar={dbar:.4f}, u={u:.4f}:")
# Check slope at d=u:
# Left deriv of phi at d=u: d/dd [M - 0.02*(x-d)/(1-x+d) - d^2] = 0.02/(1-x+d)^2 - 2d = 0.02/0.25 - 0.2 = 0.08 - 0.2 = -0.12
# Right deriv of phi at d=u: (M-0.02)/u - 2d = 0.10 - 0.20 = -0.10!
# Value at d=u: phi(u) = 0.03 - 0.02 - 0.01 = 0.00!
# Check max of phi(d) - lam*(d - dbar) for lam = -0.10 and lam = -0.11 and lam = -0.12:
for lam in [-0.10, -0.105, -0.11, -0.12]:
    excess = phi - lam * (ds - dbar)
    idx = np.argmax(excess)
    print(f"  lam={lam:.3f}: max excess = {excess[idx]:.8f} at d={ds[idx]:.4f}")

# Check WHY phi(d) > lam*(d - dbar) for d in (0, 0.10):
# At d=0: phi(0)=0, -lam*(-0.10) = 0.10*lam < 0! Wait: phi(0) - lam*(0 - 0.1) = +0.1*lam < 0!
# Wait why was excess positive?! Let's print phi(d) for d in [0, 0.15]!
for d in [0.0, 0.01, 0.02, 0.05, 0.08, 0.09, 0.10, 0.11, 0.15, 0.20]:
    if d == 0: val = 0.0
    elif d <= u: val = M - 0.02*(x-d)/(1-x+d) - d**2
    else: val = ((M-0.02)/u)*d - d**2
    print(f"  d={d:.2f}: phi(d)={val:.6f}, phi(d)/(d-0.1)={(val/(d-0.1)) if abs(d-0.1)>1e-9 else 0:.6f}")

# ============================================================
# PART 2: UNCOLORED TRIANGLE-FREE FLAG ALGEBRAS AT N = 5 AND N = 6!
# ============================================================
print("\n=== PART 2: GENERATING ALL UNCOLORED TRIANGLE-FREE GRAPHS ON N=5, 6 ===")

def canon_graph(adj_bits, n):
    # Canonical tuple of upper-triangular bits under all n! permutations (fast for n<=6)
    best = None
    for p in permutations(range(n)):
        # map edge (i,j) -> (p[i], p[j])
        code = 0
        bit = 0
        for i in range(n):
            pi = p[i]
            for j in range(i+1, n):
                pj = p[j]
                if adj_bits[pi] & (1 << pj):
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best

def gen_tf_graphs(n):
    # Recursive generation adding one vertex at a time (adjacent to independent set!)
    if n == 1:
        return [tuple([0])]
    prev = gen_tf_graphs(n - 1)
    seen = set()
    res = []
    for g in prev:
        # find all independent sets of g (of size 0..n-1)
        for mask in range(1 << (n - 1)):
            # check mask is independent
            ok = True
            for i in range(n - 1):
                if (mask & (1 << i)) and (g[i] & mask):
                    ok = False
                    break
            if not ok:
                continue
            new_g = list(g) + [mask]
            for i in range(n - 1):
                if mask & (1 << i):
                    new_g[i] |= (1 << (n - 1))
            c = canon_graph(new_g, n)
            if c not in seen:
                seen.add(c)
                res.append(tuple(new_g))
    return res

for n in [3, 4, 5, 6]:
    gs = gen_tf_graphs(n)
    print(f"  N={n}: {len(gs)} uncolored triangle-free graphs")

# Let's build the N=6 uncolored triangle-free Flag Algebra SDP!
# Types:
#   sigma = 0 (empty): flags of size 3 (3 TF graphs!) -> product has size 6!
#   sigma = K_1 (1 vertex): flags of size 3? No, 3+3-1=5, wait: 3+3-1=5 <= 6, OR size 4? 4+4-1=7 > 6.
#   sigma = K_2 (edge, 2 vertices): flags of size 4 (4+4-2=6!) -> HUGE power!
#   sigma = E_2 (non-edge, 2 vertices): flags of size 4 (4+4-2=6!) -> HUGE power!
#   sigma = E_4 / P_3 / C_4? Wait: 4-vertex types with size 5 flags: 5+5-4 = 6!
#   All types of size 0, 2, 4 give exact size-6 flag products:
#     t=0: flag size 3 (3+3-0=6)
#     t=2 (K_2, E_2): flag size 4 (4+4-2=6)
#     t=4 (all 7 TF graphs on 4 vertices!): flag size 5 (5+5-4=6)!
# Let's build ALL of those blocks! (Only 38 graphs at N=6, tiny matrices!)

gs6 = gen_tf_graphs(6)
nG = len(gs6)
canon6_to_idx = {canon_graph(g, 6): idx for idx, g in enumerate(gs6)}

def edge_count(g):
    return sum(x.bit_count() for x in g) // 2

def deg_seq(g):
    return tuple(sorted([x.bit_count() for x in g]))

# Compute subgraph density of H (on m vertices) in each G in gs6
def sub_density(g, sub_fn, m):
    # fraction of ordered m-tuples (or unordered m-subsets) satisfying sub_fn
    n = len(g)
    cnt = 0
    tot = 0
    for comb in combinations(range(n), m):
        tot += 1
        # induce
        h = [0]*m
        for a in range(m):
            for b in range(a+1, m):
                if g[comb[a]] & (1 << comb[b]):
                    h[a] |= (1 << b)
                    h[b] |= (1 << a)
        if sub_fn(h):
            cnt += 1
    return cnt / tot

# Helper: rooted canonicalization (first t vertices fixed!)
def canon_rooted(g, n, t):
    best = None
    for p in permutations(range(t, n)):
        full = list(range(t)) + list(p)
        code = 0
        bit = 0
        for i in range(n):
            pi = full[i]
            for j in range(i+1, n):
                pj = full[j]
                if g[pi] & (1 << pj):
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best

def gen_rooted_flags(type_g, t, m):
    # Generate all non-isomorphic TF extensions of type_g (size t) to size m
    cur = [tuple(type_g)]
    for sz in range(t + 1, m + 1):
        seen = set()
        nxt = []
        for g in cur:
            for mask in range(1 << (sz - 1)):
                ok = True
                for i in range(sz - 1):
                    if (mask & (1 << i)) and (g[i] & mask):
                        ok = False
                        break
                if not ok: continue
                ng = list(g) + [mask]
                for i in range(sz - 1):
                    if mask & (1 << i):
                        ng[i] |= (1 << (sz - 1))
                c = canon_rooted(ng, sz, t)
                if c not in seen:
                    seen.add(c)
                    nxt.append(tuple(ng))
        cur = nxt
    return cur

def build_flag_product_tables(type_g, t, m, gs_target, canon_target_to_idx):
    # Target size N = 2*m - t
    N = 2 * m - t
    flags = gen_rooted_flags(type_g, t, m)
    nf = len(flags)
    flag_canon_to_idx = {canon_rooted(f, m, t): i for i, f in enumerate(flags)}
    # For each G in gs_target, compute average over injective maps phi: [t] -> [N] preserving type_g
    # and disjoint (m-t)-subsets A, B of [N]\im(phi), of indicator(F_i, F_j)!
    # Output: tensor T of shape (nG, nf, nf) where T[g_idx, i, j] = [[F_i * F_j]]_G (symmetric)
    nG = len(gs_target)
    T = np.zeros((nG, nf, nf))
    for g_idx, g in enumerate(gs_target):
        # Find all ordered t-tuples inducing type_g
        # Wait: exact normalizing denominator is N!/(N-t)! * C(N-t, m-t) * C(N-m, m-t)
        # No! In Razborov's averaging operator [[F_i * F_j]]_G, we average over ALL ordered t-tuples
        # (including those that don't induce type_g, where the product is 0!).
        # Wait: that just multiplies the whole matrix by a constant > 0 (since only PSD matters!).
        # Actually to match exact flag algebra products [[F_i * F_j]]_G:
        # denom = perm(N, t) * comb(N-t, m-t) * comb(N-m, m-t)
        from math import perm, comb
        denom = perm(N, t) * comb(N - t, m - t) * comb(N - m, m - t)
        for p in permutations(range(N), t):
            # check p induces type_g
            ok = True
            for a in range(t):
                for b in range(a+1, t):
                    has_e = bool(g[p[a]] & (1 << p[b]))
                    want_e = bool(type_g[a] & (1 << b))
                    if has_e != want_e:
                        ok = False; break
                if not ok: break
            if not ok: continue
            rem = [v for v in range(N) if v not in p]
            # iterate over all splits of rem into A (size m-t) and B (size m-t)
            for A in combinations(rem, m - t):
                B = tuple(v for v in rem if v not in A)
                # Build rooted graphs on p + A and p + B
                va = list(p) + list(A)
                vb = list(p) + list(B)
                ga = [0]*m
                for a in range(m):
                    for b in range(a+1, m):
                        if g[va[a]] & (1 << va[b]):
                            ga[a] |= (1 << b); ga[b] |= (1 << a)
                gb = [0]*m
                for a in range(m):
                    for b in range(a+1, m):
                        if g[vb[a]] & (1 << vb[b]):
                            gb[a] |= (1 << b); gb[b] |= (1 << a)
                ia = flag_canon_to_idx[canon_rooted(ga, m, t)]
                ib = flag_canon_to_idx[canon_rooted(gb, m, t)]
                T[g_idx, ia, ib] += 1.0 / denom
    # Symmetrize
    T = 0.5 * (T + np.transpose(T, (0, 2, 1)))
    return flags, T

print("Building N=6 flag algebra multiplication tables...")
blocks = []
# t=0, m=3
blocks.append(("t0", 0, 3, *build_flag_product_tables([0]*0, 0, 3, gs6, canon6_to_idx)))
# t=2, m=4 (E2 and K2)
blocks.append(("E2", 2, 4, *build_flag_product_tables([0, 0], 2, 4, gs6, canon6_to_idx)))
blocks.append(("K2", 2, 4, *build_flag_product_tables([2, 1], 2, 4, gs6, canon6_to_idx)))
# t=4, m=5 (all 7 TF graphs on 4 vertices!)
gs4 = gen_tf_graphs(4)
for idx4, g4 in enumerate(gs4):
    blocks.append((f"T4_{idx4}", 4, 5, *build_flag_product_tables(list(g4), 4, 5, gs6, canon6_to_idx)))

print("Block sizes:", [(b[0], len(b[3])) for b in blocks])

# Compute basic graph densities on gs6:
# 1. Edge density rho = 2*e/n^2 (density of K_2)
rho_vec = np.array([edge_count(g) / 15.0 for g in gs6])
# 2. P_3 density (v has 2 neighbors): P(v ~ u1, v ~ u2) averaged over ordered (v, u1, u2)
#    Wait: in a graphon, E[d(v)^2] = (1/n^3) sum_{v, u1, u2} A[v,u1]*A[v,u2] -> for N=6, fraction of ordered triples (v, u1, u2) with v~u1, v~u2!
def hom_density(g, edges_h, m):
    # injective homomorphism density from m-vertex pattern edges_h into g (size 6)
    cnt = 0
    tot = 0
    for p in permutations(range(6), m):
        tot += 1
        if all(g[p[a]] & (1 << p[b]) for a, b in edges_h):
            cnt += 1
    return cnt / tot

# Basic graphon moments:
# e_val = 0.5 * rho
# d2 = E[d(v)^2] = hom(v~1, v~2)
# d3 = E[d(v)^3] = hom(v~1, v~2, v~3)
# s_v = E[d(v) * S_v]? Wait: S_v = sum_{u~v} d(u) => E[S_v] = E[d(v)^2]!
# E[d(v) * S_v] = hom(0~1, 0~2, 1~3) -> 4-vertex path + cherry!
# C4_hom = E[codeg(v, u)^2] = hom(0~2, 0~3, 1~2, 1~3) (4-cycle!)
d2_vec = np.array([hom_density(g, [(0,1),(0,2)], 3) for g in gs6])
c4_vec = np.array([hom_density(g, [(0,2),(0,3),(1,2),(1,3)], 4) for g in gs6])
p4_vec = np.array([hom_density(g, [(0,1),(1,2),(2,3)], 4) for g in gs6])
star3_vec = np.array([hom_density(g, [(0,1),(0,2),(0,3)], 4) for g in gs6])

# ============================================================
# TEST A: Razborov's C4 lower bound vs rho (sanity check!)
# TEST B: Exact 1-nbhd + C4-variance (Razborov) bound on beta(rho)!
# Wait: recall Razborov's EXACT local sparse-half bound!
# For a vertex v with degree d = d(v), let I = N(v) (indep, size d), M = V\I (size 1-d).
# Wait: for ANY function f(u) in [0, 1] on M with integral_{M} f(u) = 0.5 - x (putting x in [0, d] on I):
# Take random subset: pick vertex in I with prob x/d, vertex u in M with prob f(u)!
# Even simpler: Razborov's LINEAR weighting on M:
#   f(u) = a - b * d_I(u)  (for u in M)!
# Better yet! In an N=6 flag algebra, we can enforce EVERY degree-<=6 polynomial inequality from
#   e(V') >= c  for all |V'| = 0.5!
# Let's test the EXACT degree-<=6 inequalities:
# (1) Single-nbhd uniform on M (for each vertex v, put all of N(v) + (0.5 - d(v)) uniform on M,
#     OR put 0 of N(v) + 0.5 uniform on M):
#     - Put 0 on N(v), 0.5 uniform on M=V\N(v):
#       e_exp = (0.5 / (1 - d(v)))^2 * e(M) >= c
#       <=> e(M) >= 4*c*(1 - d(v))^2!  (DEGREE 3!! EXACT!)
#       Wait: e(M) = e(G) - S_v!
#       So for EVERY vertex v:  e(G) - S_v >= 4*c*(1 - d(v))^2!
#       Wait: multiplying by any nonnegative function of v (or averaging over v!) gives:
#         E_v[ (e(G) - S_v - 4*c*(1-d(v))^2) * h(v) ] >= 0!
#       In particular, averaging over v (h=1):
#         0.5*rho - d2 >= 4*c*(1 - 2*rho + d2)
#     - Put ALL of N(v) (size d(v)), and (0.5 - d(v)) uniform on M:
#       e_exp = ((0.5 - d(v))/(1 - d(v))) * e(I, M) + ((0.5 - d(v))/(1 - d(v)))^2 * e(M) >= c!
#       Wait: e(I, M) = S_v, e(M) = e(G) - S_v!
#       Multiply by (1 - d(v))^2:
#         (0.5 - d(v))*(1 - d(v))*S_v + (0.5 - d(v))^2*(e(G) - S_v) >= c*(1 - d(v))^2
#       Simplify LHS: (0.5 - d(v)) * [ 0.5*S_v + (0.5 - d(v))*e(G) ] >= c*(1 - d(v))^2! (DEGREE 4!! EXACT!)
# (2) 1-nbhd WITH Razborov's linear bias on M:
#     Put weight p on I = N(v), and weight w(u) = max? Wait: for u in M, weight q(u) = a - b * d_I(u)
#     (valid whenever a - b*d_I(u) in [0, 1], e.g. for u in M, d_I(u) <= d(v), so if 0 <= a - b*d(v) and a <= 1!).
#     Even better: take the EXACT bipartite-deletion / 2-nbhd / edge-nbhd inequalities!
#     - For EVERY edge uv: I_u = N(u), I_v = N(v) are DISJOINT independent sets!
#       Put all of I_u (size d(u)), and (0.5 - d(u)) of I_v (if d(u)+d(v) >= 0.5)!
#       Wait: if d(u) + d(v) >= 0.5:
#         e(I_u, I_v) * (0.5 - d(u)) / d(v) >= c  => (0.5 - d(u)) * e(I_u, I_v) >= c * d(v)!! (DEGREE 4! Wait: only when d(u)+d(v)>=0.5!)
#     - For EVERY vertex v, take A = {u in M : d_I(u) <= t} — NO, we have Razborov's EXACT Theorem 7 harmonic bound!
#       Remember Theorem 7 from e128_h3_tri (valid for EVERY graph, zero 3-colorability needed!!):
#       In M = V\N(v) (size m = 1 - d(v)), each u in M has deg into I = N(v) equal to x_u = d_I(u) in [0, d(v)],
#       with mean mu = S_v / m, and second moment s_2 = (1/m) sum_{u in M} d_I(u)^2 = C4_v / m!
#       Pick the p = (0.5 - d(v)) / m fraction of M with SMALLEST d_I(u)!!
#       WAIT A SECOND!!
#       In that subset S_low of M (size 0.5 - d(v)):
#         - Edges between I and S_low = (0.5 - d(v)) * Q  (where Q = average of d_I(u) on S_low!)
#         - Edges inside S_low <= e(S_low) ... wait: we don't know e(S_low) directly unless we also bound it,
#           OR we use Razborov's **EXACT** linear weighting w(u) = alpha - beta * d_I(u) on M!!
#
# LET'S TEST BOTH:
# (I) Pure N=6 Flag Algebra SDP for max_G D_2(G)/n^2 vs e(G)/n^2!
#     Wait: how do we upper-bound D_2(G) in flag algebras?
#     For EVERY vertex v:
#       - Cut (N(v), V\N(v)): D_2 <= e(G) - S_v
#       - Seeded random cut (put N(v) in A, each u in M in B with prob p):
#         D_2 <= (1-p)*S_v + (p^2 + (1-p)^2)*(e(G) - S_v)
#       - EVEN BETTER! Weighted random cut seeded by N(v):
#         Put N(v) in A, put each u in M in B with prob f(d_I(u)) = min(1, 0.5 + t * d_I(u))!
#         (If t <= 0.5 / 0.4 = 1.25, then 0.5 + t*d_I(u) is ALWAYS in [0.5, 1] because d_I(u) <= d(v) <= 0.4!!)
#         WHOA!! STOP AND CHECK THAT DEGREE!!
#         Let q(u) = 0.5 + t * d_I(u) in [0.5, 1] for ALL u in M!
#         Expected uncut edges for fixed v:
#           U(v) = sum_{u in M} (1 - q(u)) * d_I(u)
#                + sum_{uw in E(M)} [ q(u)*q(w) + (1 - q(u))*(1 - q(w)) ]
#                = sum_{u in M} (0.5 - t*d_I(u)) * d_I(u)
#                + sum_{uw in E(M)} [ 0.5 + 2*t^2 * d_I(u)*d_I(w) ]!
#         COUNT THE VERTICES IN THAT SUM!!
#           - sum_{u in M} d_I(u) = S_v (3 vertices: v, i, u)
#           - sum_{u in M} d_I(u)^2 = C4_v (4 vertices: v, i1, i2, u)
#           - sum_{uw in E(M)} d_I(u)*d_I(w) = 5-cycle density C_5(v)!! (5 VERTICES: v, i1, u, w, i2!!)
#         OH!! MY!! GOD!! IT IS DEGREE 5 (FITS COMPLETELY INSIDE N=6 FLAG ALGEBRAS)!!
#         AND EVEN BETTER: WHAT IF WE PUT u IN B WITH PROB q(u) = 0.5 + t1*d_I(u) + t0?!
#         Let q(u) = 0.5 + c0 + t * d_I(u) (valid whenever c0 >= -0.5 and c0 + 0.4*t <= 0.5)!
#         Then:
#           U(v) = (0.5 - c0)*S_v - t*C4_v + (0.5 + 2*c0^2)*(e(G) - S_v)
#                + 4*c0*t * (sum_{uw in E(M)} (d_I(u) + d_I(w))/2) + 2*t^2 * C5_v!!
#         WAIT A SECOND!! THAT'S STILL DEGREE 5!!
#         Let's compute ALL 5 densities on gs6 right now and solve the N=6 Flag Algebra SDP for:
#           MAX D_2(G)/n^2  as a function of e(G)/n^2!!

# Compute exact graphon densities for each G in gs6!
# For fixed v (vertex 0):
#   e_G = 0.5 * rho (independent of v)
#   d(v) = E_1[A(0,1)]
#   S_v = E_{1,2}[A(0,1)*A(1,2)] (since G is TF, if 0~1 and 1~2 then 2 in M automatically!)
#   C4_v = E_{1,2,3}[A(0,1)*A(0,2)*A(1,3)*A(2,3)] (vertex 3 in M automatically since 3~1 and 1 in N(0)!)
#   E_M_dI = sum_{uw in E(M)} d_I(u) = 0.5 * E_{1,2,3}[A(0,1)*A(1,2)*A(2,3) * (1 - A(0,3))]  (wait: u=2 in M automatically since 2~1~0, need w=3 in M i.e. NOT adj to 0!)
#     Wait: if 3 adj to 0, then 3 in I, so 2~3 means 3 is in N_I(2), NOT an edge of M!
#     So edge uw in E(M) with i~u means: 0~1, 1~2, 2~3, AND NOT(0~3) (and NOT(0~2) is automatic since TF)!
#     Wait: in E_{u,w} (ordered pairs u~w in M): sum_{u~w in M} d_I(u) = 2 * sum_{uw in E(M)} (d_I(u)+d_I(w))/2!
#   C5_v = 0.5 * E_{1,2,3,4}[A(0,1)*A(0,2)*A(1,3)*A(2,4)*A(3,4)] (ordered (u,w) in M with 1 in N_I(u), 2 in N_I(w):
#     Note 3~1~0 => 3 in M; 4~2~0 => 4 in M; 3~4 => 1 != 2 automatically since TF!! So C5_v is LITERALLY 0.5 * hom(C_5)!!)

def compute_vec(fn, m):
    out = np.zeros(nG)
    for idx, g in enumerate(gs6):
        cnt = 0.0
        tot = 0
        for p in permutations(range(6), m):
            tot += 1
            cnt += fn(g, p)
        out[idx] = cnt / tot
    return out

# Exact hom densities on gs6:
v_e = 0.5 * rho_vec
v_S = compute_vec(lambda g, p: 1.0 if ((g[p[0]]&(1<<p[1])) and (g[p[1]]&(1<<p[2]))) else 0.0, 3) # E[S_v] = E[d^2]
v_C4 = compute_vec(lambda g, p: 1.0 if ((g[p[0]]&(1<<p[1])) and (g[p[0]]&(1<<p[2])) and (g[p[1]]&(1<<p[3])) and (g[p[2]]&(1<<p[3]))) else 0.0, 4)
# For E_M_dI = E_v [ sum_{uw in E(M)} (d_I(u) + d_I(w)) / 2 ]:
# = 0.5 * E_{0,1,2,3}[ 0~1, 1~2, 2~3, NOT(0~3) ]!
v_EMdI = 0.5 * compute_vec(lambda g, p: 1.0 if ((g[p[0]]&(1<<p[1])) and (g[p[1]]&(1<<p[2])) and (g[p[2]]&(1<<p[3])) and not (g[p[0]]&(1<<p[3]))) else 0.0, 4)
# For C5_v = E_v [ sum_{uw in E(M)} d_I(u) * d_I(w) ]:
# = 0.5 * E_{0,1,2,3,4}[ 0~1, 0~2, 1~3, 2~4, 3~4 ]!
v_C5 = 0.5 * compute_vec(lambda g, p: 1.0 if ((g[p[0]]&(1<<p[1])) and (g[p[0]]&(1<<p[2])) and (g[p[1]]&(1<<p[3])) and (g[p[2]]&(1<<p[4])) and (g[p[3]]&(1<<p[4]))) else 0.0, 5)

# Also compute E_v [ d(v) * e(M) ] = E_v [ d(v)*(e - S_v) ]? Wait: e(G)*d(v) is 4 vertices: (0~1) and (2~3) disjoint?
# Yes: E[d(v)*e(G)] = 0.5 * rho^2 = 0.5 * E[0~1 and 2~3]!
# Let's check using exact graphon product: E[e(G)*d(v)] = 0.5 * E[0~1, 2~3] (4 vertices!)
v_rho2 = compute_vec(lambda g, p: 1.0 if ((g[p[0]]&(1<<p[1])) and (g[p[2]]&(1<<p[3]))) else 0.0, 4)
v_dS = compute_vec(lambda g, p: 1.0 if ((g[p[0]]&(1<<p[1])) and (g[p[0]]&(1<<p[2])) and (g[p[2]]&(1<<p[3]))) else 0.0, 4)

# Sanity check on C5 and Petersen and Clebsch!
def eval_graph_moments(A):
    n = len(A)
    degs = A.sum(axis=1) / n
    e_val = degs.mean() / 2
    S_val = (degs**2).mean()
    # C4_v = (1/n^4) sum_{v, u in M} d_I(u)^2 = (1/n^4) sum_{v, u} (A^2[v,u])^2 - ... wait:
    # Wait: in graphon, v=0, 1~0, 2~0, 3~1, 3~2 => 3 can equal 0!
    # In exact graphon integral: int_{0,1,2,3} A(0,1)A(0,2)A(1,3)A(2,3) = (1/n^4) Tr(A^4)!
    # In finite graph (n -> inf): sum_{v, u} (A^2[v,u])^2 / n^4 = Tr(A^4) / n^4!
    # Check: u = v contributes d(v)^2 / n^4 = O(1/n) -> 0 in graphon!
    A2 = A @ A
    c4_val = np.sum(A2 * A2) / (n**4)
    # v_EMdI = 0.5 * (1/n^4) sum_{v, i, u, w} A[v,i]A[i,u]A[u,w](1-A[v,w])
    # = 0.5 * (1/n^4) sum_{v, w} A^3[v,w]*(1 - A[v,w]) = 0.5 * (sum(A^3) - sum(A^3 * A)) / n^4!
    A3 = A2 @ A
    emd_val = 0.5 * (np.sum(A3) - np.sum(A3 * A)) / (n**4)
    # v_C5 = 0.5 * Tr(A^5) / n^5!
    c5_val = 0.5 * np.trace(A3 @ A2) / (n**5)
    return e_val, S_val, c4_val, emd_val, c5_val

# Build C5, Petersen, Clebsch
C5 = np.zeros((5,5), int)
for i in range(5): C5[i,(i+1)%5] = C5[(i+1)%5,i] = 1
Pet = np.zeros((10,10), int)
for i in range(5):
    Pet[i,(i+1)%5] = Pet[(i+1)%5,i] = 1
    Pet[5+i,5+(i+2)%5] = Pet[5+(i+2)%5,5+i] = 1
    Pet[i,5+i] = Pet[5+i,i] = 1
Cleb = np.zeros((16,16), int)
for x in range(16):
    for b in range(4): Cleb[x, x^(1<<b)] = 1
    Cleb[x, x^15] = 1

print("\nSanity check seeded weighted cut U(v) on C5, Petersen, Clebsch:")
for name, A in [("C5", C5), ("Petersen", Pet), ("Clebsch", Cleb)]:
    ev, Sv, c4v, emdv, c5v = eval_graph_moments(A)
    # Minimize U(c0, t) over c0, t with c0 >= -0.5, c0 + 0.4*t <= 0.5, c0 + 0.0*t <= 0.5 (and t >= 0)
    best_u = 1.0
    best_p = None
    for c0 in np.linspace(-0.3, 0.5, 81):
        for t in np.linspace(0.0, 2.5, 51):
            if c0 + 0.4*t > 0.5 + 1e-9: continue
            if c0 < -0.5 - 1e-9: continue
            U = (0.5 - c0)*Sv - t*c4v + (0.5 + 2*c0**2)*(ev - Sv) + 4*c0*t*emdv + 2*(t**2)*c5v
            if U < best_u:
                best_u = U; best_p = (c0, t)
    print(f"  {name:10s}: e={ev:.4f}, S={Sv:.4f}, C4={c4v:.5f}, C5={c5v:.5f} | min U={best_u:.5f} at c0={best_p[0]:.2f}, t={best_p[1]:.2f}")

# NOW SOLVE N=6 FLAG ALGEBRA SDP:
# Maximize D_2_upper_bound as a function of e in [0.08, 0.20]!
# Wait: for each FIXED e0, we want:
#   max_{y in FlagPolytope(N=6), e(y) = e0}  min_{(c0, t) in Grid} U_{c0,t}(y)
# That's a SINGLE LINEAR SDP in (y, D_val):
#   maximize D_val
#   subject to:
#     sum(y) = 1, y >= 0
#     y satisfies all N=6 PSD constraints (dual? Wait: in PRIMAL flag algebra SDP,
#       we minimize D_val over PSD matrices Q_b and weights w_k >= 0 such that:
#       for every G in gs6: sum_k w_k * U_k(G) + sum_b <Q_b, T_b[G]> + lam*(e(G) - e0) <= D_val!
#     Wait: dual of that IS maximizing D_val over pseudo-density vector y >= 0, sum(y)=1,
#       e^T y = e0, sum_g y_g T_b[g] >> 0, and D_val <= U_k^T y for all k!!)
# YES!! Primal-form (over y) is SO CLEAN and fast in cvxpy!

# Build grid of valid (c0, t) pairs for the weighted seeded cut q(u) = 0.5 + c0 + t*d_I(u)
# NOTE: valid for ALL graphs with Delta <= 0.40 whenever:
#   0.5 + c0 >= 0  (i.e. c0 >= -0.5)  AND  0.5 + c0 + 0.40*t <= 1  (for t >= 0)
#   Also include pure cut (N(v), V\N(v)): c0 = 0.5, t = 0 -> q(u) = 1 -> U = e(G) - S_v!
cut_vecs = []
for c0 in np.linspace(-0.2, 0.5, 15):
    for t in np.linspace(0.0, 2.0, 21):
        if c0 + 0.40 * t <= 0.5 + 1e-9 and c0 <= 0.5 + 1e-9 and c0 >= -0.5 - 1e-9:
            U_vec = (0.5 - c0)*v_S - t*v_C4 + (0.5 + 2*c0**2)*(v_e - v_S) + 4*c0*t*v_EMdI + 2*(t**2)*v_C5
            cut_vecs.append((c0, t, U_vec))
print(f"\nBuilt {len(cut_vecs)} valid seeded-cut inequalities (valid for all TF graphs with Delta <= 0.40)!")

# Also add Delta <= 0.40 constraint! Wait: how to enforce Delta <= 0.40 in N=6 flag algebras?
# For every vertex v: d(v) <= 0.40 => E_v[(0.40 - d(v)) * f(v)] >= 0!
# Even simpler: enforce (0.40 - d(v)) >= 0 on K_1-rooted PSD flags (or just test WITHOUT Delta<=0.40 first, using t with 0.5*t <= 0.5, wait: d_I(u) <= d(v) <= 0.5 ALWAYS in TF graphs? Wait in K_{n/2,n/2}, d(v)=0.5 so d_I(u)<=0.5! If we know Delta<=0.40, d_I(u)<=0.40 ALWAYS!).
# Let's ALSO add the simple moment inequalities E[d^2] <= 0.40*E[d], etc., or better: add a t=1 (K_1) block multiplied by (0.40 - d(v))!
# Wait: first let's run the clean N=6 SDP for max D_2 vs e(G)!

print("\n=== PART 3: N=6 FLAG ALGEBRA UPPER BOUND ON D_2(G)/n^2 VS e(G)/n^2 ===")
print("(Using ONLY seeded-cut U(c0,t) with Delta<=0.40, NO half-set assumption yet!)")
y = cp.Variable(nG, nonneg=True)
D_val = cp.Variable()
e0_param = cp.Parameter()
constraints = [cp.sum(y) == 1, v_e @ y == e0_param]
# PSD constraints for each block
for bname, t, m, flags, T in blocks:
    nf = len(flags)
    # M = sum_g y[g] * T[g]
    M_expr = sum(y[g] * T[g] for g in range(nG))
    constraints.append(M_expr >> 0)
# Cut constraints
for c0, t, U_vec in cut_vecs:
    constraints.append(D_val <= U_vec @ y)
# Also enforce d(v) <= 0.40 via E[d(v)*(0.4-d(v))] >= 0, E[d(v)^2*(0.4-d(v))] >= 0, E[(0.4-d(v))] >= 0
constraints.append(0.40 * rho_vec @ y - d2_vec @ y >= 0)
constraints.append(0.40 * d2_vec @ y - star3_vec @ y >= 0)

prob = cp.Problem(cp.Maximize(D_val), constraints)
for e0 in [0.0928, 0.095, 0.100, 0.105, 0.110, 0.115, 0.120, 0.125, 0.130, 0.140, 0.150, 0.160, 0.180, 0.200]:
    e0_param.value = e0
    prob.solve(solver=cp.CLARABEL, verbose=False)
    print(f"  e/n^2 = {e0:.4f} (rho={2*e0:.4f}):  FA_N6 max D_2/n^2 <= {D_val.value:.6f}  (status={prob.status})")
