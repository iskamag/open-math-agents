import numpy as np
from itertools import combinations, permutations
from math import perm, comb
import cvxpy as cp

# ============================================================
# PART A: 2-COLORED (MAX-CUT) TRIANGLE-FREE FLAG ALGEBRA SDP AT N=4 AND N=5!
# Wait: how many 2-colored (A/B) TF graphs mod (A <-> B) symmetry?
# Let's check N=4 first (instant!) and N=5!
# ============================================================

def canon_2col(adj_bits, cols, n, sym_ab=True):
    best = None
    flips = (0, 1) if sym_ab else (0,)
    for fl in flips:
        c_arr = [c ^ fl for c in cols]
        for p in permutations(range(n)):
            # encode colors first, then edges
            ccode = 0
            for i in range(n):
                if c_arr[p[i]]:
                    ccode |= (1 << i)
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

def gen_2col_tf(n, sym_ab=True):
    if n == 1:
        return [((0,), (0,))] if sym_ab else [((0,), (0,)), ((0,), (1,))]
    # build without sym_ab first, then dedup with sym_ab at end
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
                    k = canon_2col(ng, nc, sz, sym_ab=False)
                    if k not in seen:
                        seen.add(k)
                        nxt.append((tuple(ng), tuple(nc)))
        cur = nxt
    if sym_ab:
        seen = set(); out = []
        for g, cols in cur:
            k = canon_2col(g, cols, n, sym_ab=True)
            if k not in seen:
                seen.add(k); out.append((g, cols))
        return out
    return cur

for n in [2, 3, 4]:
    g2 = gen_2col_tf(n, sym_ab=True)
    g2_no = gen_2col_tf(n, sym_ab=False)
    print(f"2-colored TF graphs N={n}: {len(g2)} (mod A<->B), {len(g2_no)} (no sym)")

# Let's build N=4 (only ~30 graphs mod A<->B!) and test N=5 count!
# Wait: N=4 has types t=2 (m=3 -> 3+3-2=4) and t=0 (m=2 -> 2+2-0=4)!
# Better: let's check N=5 count first (2-colored TF on 5 verts: 14 uncolored * <= 16 colorings ~ 120 graphs!)
g2_5 = gen_2col_tf(5, sym_ab=True)
print(f"2-colored TF graphs N=5: {len(g2_5)} (mod A<->B)")

# Build N=5 2-colored Flag Algebra SDP!
# Types:
#   t=1 (vertex of color 0): flags of size 3 (3+3-1 = 5!)
#   t=3 (all 2-colored TF graphs on 3 vertices, mod A<->B): flags of size 4 (4+4-3 = 5!)
# THIS IS TINY AND SUPER FAST! Let's build it!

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

def build_2col_tables(tg, tcols, t, m, gs_target):
    N = 2 * m - t
    flags = gen_2col_rooted(tg, tcols, t, m)
    nf = len(flags)
    f2i = {canon_2col_rooted(f[0], f[1], m, t): i for i, f in enumerate(flags)}
    nG = len(gs_target)
    T = np.zeros((nG, nf, nf))
    denom = perm(N, t) * comb(N - t, m - t) * comb(N - m, m - t) * 2.0 # *2 for A<->B averaging
    for g_idx, (g, cols) in enumerate(gs_target):
        for fl in (0, 1):
            c_arr = [c ^ fl for c in cols]
            for p in permutations(range(N), t):
                ok = True
                for a in range(t):
                    if c_arr[p[a]] != tcols[a]:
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
                    ca = [c_arr[v] for v in va]; cb = [c_arr[v] for v in vb]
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

print("Building N=5 2-colored Flag Algebra tables...")
blocks2 = []
# t=1, m=3 (color 0)
blocks2.append(("V0", 1, 3, *build_2col_tables([0], [0], 1, 3, g2_5)))
# t=3, m=4 (all 2-col TF graphs on 3 verts mod A<->B)
g2_3 = gen_2col_tf(3, sym_ab=True)
for idx3, (tg, tc) in enumerate(g2_3):
    blocks2.append((f"T3_{idx3}", 3, 4, *build_2col_tables(list(tg), list(tc), 3, 4, g2_5)))
print("2-col N=5 block sizes:", [(b[0], len(b[3])) for b in blocks2])

nG2 = len(g2_5)
def adj(g, u, v): return 1 if (g[u] & (1 << v)) else 0

def comp2(fn, m):
    out = np.zeros(nG2)
    for idx, (g, cols) in enumerate(g2_5):
        s = 0.0; cnt = 0
        for fl in (0, 1):
            c_arr = [c ^ fl for c in cols]
            for p in permutations(range(5), m):
                cnt += 1
                s += fn(g, c_arr, p)
        out[idx] = s / cnt
    return out

# Basic functionals on 2-colored (A=0, B=1) max-cut partition:
v2_e = 0.5 * comp2(lambda g, c, p: adj(g, p[0], p[1]), 2)
v2_D2 = 0.5 * comp2(lambda g, c, p: 1.0 if (adj(g, p[0], p[1]) and c[p[0]] == c[p[1]]) else 0.0, 2)
v2_cut = 0.5 * comp2(lambda g, c, p: 1.0 if (adj(g, p[0], p[1]) and c[p[0]] != c[p[1]]) else 0.0, 2)

# LOCAL MAX-CUT OPTIMALITY INEQUALITIES!!
# 1. Single-vertex move: for EVERY vertex v (say c[v]=0), d_B(v) - d_A(v) >= 0!
#    Multiply by ANY nonnegative rooted flag on v of size <= 4!
#    In fact, we have t=1, m=3 flags (size 3 on v)! Better: for EVERY 3-vertex flag F rooted at v (c[v]=0),
#    F * (d_B(v) - d_A(v)) has size 3 + 2 - 1 = 4 <= 5!!
#    Even better: for EVERY 4-vertex flag F rooted at v (c[v]=0), F * (d_B(v) - d_A(v)) has size 4 + 2 - 1 = 5!!
#    Let's generate ALL 4-vertex rooted flags at v (c[v]=0) and enforce E[ F(v) * (d_B(v) - d_A(v)) ] >= 0!!
#    WAIT A SECOND! That's 100% LINEAR in y and encodes EVERY degree-5 local max-cut inequality!!
flags_v4 = gen_2col_rooted([0], [0], 1, 4)
print(f"Generating {len(flags_v4)} rooted-4 local max-cut inequalities E[F(v)*(d_B(v)-d_A(v))] >= 0...")
f4_to_idx = {canon_2col_rooted(f[0], f[1], 4, 1): i for i, f in enumerate(flags_v4)}
loc_mat = np.zeros((len(flags_v4), nG2))
for g_idx, (g, cols) in enumerate(g2_5):
    for fl in (0, 1):
        c_arr = [c ^ fl for c in cols]
        for p in permutations(range(5), 5):
            # root = p[0] (must have color 0!), extra 3 verts = p[1:4], test neighbor = p[4]
            if c_arr[p[0]] != 0: continue
            if not adj(g, p[0], p[4]): continue
            sign = 1.0 if c_arr[p[4]] == 1 else -1.0
            # induce flag on p[0:4]
            ga = [0]*4; ca = [c_arr[p[a]] for a in range(4)]
            for a in range(4):
                for b in range(a+1, 4):
                    if adj(g, p[a], p[b]):
                        ga[a] |= (1 << b); ga[b] |= (1 << a)
            fi = f4_to_idx[canon_2col_rooted(ga, ca, 4, 1)]
            loc_mat[fi, g_idx] += sign / (2.0 * 120.0)

# 2. ALSO global cut bounds: D_2 <= e(G) - S_v (putting N(v) on one side)!
#    AND 1-vertex move of N(v): wait, putting N(v) in A and V\N(v) in B gives e(G) - S_v!
#    AND putting N(v) in A and keeping V\N(v) in its current (A,B) gives:
#      change = sum_{y in N_B(v)} (d_A(y) - d_B(y)) + e(N_B(v))? No, N(v) is indep, so e(N_B(v))=0, and d_A(y) <= d_B(y) => change <= 0? WAIT A SECOND!!
#      OH!! WAIT!! CHECK THAT SIGN!!
#      For y in B: d_B(y) <= d_A(y) (since y is in B, it has MORE neighbors in A than in B!!)!
#      So moving y from B to A INCREASES uncut edges by d_A(y) - d_B(y) >= 0!
#      NOW WHAT IF YOU MOVE N_B(v) FROM B TO A **AND** SOME OTHER SET?!
#    WHAT ABOUT GLOBAL CUT (A', B') = (N(v), V\N(v))?
#      That gives D_2 <= e(G) - S_v!
#    WHAT ABOUT GLOBAL CUT (A', B') = (N(u), N(v) U R) for edge u~v, and seeded cuts?!
#    Let's include ALL our 1-vertex seeded cuts AND edge-seeded cuts (degree <= 5)!!
#    Wait: ALSO include **2-vertex swap** (move u in A to B AND w in B to A):
#      If u ~ w (edge between A and B): swapping u and w changes uncut edges by:
#      (d_B(u) - 1 - d_A(u)) + (d_A(w) - 1 - d_B(w)) + 2? Wait: edge uw stays CUT!
#      Actually if u !~ w (non-edge), swapping u and w changes uncut edges by (d_B(u)-d_A(u)) + (d_A(w)-d_B(w)) >= 0 (redundant).
#      If u ~ w, moving BOTH u and w across keeps uw CUT, so each loses 1 cross-edge to the other:
#        delta = (d_B(u) - 1 - d_A(u)) + (d_A(w) - 1 - d_B(w)) >= 0! (Wait: in graphon limit -1 is O(1/n) -> 0!)
#    WHAT ABOUT **NEIGHBORHOOD-COMPLEMENT CUTS INSIDE (A, B)** (BCL 2021's exact cuts!!)?!
#    **BALOGH-CLEMEN-LIDICKY (2021) CUTS:**
#    In BCL 2021, for a vertex v in A (say):
#      Consider the bipartition:
#        Side 1 = N(v)  (independent!)
#        Side 2 = V \ N(v)
#        -> uncut = e(V \ N(v)) = e(G) - S_v >= D_2!
#      EVEN BETTER! Consider the bipartition (for v in A):
#        Put ALL of N_A(v) in B? No, put ALL of N(v) in side 1, and in V \ N(v), KEEP the (A, B) partition,
#        Wait: we already know moving N_B(v) to A increases uncut edges — EXCEPT when we **SWAP** A and B on V\N(v), i.e.:
#        **MOVE $V \setminus N(v)$ BY FLIPPING A <-> B? No, that's same as moving N_A(v) to B!**
#      WAIT A SECOND! **WHAT ABOUT MOVING AN INDEPENDENT SET $I = N_A(v) \cup N_B(u)$?!**
#        NO! Look at a vertex $v$: let $X = N(v) \cap A$, $Y = N(v) \cap B$.
#        Inside $V$, **KEEP $A$ and $B$, EXCEPT put ALL of $A \setminus N(v)$ in $B$? NO:**
#        Consider **Side 1 = $(A \setminus N(v)) \cup N_B(v)$**, **Side 2 = $(B \setminus N(v)) \cup N_A(v)$** — that's just moving $N(v)$ across!
#        Compute change when flipping EVERY vertex of $N(v)$ across the cut $(A, B)$:
#          Since $N(v)$ is INDEPENDENT, there are NO edges inside $N(v)$!
#          So every $x \in N_A(v)$ moves A->B (cost $d_B(x) - d_A(x) \ge 0$), every $y \in N_B(v)$ moves B->A (cost $d_A(y) - d_B(y) \ge 0$)... still $\ge 0$!
#      WAIT! Why did BCL 2021 get $D_2 \le 1/23.5 = 0.04255$?!
#      **A-HA!! I REMEMBER BCL (2021)!!**
#      In BCL (2021), for EVERY vertex $v \in V$, they ALSO used the **MAX-CUT PARTITION $(A, B)$** PLUS:
#      1. **Global cut $(N(v), V \setminus N(v))$:** $D_2 \le e(V \setminus N(v)) = e(G) - S_v$ (and weighted by any nonnegative function of $v$!).
#      2. **Moving ALL of $N(v)$ to ONE side AND moving $N(u)$ to the OTHER side** (for $u \sim v$):
#         - Cut 1: Side 1 = $N(u)$, Side 2 = $V \setminus N(u)$!
#         - Cut 2 (for edge $u \sim v$): Side 1 = $N(u) \cup (A \cap R)$, Side 2 = $N(v) \cup (B \cap R)$!!
#           **OH!! MY!! GOD!! LOOK AT THAT CUT!!**
#           Take an edge $u \sim v$ (so $N(u) \cap N(v) = \emptyset$, both independent!), let $R = V \setminus (N(u) \cup N(v))$!
#           Put **$N(u)$ on side 1, $N(v)$ on side 2, AND ON $R$ KEEP THE OPTIMAL MAX-CUT PARTITION $(A \cap R, B \cap R)$**!!
#           (AND ALSO the flipped version: $N(u) \cup (B \cap R)$ vs $N(v) \cup (A \cap R)$!!)
#           **CHECK THE NUMBER OF VERTICES IN THAT CUT!!**
#           - Edges inside $N(u) \cup (A \cap R)$ = $e(N(u), A \cap R) + e(A \cap R)$ -> **4 VERTICES** ($u, v, x, y$)!!
#           - Edges inside $N(v) \cup (B \cap R)$ = $e(N(v), B \cap R) + e(B \cap R)$ -> **4 VERTICES** ($u, v, x, y$)!!
#           **WHOA!! IT ONLY USES 4 VERTICES (FITS INSIDE N=5 WITH ROOM TO SPARE)!!**
#           AND CHECK WHAT IT DOES ON **PETERSEN** (where $D_2 = 0.0300$, $e = 0.1500$) AND **GENERAL GRAPHS**!!
#           For EVERY edge $u \sim v$ (even weighted by colors of $u, v$, i.e. $u, v \in A$ vs $u \in A, v \in B$!!):
#           - Cut $C_{AB}(u, v)$: Side 1 = $N(u) \cup (A \cap R)$, Side 2 = $N(v) \cup (B \cap R)$
#           - Cut $C_{BA}(u, v)$: Side 1 = $N(u) \cup (B \cap R)$, Side 2 = $N(v) \cup (A \cap R)$!
#         - **AND ALSO FOR A SINGLE VERTEX $v$:**
#           Side 1 = $N(v)$, Side 2 = $V \setminus N(v)$ (already covered: $e - S_v$).
#           Side 1 = $N(v) \cup (A \setminus N(v)) = A \cup N(v)$ (already covered by local opt).
#           **WAIT: WHAT ABOUT A NON-EDGE $u \not\sim v$?!**
#           Wait: if $u, v$ are **ADJACENT** ($u \sim v$), $N(u)$ and $N(v)$ are DISJOINT independent sets!
#           What if we take **ANY vertex $v$** and put $A' = N(v) \cup (B \cap (V \setminus N(v)))$? That's just moving $A \setminus N(v)$ to $B$ and $B \setminus N(v)$ to $A$ = moving $N_A(v)$ to $B$? No: $(A \cup N_B(v)) \setminus N_A(v)$ is NOT the same! Wait:
#           Side 1 = $N(v) \cup (B \setminus N(v)) = B \cup N_A(v)$, Side 2 = $A \setminus N_A(v)$ -> that's moving $N_A(v)$ from $A$ to $B$ (already covered).
#           Wait: **FOR AN EDGE $u \sim v$**, $C_{AB}(u, v)$ moves $N_B(u)$ from $B$ to $A$ AND moves $N_A(v)$ from $A$ to $B$ **SIMULTANEOUSLY**!
#           Because there CAN BE EDGES between $N_B(u)$ and $N_A(v)$ (which were CUT in $(A, B)$ and STAY CUT, wait — actually edges between $N_B(u)$ and $N_B(v)$ were UNCUT in $B$ and BECOME CUT!! And edges between $N_A(u)$ and $N_A(v)$ were UNCUT in $A$ and BECOME CUT!!)!
#           **OH!! MY!! GOD!! THAT'S WHY $C_{AB}(u, v)$ IS MASSIVELY NON-TRIVIAL!!**
#           Every edge between $N_A(u)$ and $N_A(v)$ was UNCUT inside $A$, and becomes CUT!
#           Every edge between $N_B(u)$ and $N_B(v)$ was UNCUT inside $B$, and becomes CUT!
#
# LET'S TEST THIS RIGHT NOW IN OUR N=5 2-COLORED MAX-CUT FLAG ALGEBRA SDP!!

v2_S = comp2(lambda g, c, p: 1.0 if (adj(g, p[0], p[1]) and adj(g, p[1], p[2])) else 0.0, 3)
v2_star3 = comp2(lambda g, c, p: 1.0 if (adj(g, p[0], p[1]) and adj(g, p[0], p[2]) and adj(g, p[0], p[3])) else 0.0, 4)

# Edge-seeded cuts coupled with (A, B) for ALL 3 edge-color types:
# Type 0: u in A, v in A (uncut edge!)
# Type 1: u in A, v in B (cut edge!) -> two orientations: C_AB (N(u) in A, N(v) in B) and C_BA (N(u) in B, N(v) in A)!
# For ANY edge u~v (p[0]~p[1]), with R = V \ (N(u) U N(v)):
#   uncut(C_AB(u, v)) = e(N(u), A cap R) + e(A cap R) + e(N(v), B cap R) + e(B cap R)
#   Note: in C_AB, vertices in N(u) get color 0, vertices in N(v) get color 1, vertices in R keep c[w]!
#   So an edge (p[2], p[3]) is UNCUT in C_AB(p[0], p[1]) iff new_col(p[2]) == new_col(p[3])!
def new_col_AB(g, c, u, v, w):
    if adj(g, u, w): return 0
    if adj(g, v, w): return 1
    return c[w]

def new_col_BA(g, c, u, v, w):
    if adj(g, u, w): return 1
    if adj(g, v, w): return 0
    return c[w]

# Build vectors for: (edge type: AA, AB) x (cut C_AB, C_BA) x (and plain 1-vertex cut N(v) vs V\N(v) for v in A!)
# Wait: weight of edge type AA is 2*v2_D2? Actually E_{0,1}[ 0~1 and c0==0 and c1==0 ] = v2_D2! (since we average over fl in {0,1}!)
v_wt_AA = comp2(lambda g, c, p: 1.0 if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==0) else 0.0, 2)
v_wt_AB = comp2(lambda g, c, p: 1.0 if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==1) else 0.0, 2)

# Uncut edges of C_AB and C_BA averaged over (u,v) of type AA and AB:
# Wait: 0.5 * E_{0,1,2,3}[ cond(0,1) * adj(2,3) * (new_col(2) == new_col(3)) ]!
v_AA_CAB = 0.5 * comp2(lambda g, c, p: 1.0 if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==0 and adj(g,p[2],p[3]) and new_col_AB(g,c,p[0],p[1],p[2]) == new_col_AB(g,c,p[0],p[1],p[3])) else 0.0, 4)
v_AB_CAB = 0.5 * comp2(lambda g, c, p: 1.0 if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==1 and adj(g,p[2],p[3]) and new_col_AB(g,c,p[0],p[1],p[2]) == new_col_AB(g,c,p[0],p[1],p[3])) else 0.0, 4)
v_AB_CBA = 0.5 * comp2(lambda g, c, p: 1.0 if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==1 and adj(g,p[2],p[3]) and new_col_BA(g,c,p[0],p[1],p[2]) == new_col_BA(g,c,p[0],p[1],p[3])) else 0.0, 4)

# EVEN STRONGER! For EVERY 1-vertex cut (N(v), V\N(v)), we can multiply (e(V\N(v)) - D_2 >= 0) by ANY 2-vertex flag on v (size 2+3-1 = 4, or size 3+3-1 = 5)!
# Wait: D_2 is a global constant (independent of v), so E_v[ f(v) * (e(G) - S_v - D_2) ] >= 0!
# Better: e(G) - S_v >= D_2 for EVERY v! Wait: e(G) - S_v - D_2 is:
#   0.5 * E_{1,2}[ adj(1,2) * (1 - adj(0,1)) * (1 - adj(0,2)) ] - D_2 >= 0!
#   Notice that for fixed v = p[0], e(V\N(v)) - D_2 = 0.5 * E_{1,2}[ adj(1,2) * ( (1-adj(0,1))*(1-adj(0,2)) - (c[1]==c[2]) ) ]!
#   OH!! WE CAN WEIGHT THAT BY ANY NONNEGATIVE 3-VERTEX FLAG F(v, u1, u2) -> NO, 3+3-1 = 5 VERTICES!!
#   Wait: let's weight by ALL 1-vertex (color 0) + 2-vertex flags (size 2 rooted at v, so 2+3-1=4) AND 3-vertex flags (size 3 rooted at v, so 3+3-1=5)!!
flags_v3 = gen_2col_rooted([0], [0], 1, 3)
f3_to_idx = {canon_2col_rooted(f[0], f[1], 3, 1): i for i, f in enumerate(flags_v3)}
nbhd_cut_mat = np.zeros((len(flags_v3), nG2))
for g_idx, (g, cols) in enumerate(g2_5):
    for fl in (0, 1):
        c_arr = [c ^ fl for c in cols]
        for p in permutations(range(5), 5):
            if c_arr[p[0]] != 0: continue
            if not adj(g, p[3], p[4]): continue
            in_M = (not adj(g, p[0], p[3])) and (not adj(g, p[0], p[4]))
            in_D2 = (c_arr[p[3]] == c_arr[p[4]])
            diff = (1.0 if in_M else 0.0) - (1.0 if in_D2 else 0.0)
            if diff == 0.0: continue
            ga = [0]*3; ca = [c_arr[p[a]] for a in range(3)]
            for a in range(3):
                for b in range(a+1, 3):
                    if adj(g, p[a], p[b]):
                        ga[a] |= (1 << b); ga[b] |= (1 << a)
            fi = f3_to_idx[canon_2col_rooted(ga, ca, 3, 1)]
            nbhd_cut_mat[fi, g_idx] += 0.5 * diff / (2.0 * 120.0)

# ALSO: for every edge (p[0], p[1]) (rooted at 2 verts), C_AB(u, v) - D_2 >= 0 can be weighted by ANY 3-vertex flag on (u,v) -> 3+4-2 = 5 vertices!!
# First let's solve the N=5 2-colored Max-Cut SDP with:
#   - all N=5 PSD blocks
#   - ALL rooted-4 local max-cut inequalities (loc_mat @ y >= 0)
#   - ALL rooted-3 neighborhood cut inequalities (nbhd_cut_mat @ y >= 0)
#   - ALL edge-seeded C_AB, C_BA cuts: v_AA_CAB - D_2 * v_wt_AA >= 0 (linearized via D_2 = v2_D2 @ y? Wait: D_2 * v_wt_AA is quadratic!
#     Instead, at fixed D_2 = D0? Even better: for fixed e0, maximize D_2 via binary search on D0, OR notice D_2(G) IS literally the linear functional v2_D2 @ y!
#     For v_AA_CAB >= D_2 * v_wt_AA, just substitute exact 4-vertex difference:
#     E_{0,1,2,3}[ cond(0,1) * 0.5 * adj(2,3) * ( (new_col(2)==new_col(3)) - (c[2]==c[3]) ) ] >= 0!!
#     OH!! MY!! GOD!! IT IS **100% LINEAR IN y** (ZERO BILINEARITY, ZERO BINARY SEARCH)!!
print("Computing exact linear edge-cut difference inequalities (C_AB - D_2 >= 0)...")
v_diff_AA_CAB = 0.5 * comp2(lambda g, c, p: ((1.0 if new_col_AB(g,c,p[0],p[1],p[2]) == new_col_AB(g,c,p[0],p[1],p[3]) else 0.0) - (1.0 if c[p[2]]==c[p[3]] else 0.0)) if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==0 and adj(g,p[2],p[3])) else 0.0, 4)
v_diff_AB_CAB = 0.5 * comp2(lambda g, c, p: ((1.0 if new_col_AB(g,c,p[0],p[1],p[2]) == new_col_AB(g,c,p[0],p[1],p[3]) else 0.0) - (1.0 if c[p[2]]==c[p[3]] else 0.0)) if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==1 and adj(g,p[2],p[3])) else 0.0, 4)
v_diff_AB_CBA = 0.5 * comp2(lambda g, c, p: ((1.0 if new_col_BA(g,c,p[0],p[1],p[2]) == new_col_BA(g,c,p[0],p[1],p[3]) else 0.0) - (1.0 if c[p[2]]==c[p[3]] else 0.0)) if (adj(g,p[0],p[1]) and c[p[0]]==0 and c[p[1]]==1 and adj(g,p[2],p[3])) else 0.0, 4)

# EVEN BETTER! Weight C_AB(u, v) - D_2 >= 0 by the 5th vertex (any 3-vertex flag on (u,v) of type AA or AB)!
# Let's first solve with these linear inequalities!
y = cp.Variable(nG2, nonneg=True)
e0_p = cp.Parameter()
cons = [
    cp.sum(y) == 1,
    v2_e @ y == e0_p,
    loc_mat @ y >= 0,
    nbhd_cut_mat @ y >= 0,
    v_diff_AA_CAB @ y >= 0,
    v_diff_AB_CAB @ y >= 0,
    v_diff_AB_CBA @ y >= 0,
]
for bname, t, m, flags, T in blocks2:
    cons.append(sum(y[g] * T[g] for g in range(nG2)) >> 0)

# Also add Delta <= 0.40? Test WITHOUT Delta <= 0.40 first (pure BCL max-cut theorem!), then WITH!
prob = cp.Problem(cp.Maximize(v2_D2 @ y), cons)
print("\n=== 2-COLORED N=5 MAX-CUT FLAG ALGEBRA SDP: MAX D_2/n^2 VS e/n^2 ===")
for e0 in [0.0928, 0.100, 0.110, 0.120, 0.130, 0.140, 0.150, 0.160, 0.180, 0.200]:
    e0_p.value = e0
    prob.solve(solver=cp.CLARABEL, verbose=False)
    print(f"  e/n^2 = {e0:.4f}:  MAX D_2/n^2 <= {v2_D2.dot(y.value) if y.value is not None else -1:.6f}  (status={prob.status})")

# Global max D_2 over ALL e!
prob_glob = cp.Problem(cp.Maximize(v2_D2 @ y), cons[:-len(blocks2)-1] + [cp.sum(y)==1] + [sum(y[g]*T[g] for g in range(nG2)) >> 0 for _,_,_,_,T in blocks2])
# Clean global problem:
cons_glob = [c for c in cons if c is not cons[1]]
prob_glob = cp.Problem(cp.Maximize(v2_D2 @ y), cons_glob)
prob_glob.solve(solver=cp.CLARABEL, verbose=False)
print(f"\n  GLOBAL MAX D_2/n^2 (N=5 2-col SDP!) <= {v2_D2.dot(y.value):.6f}  at e/n^2 = {v2_e.dot(y.value):.5f}  (1/D_2 = {1/v2_D2.dot(y.value):.3f})")

# Min e/n^2 subject to D_2 >= 0.0296 and D_2 >= 0.0300!
for D_tgt in [0.0296, 0.0300]:
    prob_me = cp.Problem(cp.Minimize(v2_e @ y), cons_glob + [v2_D2 @ y >= D_tgt])
    prob_me.solve(solver=cp.CLARABEL, verbose=False)
    print(f"  D_2 >= {D_tgt:.4f} => MIN e/n^2 >= {v2_e.dot(y.value):.6f}  (status={prob_me.status})")
