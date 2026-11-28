import numpy as np
from itertools import combinations
from scipy.optimize import minimize

# 1. Elementary curves for beta(rho) in a regular (or general) TF graph of edge density e = rho/2
print("=== 1. ELEMENTARY & LITERATURE beta(rho) CURVES ===")
print(f"{'rho':>6s} {'e/n2':>7s} | {'1-nbhd':>8s} {'Kriv95':>8s} {'Raz_C4':>8s} {'Cut_0.03':>9s}")
for rho in np.linspace(0.16, 0.36, 21):
    e = rho / 2.0
    # (a) 1-nbhd regular: g(rho) = rho*(1 - 2*rho) / (8*(1 - rho)^2)
    g1 = rho * (1 - 2*rho) / (8 * (1 - rho)**2)
    # (b) Krivelevich 1995 (JCTB 63):
    # Let's check exact Krivelevich bound:
    # Take vertex v of degree d=rho, I=N(v) indep, M=V\N(v) size 1-rho, e(M)=rho/2 - rho^2.
    # Also take a max cut (A, B) of M, or pick a vertex u in M!
    # Wait: Krivelevich's method splits V\N(v) into N(u) \cap M and rest!
    # Let's compute the exact 2-independent-set bound for regular TF graph with C4 = mu*rho*(1-rho)?
    # Actually Razborov's C4 bound: C4 >= 3/2 rho^2 - 81/256 rho (Wait: in Razborov's notation, check normalization!)
    # Let's check Clebsch (n=16, d=5, rho=5/16=0.3125):
    # Every u in M (size 11) has mu = 2 neighbors in N(v) (size 5).
    # Sum_{u in M} d_I(u) = d^2 = 25? Wait: u=v has d_I(v)=5, the other 10 vertices in M have d_I(u)=2 -> 5 + 20 = 25!
    # Sum_{u in M\v} d_I(u)^2 = 10 * 4 = 40. In general, 2*#C4_containing_v = sum_{u!=v} d_I(u)*(d_I(u)-1) = 10*2 = 20.
    # So average over v of sum_{u!=v} d_I(u)*(d_I(u)-1) / n^3 = 4*C4_density? Wait:
    # Let c4_hom = (1/n^4) sum_{v,u} d(v,u)^2 - ... Let's compute exact Clebsch values below!
    # For now let's test the 2-vertex (u,v) independent set bound in a regular TF graph!
    # Pick non-adjacent u, v: I = N(u) U N(v)? Not indep!
    # Pick ADJACENT u ~ v: N(u) and N(v) are DISJOINT independent sets of size rho!
    # Wait: e(N(u), N(v)) is bipartite!
    # What is the Krivelevich 1995 bound as a function of rho?
    # In Krivelevich (1995):
    #   Method 1 (1-nbhd): e_min <= rho(1-2rho)/(8(1-rho)^2)
    #   Method 2 (bipartite/cut): e_min <= D_2 / 2? No, if bipartition (A, B) has |A|>=1/2, take half in A or B!
    #   If |A|=a>=1/2, |B|=1-a: random half in A has e(A)/(4a^2); Wait:
    #   Put ALL of B (1-a) and (a - 0.5) of A? No, e(A,B) is big!
    #   Better: Krivelevich takes independent set I = N(v) of size rho, and inside M = V\I (size 1-rho),
    #   takes a max cut (A, B) of M! Suppose |A| >= |B|, so |A| >= (1-rho)/2.
    #   Wait: if |A| >= 1/2, take random 1/2-subset of A: edges <= e(A)/(4|A|^2)!
    #   If |A| < 1/2, put ALL of A + (1/2 - |A|) of I? Still edges between A and I!
    #   Wait: let's check Krivelevich's ACTUAL formula:
    #   If you take (I, M) and partition M = A U B where A = {w in M: d_I(w) <= t}, or max cut of M:
    #   For any cut (A, B) of V with e(A) + e(B) = D_2:
    #     Put weight x on A, 0.5-x on B... wait no, e(A,B) is huge so DON'T mix A and B unless small!
    #   Wait: if |A| >= 0.5, random 0.5-subset of A has e(A) * (0.5/|A|)^2!
    #   If |A| = 0.5, e(A) + e(B) = D_2 => min(e(A), e(B)) <= D_2 / 2!!
    #   OH! For a BALANCED cut, min <= D_2/2!
    #   Let's also check Erdős-Faudree-Pach-Spencer D_2 upper bound: D_2 <= e - 4e^2 = rho/2 - rho^2 (from N(v))
    #   Wait: from N(v), D_2 <= e(M) = rho/2 - rho^2, AND ALSO from random cut seeded with N(v):
    #   D_2 <= rho/4 - rho^3 / (2*(1 - 2*rho)) (only when rho <= 1/3).
    d2_seed = e/2 - (rho**4) / (8*(e - rho**2)) if rho**2 <= 2*(e - rho**2) else (e - rho**2)
    print(f"{rho:6.3f} {e:7.4f} | {g1:8.5f}   d2_seed={d2_seed:.5f}  e(M)={e-rho**2:.5f}")

# 2. Check Petersen disjointness graph for thresh=3 and thresh=4!
print("\n=== 2. PETERSEN DISJOINTNESS GRAPH ===")
P = np.zeros((10, 10), dtype=int)
for i in range(5):
    P[i, (i+1)%5] = P[(i+1)%5, i] = 1
    P[5+i, 5+(i+2)%5] = P[5+(i+2)%5, 5+i] = 1
    P[i, 5+i] = P[5+i, i] = 1

ind3 = [set(c) for r in [3, 4] for c in combinations(range(10), r) if all(P[u,v]==0 for u,v in combinations(c, 2))]
ind4 = [s for s in ind3 if len(s) == 4]
print(f"Petersen: #ind3={len(ind3)-len(ind4)}, #ind4={len(ind4)}")
for name, sets in [("size 4", ind4), ("size >=3", ind3)]:
    k = len(sets)
    D = np.zeros((k, k), dtype=int)
    for i in range(k):
        for j in range(i+1, k):
            if sets[i].isdisjoint(sets[j]):
                D[i, j] = D[j, i] = 1
    print(f"  {name}: |V|={k}, |E|={int(D.sum())//2}, triangles={int(np.sum((D@D)*D))//6}")
    # Check if Grotzsch embeds into D
    Gr = np.zeros((11, 11), dtype=int)
    for i in range(5):
        Gr[i, (i+1)%5] = Gr[(i+1)%5, i] = 1
        Gr[5+i, (i-1)%5] = Gr[(i-1)%5, 5+i] = 1
        Gr[5+i, (i+1)%5] = Gr[(i+1)%5, 5+i] = 1
        Gr[5+i, 10] = Gr[10, 5+i] = 1
    adjG = [np.where(Gr[i])[0].tolist() for i in range(11)]
    adjD = [np.where(D[i])[0].tolist() for i in range(k)]
    mapping = [-1] * 11
    def hom(idx):
        if idx == 11:
            return True
        cands = range(k)
        for nb in adjG[idx]:
            if nb < idx:
                cands = [t for t in cands if D[mapping[nb], t]]
        for tgt in cands:
            mapping[idx] = tgt
            if hom(idx + 1):
                return True
        mapping[idx] = -1
        return False
    print(f"    Grotzsch -> D homomorphism exists? {hom(0)}")

# 3. Check 4-vertex-criticality (tau_3) of named chi=4 graphs!
print("\n=== 3. tau_3 AND PROPERTIES OF NAMED chi>=4 GRAPHS ===")
def is_3_col(A):
    n = len(A)
    adj = [np.where(A[i])[0].tolist() for i in range(n)]
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    col = [-1] * n
    def bt(idx):
        if idx == n: return True
        v = order[idx]
        used = {col[u] for u in adj[v] if col[u] != -1}
        for c in (0, 1, 2):
            if c not in used:
                col[v] = c
                if bt(idx+1): return True
        col[v] = -1
        return False
    return bt(0)

def check_tau3(name, A):
    n = len(A)
    crit_verts = 0
    for v in range(n):
        idx = [i for i in range(n) if i != v]
        if is_3_col(A[np.ix_(idx, idx)]):
            crit_verts += 1
    tau3 = 1 if crit_verts > 0 else ">1"
    if tau3 == ">1":
        # check size 2
        found2 = False
        for u, v in combinations(range(n), 2):
            idx = [i for i in range(n) if i != u and i != v]
            if is_3_col(A[np.ix_(idx, idx)]):
                found2 = True
                break
        tau3 = 2 if found2 else ">=3"
    print(f"  {name:16s} n={n:2d}  tau_3={str(tau3):3s}  #3col-after-del-1={crit_verts}/{n}")

# Build named graphs
Gr = np.zeros((11, 11), dtype=int)
for i in range(5):
    Gr[i, (i+1)%5] = Gr[(i+1)%5, i] = 1
    Gr[5+i, (i-1)%5] = Gr[(i-1)%5, 5+i] = 1
    Gr[5+i, (i+1)%5] = Gr[(i+1)%5, 5+i] = 1
    Gr[5+i, 10] = Gr[10, 5+i] = 1

Chv = np.zeros((12, 12), dtype=int)
for u, v in [(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(2,3),(2,6),(2,8),
             (3,4),(3,7),(3,9),(4,5),(4,8),(5,10),(5,11),(6,10),(6,11),
             (7,8),(7,11),(8,10),(9,10),(9,11)]:
    Chv[u, v] = Chv[v, u] = 1

Cleb = np.zeros((16, 16), dtype=int)
for x in range(16):
    for b in range(4): Cleb[x, x ^ (1 << b)] = 1
    Cleb[x, x ^ 15] = 1

def circ(n, js):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in js:
            A[i, (i+j)%n] = A[i, (i-j)%n] = 1
    return A

check_tau3("Grotzsch", Gr)
check_tau3("Chvatal", Chv)
check_tau3("Clebsch", Cleb)
check_tau3("C13(1,5)", circ(13, [1, 5]))
check_tau3("C19(1,3,7)", circ(19, [1, 3, 7]))
check_tau3("C20(1,5,8)", circ(20, [1, 5, 8]))

# 4. WAIT: Test MAX beta over WEIGHTED BLOWUPS of Chvatal, Clebsch, C13(1,5), C19(1,3,7), C20(1,5,8)!
print("\n=== 4. WEIGHTED BLOWUPS OF chi=4 GRAPHS (exact fractional beta) ===")
def frac_beta(A, w):
    # Exact min of 0.5 * x^T A x subject to 0 <= x <= w, sum(x) = 0.5
    # Since it's concave minimization? No, A is indefinite, but every extreme point has at most 1 fractional coordinate
    # unless on a flat face; actually for small n, a good local+multistart heuristic (or LP-like) finds the min!
    # For small n, greedy coordinate descent + Frank-Wolfe + all maximal indep sets + 1 extra vertex!
    n = len(A)
    best = 1.0
    # Try starting from every maximal independent set (or random subsets)
    rng = np.random.default_rng(42)
    # Also exact over 0/1 subsets of support if n <= 16: pick subset S with w(S) <= 0.5 and greedily add lightest deg vertex
    # Let's do fast multistart Frank-Wolfe + 2-coord swaps
    for trial in range(40):
        x = np.zeros(n)
        perm = rng.permutation(n)
        rem = 0.5
        for i in perm:
            take = min(w[i], rem)
            x[i] = take
            rem -= take
            if rem <= 1e-12: break
        for _ in range(30):
            g = A @ x # marginal cost
            # move mass from highest g (with x_i > 0) to lowest g (with x_j < w_j)
            pos = np.where(x > 1e-12)[0]
            avail = np.where(x < w - 1e-12)[0]
            i = pos[np.argmax(g[pos])]
            j = avail[np.argmin(g[avail])]
            if g[i] <= g[j] + 1e-12:
                break
            delta = min(x[i], w[j] - x[j])
            # check if A[i,j] == 0: linear change = delta*(g[j] - g[i]) < 0
            # if A[i,j] == 1: quadratic change = delta*(g[j] - g[i]) - delta^2 < 0 even better!
            x[i] -= delta
            x[j] += delta
        val = 0.5 * x @ A @ x
        if val < best:
            best = val
    return best

for name, A in [("Chvatal(12)", Chv), ("Clebsch(16)", Cleb), ("C13(1,5)", circ(13,[1,5])), ("C19(1,3,7)", circ(19,[1,3,7])), ("C20(1,5,8)", circ(20,[1,5,8]))]:
    n = len(A)
    w_unif = np.ones(n) / n
    b0 = frac_beta(A, w_unif)
    # Random Dirichlet search for highest beta!
    rng = np.random.default_rng(123)
    best_b = b0
    best_w = w_unif
    for _ in range(150):
        w = rng.dirichlet(np.ones(n) * 2.0)
        b = frac_beta(A, w)
        if b > best_b:
            best_b = b
            best_w = w
    # Local hillclimb on best_w
    w = best_w.copy()
    for step in range(200):
        i, j = rng.choice(n, 2, replace=False)
        eps = rng.uniform(0.005, 0.03)
        if w[i] > eps:
            w2 = w.copy()
            w2[i] -= eps; w2[j] += eps
            b = frac_beta(A, w2)
            if b > best_b:
                best_b = b
                w = w2
    degs = A @ w
    print(f"  {name:14s}: unif beta={b0:.5f}, max-SA beta={best_b:.5f} (e={0.5*w@A@w:.4f}, d={degs.min():.4f}..{degs.max():.4f})")
