import numpy as np
from itertools import combinations

def is_triangle_free(A):
    n = len(A)
    A2 = A @ A
    return np.sum(A2 * A) == 0

def exact_alpha(A):
    n = len(A)
    adj_mask = [0] * n
    for i in range(n):
        m = 0
        for j in range(n):
            if A[i, j]:
                m |= (1 << j)
        adj_mask[i] = m
    best = [0]
    def bt(cand, sz):
        if sz + cand.bit_count() <= best[0]:
            return
        if cand == 0:
            if sz > best[0]:
                best[0] = sz
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        cand2 = cand ^ lsb
        bt(cand2 & ~adj_mask[v], sz + 1)
        bt(cand2, sz)
    bt((1 << n) - 1, 0)
    return best[0]

def is_3_colorable(A):
    n = len(A)
    adj = [np.where(A[i])[0].tolist() for i in range(n)]
    color = [-1] * n
    # order by degree desc
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    def bt(idx):
        if idx == n:
            return True
        v = order[idx]
        used = {color[u] for u in adj[v] if color[u] != -1}
        for c in (0, 1, 2):
            if c not in used:
                color[v] = c
                if bt(idx + 1):
                    return True
        color[v] = -1
        return False
    return bt(0)

def exact_min_half_and_D2(A):
    n = len(A)
    k = n // 2
    edges = [(i, j) for i in range(n) for j in range(i+1, n) if A[i, j]]
    m = len(edges)
    if n <= 20:
        # exact min half
        min_e = m
        for comb in combinations(range(n), k):
            s = set(comb)
            cnt = sum(1 for u, v in edges if u in s and v in s)
            if cnt < min_e:
                min_e = cnt
        # exact D2 (fix vertex 0 in A)
        min_d2 = m
        for mask in range(1 << (n - 1)):
            cnt = 0
            for u, v in edges:
                bu = 0 if u == 0 else ((mask >> (u - 1)) & 1)
                bv = 0 if v == 0 else ((mask >> (v - 1)) & 1)
                if bu == bv:
                    cnt += 1
            if cnt < min_d2:
                min_d2 = cnt
        return min_e, min_d2
    return None, None

def build_grotzsch():
    # 11 vertices: 0..4 = C5, 5..9 = shadows, 10 = apex
    A = np.zeros((11, 11), dtype=int)
    for i in range(5):
        j = (i + 1) % 5
        A[i, j] = A[j, i] = 1
    for i in range(5):
        for j in [(i - 1) % 5, (i + 1) % 5]:
            A[5 + i, j] = A[j, 5 + i] = 1
        A[5 + i, 10] = A[10, 5 + i] = 1
    return A

def build_chvatal():
    # Chvatal graph (12 vertices, 4-regular, 24 edges, TF, chi=4)
    # Standard construction: vertices 0..11
    edges = [
        (0,1),(0,4),(0,6),(0,9),
        (1,2),(1,5),(1,7),
        (2,3),(2,6),(2,8),
        (3,4),(3,7),(3,9),
        (4,5),(4,8),
        (5,10),(5,11),
        (6,10),(6,11),
        (7,8),(7,11),
        (8,10),
        (9,10),(9,11)
    ]
    A = np.zeros((12, 12), dtype=int)
    for u, v in edges:
        A[u, v] = A[v, u] = 1
    return A

def build_clebsch():
    # Folded 5-cube = Clebsch graph (16 vertices, 5-reg, triangle-free, chi=4)
    A = np.zeros((16, 16), dtype=int)
    for x in range(16):
        for b in range(4):
            y = x ^ (1 << b)
            A[x, y] = 1
        y = x ^ 15
        A[x, y] = 1
    return A

def build_petersen():
    A = np.zeros((10, 10), dtype=int)
    for i in range(5):
        A[i, (i+1)%5] = A[(i+1)%5, i] = 1
        A[5+i, 5+(i+2)%5] = A[5+(i+2)%5, 5+i] = 1
        A[i, 5+i] = A[5+i, i] = 1
    return A

def build_kneser(n, k):
    sets = list(combinations(range(n), k))
    m = len(sets)
    A = np.zeros((m, m), dtype=int)
    for i in range(m):
        si = set(sets[i])
        for j in range(i+1, m):
            if si.isdisjoint(sets[j]):
                A[i, j] = A[j, i] = 1
    return A

def build_mycielski(A):
    n = len(A)
    M = np.zeros((2*n + 1, 2*n + 1), dtype=int)
    M[:n, :n] = A
    M[:n, n:2*n] = A
    M[n:2*n, :n] = A
    M[n:2*n, 2*n] = 1
    M[2*n, n:2*n] = 1
    return M

def build_vega(k):
    # Brandt-Thomasse Vega graph:
    # Let's check standard construction of maximal TF 4-chromatic graphs near n/3:
    # Grotzsch is n=11. Next Vega graph on 14 vertices? Let's test circulant + gadget or Mycielski
    pass

def build_circulant(n, jumps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in jumps:
            A[i, (i + j) % n] = 1
            A[i, (i - j) % n] = 1
    return A

def build_andrasfai(k):
    n = 3 * k - 1
    jumps = [3*j + 1 for j in range(k)]
    return build_circulant(n, jumps)

graphs = {
    "Petersen (chi=3)": build_petersen(),
    "Grotzsch (11)": build_grotzsch(),
    "Chvatal (12)": build_chvatal(),
    "Clebsch (16)": build_clebsch(),
    "C13(1,5)": build_circulant(13, [1, 5]),
    "Myc(C7) (15)": build_mycielski(build_circulant(7, [1])),
    "Kneser(7,3)": build_kneser(7, 3),
}
# Check Schrijver(7,3) - wait, vertex-critical subgraph of KG(7,3)
# Also build R(3,5) = 13 (C13(1,5)), R(3,6) = 17 (Paley(17)? No Paley(17) has triangles? Check QR mod 17: 1,2,4,8,9,13,15,16 -> 1+1=2 triangle! Non-QR: 3,5,6,7,10,11,12,14 -> 3+7=10 triangle! Wait R(3,6)-1 = 17 is C17(1,4,7)? Wait 1+7=8 no, 4+4=8, 7+7=14=-3, 1+4=5, 4+7=11=-6, 7+1=8! YES C17(1,4,7) is TF? Wait 1+4=5, 7+7=14, 17-7=10, 4+7=11, 17-4=13, 1+1=2, 7+7=14! Let's check!)
# Also Greenwood-Gleason R(3,5)=13, Kalbfleisch R(3,6)=17: C17(1,4,6)? No 1+6=7, 6+6=12=-5, 1+4=5, 4+6=10=-7, 17-1=16. Wait C17(3,5,6)? 3+3=6! C17(1,3,8) -> 1+8=9=-8! Wait let's search all TF circulants on n=11..20!

print("=== NAMED GRAPHS ===")
for name, A in graphs.items():
    if A is None: continue
    n = len(A)
    tf = is_triangle_free(A)
    if not tf:
        print(f"{name}: NOT TF")
        continue
    m = np.sum(A) // 2
    degs = np.sum(A, axis=1)
    c3 = is_3_colorable(A) if n <= 20 else "skip"
    alpha = exact_alpha(A) if n <= 20 else -1
    min_e, min_d2 = exact_min_half_and_D2(A)
    beta = min_e / (n*n) if min_e is not None else -1
    d2r = min_d2 / (n*n) if min_d2 is not None else -1
    print(f"{name:18s} n={n:2d} m={m:3d} e/n2={m/n/n:.4f} d/n={degs.min()/n:.4f}..{degs.max()/n:.4f} a/n={alpha/n:.4f} 3col={str(c3):5s} D2/n2={d2r:.4f} beta={beta:.5f}")

print("\n=== ALL MAXIMAL TF CIRCULANTS n=11..20 WITH chi>=4 ===")
for n in range(11, 21):
    half = n // 2
    best = None
    # test subsets of 1..half that are sum-free mod n
    max_jump_sets = []
    def gen(idx, cur):
        if idx > half:
            # check sum-free
            # already ensured
            max_jump_sets.append(list(cur))
            return
        # can we add idx?
        ok = True
        if (2 * idx) % n == 0:
            ok = False # self loop or wait: 2*idx=n is OK (matching), 3*idx=n gives triangle!
            ok = ((3 * idx) % n != 0)
        if ok:
            # check no a+b=idx or a-b=idx or a+idx=b mod n
            S = set()
            for x in cur:
                S.add(x)
                S.add(n - x)
            cand = {idx, n - idx}
            # triangle iff exists x,y in S U cand with x+y in S U cand
            # since cur is TF, only need check pairs involving cand
            S2 = S | cand
            for a in cand:
                for b in S2:
                    if (a + b) % n in S2:
                        ok = False
                        break
                if not ok:
                    break
        if ok:
            cur.append(idx)
            gen(idx + 1, cur)
            cur.pop()
        gen(idx + 1, cur)
    gen(1, [])
    # keep only maximal
    max_jump_sets.sort(key=len, reverse=True)
    maximal = []
    for s in max_jump_sets:
        ss = set(s)
        if not any(ss < set(t) for t in maximal):
            maximal.append(s)
    for jumps in maximal:
        A = build_circulant(n, jumps)
        if not is_triangle_free(A): continue
        m = np.sum(A) // 2
        if m / (n*n) < 0.08: continue
        if not is_3_colorable(A):
            min_e, min_d2 = exact_min_half_and_D2(A)
            alpha = exact_alpha(A)
            degs = np.sum(A, axis=1)
            print(f"n={n:2d} jumps={str(jumps):16s} m={m:3d} e/n2={m/n/n:.4f} d/n={degs.min()/n:.4f} a/n={alpha/n:.4f} D2/n2={min_d2/n/n:.4f} beta={min_e/n/n:.5f}")

print("\n=== DISJOINTNESS GRAPH OF IND SETS OF PETERSEN (AND C5) ===")
P = build_petersen()
# find all independent sets of size >= 3 in Petersen
ind3 = []
for r in [3, 4]:
    for comb in combinations(range(10), r):
        if all(P[u, v] == 0 for u, v in combinations(comb, 2)):
            ind3.append(set(comb))
print(f"Petersen ind sets of size 3: {sum(len(s)==3 for s in ind3)}, size 4: {sum(len(s)==4 for s in ind3)}")
for thresh in [4, 3]:
    sets = [s for s in ind3 if len(s) >= thresh]
    k = len(sets)
    D = np.zeros((k, k), dtype=int)
    for i in range(k):
        for j in range(i+1, k):
            if sets[i].isdisjoint(sets[j]):
                D[i, j] = D[j, i] = 1
    print(f"  thresh={thresh}: |V(D)|={k}, |E(D)|={int(np.sum(D))//2}, TF={is_triangle_free(D)}, 3col={is_3_colorable(D) if k <= 30 else 'check'}")
    if thresh == 3:
        # Check if there's a triangle-free chi>=4 subgraph? First check if D itself is 3-colorable or has K3
        # Check triangles in D
        tris = int(np.sum((D @ D) * D)) // 6
        print(f"    triangles in D: {tris}")
        # Check if Grotzsch has a homomorphism to D!
        Gr = build_grotzsch()
        # backtracking homomorphism Gr -> D
        adjG = [np.where(Gr[i])[0].tolist() for i in range(11)]
        mapping = [-1] * 11
        def hom(idx):
            if idx == 11:
                return True
            for tgt in range(k):
                ok = True
                for nb in adjG[idx]:
                    if nb < idx and D[mapping[nb], tgt] == 0:
                        ok = False
                        break
                if ok:
                    mapping[idx] = tgt
                    if hom(idx + 1):
                        return True
            mapping[idx] = -1
            return False
        print(f"    Grotzsch homomorphic into D? {hom(0)}")
