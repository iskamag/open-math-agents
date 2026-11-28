"""
3-colored + optimal sparse-half S* (6-colored) Flag Algebra SDP at N=3 and N=4!
Colors: 0=(A,+), 1=(B,+), 2=(C,+), 3=(A,-), 4=(B,-), 5=(C,-)
  where + means in S* (optimal sparse half, |S*| = 1/2) and - means in V \ S*.
  Color class of vertex with label c is c % 3 in {0, 1, 2}; side is c // 3 in {0 (+), 1 (-)}.
Symmetry group: S_3 permuting {0, 1, 2} simultaneously on + and - sides!
Triangle-free + 3-colorable: edges only between vertices with different (c % 3), and no K_3.
"""
import itertools
import time
import numpy as np

S3_PERMS = list(itertools.permutations([0, 1, 2]))

def canon_graph(cols, adj_bits, N, use_s3=True):
    """Canonical representation of a 6-colored graph on N vertices.
    cols: tuple of N ints in 0..5.
    adj_bits: symmetric N x N 0/1 tuple-of-tuples.
    Returns canonical (cols_sorted, edge_mask) tuple."""
    perms_c = S3_PERMS if use_s3 else [(0, 1, 2)]
    best = None
    # Group vertices by color after applying color perm; only permute within same color!
    for cp in perms_c:
        mcols = [cp[c % 3] + 3 * (c // 3) for c in cols]
        # sort vertices by mapped color
        groups = [[] for _ in range(6)]
        for v, mc in enumerate(mcols):
            groups[mc].append(v)
        sorted_cols = tuple(mc for mc in range(6) for _ in groups[mc])
        if best is not None and sorted_cols > best[0]:
            continue
        # permute within each color group
        group_perms = [list(itertools.permutations(g)) for g in groups if g]
        for prod in itertools.product(*group_perms):
            order = [v for tup in prod for v in tup]
            mask = 0
            bit = 0
            for i in range(N):
                oi = order[i]
                row = adj_bits[oi]
                for j in range(i + 1, N):
                    if row[order[j]]:
                        mask |= (1 << bit)
                    bit += 1
            cand = (sorted_cols, mask)
            if best is None or cand < best:
                best = cand
    return best

def enumerate_graphs(N, use_s3=True):
    """Enumerate all non-isomorphic 6-colored TF graphs on N vertices (mod S3 if use_s3)."""
    seen = {}
    graphs = []
    # Iterate over non-decreasing color multisets of size N from 0..5
    for cols in itertools.combinations_with_replacement(range(6), N):
        # Quick S3 filter on color multiset if use_s3
        if use_s3:
            counts = [cols.count(c) for c in range(6)]
            # check if canonical under S3
            min_counts = min(tuple(counts[cp[c % 3] + 3*(c//3)] for c in range(6)) for cp in S3_PERMS)
            if tuple(counts) != min_counts:
                continue
        cross = [(i, j) for i in range(N) for j in range(i + 1, N) if (cols[i] % 3) != (cols[j] % 3)]
        for mask in range(1 << len(cross)):
            adj = [[0]*N for _ in range(N)]
            for idx_e, (i, j) in enumerate(cross):
                if (mask >> idx_e) & 1:
                    adj[i][j] = adj[j][i] = 1
            # Check triangle-free
            tf = True
            for i in range(N):
                for j in range(i + 1, N):
                    if adj[i][j]:
                        for k in range(j + 1, N):
                            if adj[i][k] and adj[j][k]:
                                tf = False; break
                        if not tf: break
                if not tf: break
            if not tf:
                continue
            adj_t = tuple(tuple(r) for r in adj)
            key = canon_graph(cols, adj_t, N, use_s3=use_s3)
            if key not in seen:
                seen[key] = len(graphs)
                graphs.append((key[0], key[1], adj_t))
    return graphs, seen

def decode_adj(N, mask):
    adj = [[0]*N for _ in range(N)]
    bit = 0
    for i in range(N):
        for j in range(i + 1, N):
            if (mask >> bit) & 1:
                adj[i][j] = adj[j][i] = 1
            bit += 1
    return adj

def graph_density_vector(A_mat, w, col6, N, graphs, seen, use_s3=True):
    """Exact induced density vector p in Delta_{|graphs|} for a finite weighted graphon (A_mat, w, col6)."""
    m = len(w)
    p = np.zeros(len(graphs), dtype=float)
    # Sum over all ordered N-tuples of vertices (allowing repeats with 0 edges between identical twin?
    # In blowup/graphon limit, vertex i has weight w[i], and two samples from same vertex i are non-adjacent twins!)
    for tup in itertools.product(range(m), repeat=N):
        wt = 1.0
        for v in tup:
            wt *= w[v]
        if wt <= 0:
            continue
        cols = tuple(col6[v] for v in tup)
        adj = tuple(tuple(int(A_mat[tup[i], tup[j]]) for j in range(N)) for i in range(N))
        key = canon_graph(cols, adj, N, use_s3=use_s3)
        p[seen[key]] += wt
    return p

# Test enumeration sizes & graphon density vectors on C5 and Petersen!
t0 = time.time()
g3, s3 = enumerate_graphs(3, use_s3=True)
print(f"N=3 (6-colored TF mod S3): {len(g3)} graphs in {time.time()-t0:.2f}s")
t0 = time.time()
g4, s4 = enumerate_graphs(4, use_s3=True)
print(f"N=4 (6-colored TF mod S3): {len(g4)} graphs in {time.time()-t0:.2f}s")

# Build C5 and Petersen with optimal sparse halves S*!
# C5: 0-1-2-3-4-0, 3-coloring: A={0,2}, B={1,3}, C={4}.
# Optimal S*: A (0,2 weight 0.2 each) + half of 4 (weight 0.1)!
# Split vertex 4 into 4+ (w=0.1, in S*) and 4- (w=0.1, in V\S*)!
C5_A = np.zeros((6, 6), dtype=int)
# 0,1,2,3,4+,4-
for i, j in [(0,1),(1,2),(2,3),(3,4),(3,5),(4,0),(5,0)]:
    C5_A[i,j] = C5_A[j,i] = 1
C5_w = np.array([0.2, 0.2, 0.2, 0.2, 0.1, 0.1])
# 0(A,+)=0, 1(B,-)=4, 2(A,+)=0, 3(B,-)=4, 4+(C,+)=2, 4-(C,-)=5
C5_col = [0, 4, 0, 4, 2, 5]

# Petersen: 10 vertices, 3-coloring A(4-IS), B(3), C(3).
# Optimal S* = A (4 vertices) + 1 vertex of B (say first vertex of B)!
verts = list(itertools.combinations(range(5), 2))
P_A = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
# Star S_0 = pairs containing 0: indices 0,1,2,3 -> class A (0)
# Remaining 6 vertices form 3K2:
# {1,2}-{3,4}, {1,3}-{2,4}, {1,4}-{2,3}
P_part = [0]*10
rem_idx = [i for i in range(10) if 0 not in verts[i]]
used_r = set()
for i in rem_idx:
    if i in used_r: continue
    for j in rem_idx:
        if P_A[i, j]:
            P_part[i] = 1; P_part[j] = 2
            used_r.add(i); used_r.add(j)
            break
# S* = A (4 verts) + first vertex of B (1 vert)
first_b = [i for i in range(10) if P_part[i] == 1][0]
P_col = [P_part[i] if (P_part[i] == 0 or i == first_b) else P_part[i] + 3 for i in range(10)]
P_w = np.ones(10) / 10.0

# Verify density vectors on N=3!
p3_C5 = graph_density_vector(C5_A, C5_w, C5_col, 3, g3, s3, use_s3=True)
p3_P = graph_density_vector(P_A, P_w, P_col, 3, g3, s3, use_s3=True)

def eval_obj_and_size(graphs, N, p):
    # e(S*) = average over ordered pairs (u,v) of 1[u in S*, v in S*, uv in E] / 2
    obj_vec = np.zeros(len(graphs))
    sz_vec = np.zeros(len(graphs))
    for idx, (cols, mask, _) in enumerate(graphs):
        adj = decode_adj(N, mask)
        # prob random vertex in S*
        sz_vec[idx] = sum(1 for c in cols if c < 3) / N
        # prob random unordered pair is an edge in S*
        e_in = sum(adj[i][j] for i in range(N) for j in range(i+1, N) if cols[i] < 3 and cols[j] < 3)
        obj_vec[idx] = e_in / (N * (N - 1))  # = 0.5 * E[1_{u,v in S*, uv in E}]
    return float(obj_vec @ p), float(sz_vec @ p)

print("C5 N=3:      e(S*), |S*| =", eval_obj_and_size(g3, 3, p3_C5))
print("Petersen N=3: e(S*), |S*| =", eval_obj_and_size(g3, 3, p3_P))
