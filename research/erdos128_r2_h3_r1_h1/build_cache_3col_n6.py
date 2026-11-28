"""
Build and cache the exact non-S3 3-colored triangle-free flag algebra at N = 6 (1647 graphs).
Saves:
  - g1..g6, s1..s6 (canonical (cols, mask, adj))
  - sub2, sub3, sub4, sub5 lookup tables on G_6
  - Sparse PSD multiplication blocks:
      * root0_G3:     1 block  (28 x 28)
      * root2_4flags: 9 blocks (~30-45 each)
      * root4_5flags: 96 blocks (~10-25 each)
Verifies PSD-ness (< 1e-13 violation) on C5, Petersen, C6, and Andrasfai A3 before saving.
"""
import itertools
import math
import pickle
import time
import numpy as np

CACHE_PATH = "/home/iskam/src/vibe/maths/e128_h3_tri/cache_3col_n6.pkl"


def canon_3col_fast(cols, adj, n):
    """Canonical (sorted_cols, min_edge_mask) preserving colors 0, 1, 2."""
    by_c = [[i for i in range(n) if cols[i] == c] for c in range(3)]
    best = None
    for p0 in itertools.permutations(by_c[0]):
        for p1 in itertools.permutations(by_c[1]):
            for p2 in itertools.permutations(by_c[2]):
                p = p0 + p1 + p2
                mask = 0
                bit = 0
                for i in range(n):
                    ai = adj[p[i]]
                    for j in range(i + 1, n):
                        if ai[p[j]]:
                            mask |= (1 << bit)
                        bit += 1
                if best is None or mask < best:
                    best = mask
    return (tuple(sorted(cols)), best)


def decode_adj(n, mask):
    adj = [[0] * n for _ in range(n)]
    bit = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (mask >> bit) & 1:
                adj[i][j] = adj[j][i] = 1
            bit += 1
    return adj


def enumerate_upto_6():
    t0 = time.time()
    all_g = {}
    all_s = {}
    # n = 1
    g1 = [((c,), 0, [[0]]) for c in range(3)]
    s1 = {((c,), 0): c for c in range(3)}
    all_g[1], all_s[1] = g1, s1

    for n in range(2, 7):
        prev_g = all_g[n - 1]
        seen = {}
        graphs = []
        for (cols_p, _, adj_p) in prev_g:
            for c_new in range(3):
                cand = [i for i in range(n - 1) if cols_p[i] != c_new]
                m = len(cand)
                for sub in range(1 << m):
                    nbs = [cand[b] for b in range(m) if (sub >> b) & 1]
                    ok = True
                    for i in range(len(nbs)):
                        ai = adj_p[nbs[i]]
                        for j in range(i + 1, len(nbs)):
                            if ai[nbs[j]]:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    cols_n = cols_p + (c_new,)
                    adj_n = [row + [0] for row in adj_p] + [[0] * n]
                    for u in nbs:
                        adj_n[u][n - 1] = adj_n[n - 1][u] = 1
                    key = canon_3col_fast(cols_n, adj_n, n)
                    if key not in seen:
                        seen[key] = len(graphs)
                        graphs.append((key[0], key[1], decode_adj(n, key[1])))
        all_g[n], all_s[n] = graphs, seen
        print(f"  |G_{n}| = {len(graphs)} ({time.time() - t0:.2f}s)", flush=True)
    return all_g, all_s


def density_vec_3col_fast(A, w, part, n, seen_n):
    """Exact graphon / blowup density vector on G_n via combinations_with_replacement + multinomial weights."""
    m = len(w)
    p = np.zeros(len(seen_n))
    idx_list = [i for i in range(m) if w[i] > 1e-15]
    fact_n = math.factorial(n)
    facts = [math.factorial(i) for i in range(n + 1)]
    for comb in itertools.combinations_with_replacement(idx_list, n):
        # Compute multinomial coefficient and weight
        wt = float(fact_n)
        run = 1
        for k in range(n):
            wt *= w[comb[k]]
            if k > 0:
                if comb[k] == comb[k - 1]:
                    run += 1
                else:
                    wt /= facts[run]
                    run = 1
        wt /= facts[run]
        cols = tuple(int(part[v]) for v in comb)
        adj = [[1 if A[comb[i], comb[j]] > 0.5 else 0 for j in range(n)] for i in range(n)]
        p[seen_n[canon_3col_fast(cols, adj, n)]] += wt
    return p


def build_and_cache():
    t0 = time.time()
    print("Enumerating non-S3 3-colored TF graphs up to N=6...")
    all_g, all_s = enumerate_upto_6()
    g2, s2 = all_g[2], all_s[2]
    g3, s3 = all_g[3], all_s[3]
    g4, s4 = all_g[4], all_s[4]
    g5, s5 = all_g[5], all_s[5]
    g6, s6 = all_g[6], all_s[6]
    nG = len(g6)

    # Precompute subgraph tables on G6
    print("Precomputing subgraph tables on G6...", flush=True)
    sub5 = np.zeros((nG, 6), dtype=np.int16)
    sub4 = np.zeros((nG, 6, 6), dtype=np.int16)
    sub2 = np.zeros((nG, 6, 6), dtype=np.int16)
    sub3_list = list(itertools.combinations(range(6), 3))
    sub3_idx_map = {c: idx for idx, c in enumerate(sub3_list)}
    sub3 = np.zeros((nG, 20), dtype=np.int16)

    for gi, (cols, _, adj) in enumerate(g6):
        for v in range(6):
            r = [i for i in range(6) if i != v]
            sub5[gi, v] = s5[canon_3col_fast(tuple(cols[i] for i in r), [[adj[i][j] for j in r] for i in r], 5)]
        for a in range(6):
            for b in range(a + 1, 6):
                r = [i for i in range(6) if i != a and i != b]
                idx4 = s4[canon_3col_fast(tuple(cols[i] for i in r), [[adj[i][j] for j in r] for i in r], 4)]
                sub4[gi, a, b] = sub4[gi, b, a] = idx4
                idx2 = s2[canon_3col_fast((cols[a], cols[b]), [[0, adj[a][b]], [adj[b][a], 0]], 2)]
                sub2[gi, a, b] = sub2[gi, b, a] = idx2
        for ci, comb in enumerate(sub3_list):
            sub3[gi, ci] = s3[canon_3col_fast(tuple(cols[i] for i in comb), [[adj[i][j] for j in comb] for i in comb], 3)]
    print(f"  Subgraph tables built in {time.time() - t0:.2f}s", flush=True)

    # Build SPARSE PSD blocks: each block stored as (name, dim, dict[(gi, i, j) -> val] converted to arrays (g_idx, tri_idx, vals))
    # Clarabel upper-triangular column-major index for (i <= j): j*(j+1)//2 + i, scaled by sqrt(2) for i < j!
    psd_blocks = []

    def pack_block(bname, dim, entries):
        # entries: dict[(gi, i, j)] with i <= j (already symmetrized: M[i,j] = 0.5*(raw[i,j]+raw[j,i]))
        if not entries:
            return
        tri_map = {}
        idx = 0
        for j in range(dim):
            for i in range(j + 1):
                tri_map[(i, j)] = (idx, 1.0 if i == j else math.sqrt(2.0))
                idx += 1
        g_arr = np.empty(len(entries), dtype=np.int32)
        t_arr = np.empty(len(entries), dtype=np.int32)
        v_arr = np.empty(len(entries), dtype=np.float64)
        for k, ((gi, i, j), val) in enumerate(entries.items()):
            ti, sc = tri_map[(i, j)]
            g_arr[k] = gi
            t_arr[k] = ti
            v_arr[k] = val * sc
        psd_blocks.append((bname, dim, g_arr, t_arr, v_arr))

    # 1. root0_G3 (28 x 28)
    ent0 = {}
    PART3 = []
    for c1 in itertools.combinations(range(6), 3):
        if 0 not in c1:
            continue
        c2 = tuple(i for i in range(6) if i not in c1)
        PART3.append((sub3_idx_map[c1], sub3_idx_map[c2]))
    assert len(PART3) == 10
    for gi in range(nG):
        for i1, i2 in PART3:
            f1 = int(sub3[gi, i1])
            f2 = int(sub3[gi, i2])
            if f1 > f2:
                f1, f2 = f2, f1
            key = (gi, f1, f2)
            # Symmetric contribution: if f1 == f2 adds 1/10; if f1 < f2 each ordered pair contributes 1/20 to M[f1,f2]
            ent0[key] = ent0.get(key, 0.0) + (0.1 if f1 == f2 else 0.05)
    pack_block("root0_G3", len(g3), ent0)

    # 2. root2_4flags (9 blocks: ordered 2-vertex roots (c0, c1, e01) with c0 <= c1!)
    PAIRS4 = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    root2_types = []
    root2_lookup = {}
    for c0 in range(3):
        for c1 in range(c0, 3):
            for e01 in (0, 1):
                if e01 and c0 == c1:
                    continue
                # Enumerate all valid 4-flags extending ordered (c0, c1, e01) by 2 unlabeled vertices
                flags = []
                fmap = {}
                for ca in range(3):
                    for cb in range(3):
                        for e0a in (0, 1):
                            if e0a and c0 == ca: continue
                            for e1a in (0, 1):
                                if e1a and c1 == ca: continue
                                if e01 and e0a and e1a: continue
                                for e0b in (0, 1):
                                    if e0b and c0 == cb: continue
                                    for e1b in (0, 1):
                                        if e1b and c1 == cb: continue
                                        if e01 and e0b and e1b: continue
                                        for eab in (0, 1):
                                            if eab and ca == cb: continue
                                            if eab and e0a and e0b: continue
                                            if eab and e1a and e1b: continue
                                            fk = min((ca, cb, e0a, e1a, e0b, e1b, eab),
                                                     (cb, ca, e0b, e1b, e0a, e1a, eab))
                                            if fk not in fmap:
                                                fmap[fk] = len(flags)
                                                flags.append(fk)
                rid = len(root2_types)
                root2_lookup[(c0, c1, e01)] = rid
                root2_types.append((f"root2_{c0}{c1}_e{e01}", len(flags), fmap, {}))

    for gi, (cols, _, adj) in enumerate(g6):
        for v0 in range(6):
            c0 = cols[v0]
            a0 = adj[v0]
            for v1 in range(6):
                if v1 == v0:
                    continue
                c1 = cols[v1]
                if c0 > c1:
                    continue
                rid = root2_lookup[(c0, c1, a0[v1])]
                _, _, fmap, ent = root2_types[rid]
                a1 = adj[v1]
                rem = [i for i in range(6) if i != v0 and i != v1]
                for (i1, i2), (j1, j2) in PAIRS4:
                    x1, x2, y1, y2 = rem[i1], rem[i2], rem[j1], rem[j2]
                    f1 = fmap[min((cols[x1], cols[x2], a0[x1], a1[x1], a0[x2], a1[x2], adj[x1][x2]),
                                  (cols[x2], cols[x1], a0[x2], a1[x2], a0[x1], a1[x1], adj[x1][x2]))]
                    f2 = fmap[min((cols[y1], cols[y2], a0[y1], a1[y1], a0[y2], a1[y2], adj[y1][y2]),
                                  (cols[y2], cols[y1], a0[y2], a1[y2], a0[y1], a1[y1], adj[y1][y2]))]
                    if f1 > f2:
                        f1, f2 = f2, f1
                    key = (gi, f1, f2)
                    # Total ordered pairs * 3 partitions = 90; symmetric off-diag gets 1/180, diag gets 1/90
                    ent[key] = ent.get(key, 0.0) + (1.0 / 90.0 if f1 == f2 else 1.0 / 180.0)

    for bname, dim, _, ent in root2_types:
        pack_block(bname, dim, ent)
    print(f"  root0 + root2 built in {time.time() - t0:.2f}s (root2 dims: {[x[1] for x in root2_types]})", flush=True)

    # 3. root4_5flags (96 blocks: one per canonical g4 type!)
    sig4_lookup = {}
    root4_info = []
    for s_idx, (scols, _, sadj) in enumerate(g4):
        c0, c1, c2, c3 = scols
        e01, e02, e03 = sadj[0][1], sadj[0][2], sadj[0][3]
        e12, e13, e23 = sadj[1][2], sadj[1][3], sadj[2][3]
        sig4_lookup[(c0, c1, c2, c3, e01, e02, e03, e12, e13, e23)] = s_idx
        exts = []
        for c4 in range(3):
            for e04 in (0, 1):
                if e04 and c0 == c4: continue
                for e14 in (0, 1):
                    if e14 and c1 == c4: continue
                    if e04 and e14 and e01: continue
                    for e24 in (0, 1):
                        if e24 and c2 == c4: continue
                        if e04 and e24 and e02: continue
                        if e14 and e24 and e12: continue
                        for e34 in (0, 1):
                            if e34 and c3 == c4: continue
                            if e04 and e34 and e03: continue
                            if e14 and e34 and e13: continue
                            if e24 and e34 and e23: continue
                            exts.append((c4, e04, e14, e24, e34))
        emap = {e: i for i, e in enumerate(exts)}
        root4_info.append((f"root4_{s_idx}", len(exts), emap, {}))

    for gi, (cols, _, adj) in enumerate(g6):
        # Only test ordered 4-tuples with cols[v0] <= cols[v1] <= cols[v2] <= cols[v3] (matching canonical scols!)
        for v0 in range(6):
            c0 = cols[v0]; a0 = adj[v0]
            for v1 in range(6):
                if v1 == v0 or cols[v1] < c0: continue
                c1 = cols[v1]; a1 = adj[v1]; e01 = a0[v1]
                for v2 in range(6):
                    if v2 == v0 or v2 == v1 or cols[v2] < c1: continue
                    c2 = cols[v2]; a2 = adj[v2]; e02 = a0[v2]; e12 = a1[v2]
                    for v3 in range(6):
                        if v3 == v0 or v3 == v1 or v3 == v2 or cols[v3] < c2: continue
                        s_idx = sig4_lookup.get((c0, c1, c2, cols[v3], e01, e02, a0[v3], e12, a1[v3], a2[v3]))
                        if s_idx is not None:
                            _, _, emap, ent = root4_info[s_idx]
                            a3 = adj[v3]
                            rem = [i for i in range(6) if i != v0 and i != v1 and i != v2 and i != v3]
                            u4, u5 = rem[0], rem[1]
                            f1 = emap[(cols[u4], a0[u4], a1[u4], a2[u4], a3[u4])]
                            f2 = emap[(cols[u5], a0[u5], a1[u5], a2[u5], a3[u5])]
                            if f1 > f2:
                                f1, f2 = f2, f1
                            key = (gi, f1, f2)
                            # Ordered (u4, u5) and (u5, u4) both occur: diag gets 2/720, off-diag gets 1/720
                            ent[key] = ent.get(key, 0.0) + (1.0 / 360.0 if f1 == f2 else 1.0 / 720.0)

    for bname, dim, _, ent in root4_info:
        pack_block(bname, dim, ent)

    tot_tri = sum(d * (d + 1) // 2 for (_, d, _, _, _) in psd_blocks)
    tot_nnz = sum(len(g) for (_, _, g, _, _) in psd_blocks)
    print(f"Built ALL {len(psd_blocks)} PSD blocks in {time.time() - t0:.2f}s: tot_tri={tot_tri}, tot_nnz={tot_nnz}", flush=True)

    # Mandatory PSD sanity check on C5, Petersen, C6, Andrasfai A3!
    from test_weighted_edge_2v import make_c5, make_petersen, make_andrasfai
    C6 = np.zeros((6, 6))
    for i in range(6): C6[i, (i + 1) % 6] = C6[(i + 1) % 6, i] = 1.0
    test_graphs = [
        ("C5", make_c5()),
        ("Petersen", make_petersen()),
        ("C6", (C6, np.full(6, 1.0 / 6.0), np.array([0, 1, 2, 0, 1, 2]))),
        ("A3", make_andrasfai(3)),
    ]
    for nm, (A, w, pt) in test_graphs:
        pv = density_vec_3col_fast(A, w, pt, 6, s6)
        assert abs(pv.sum() - 1.0) < 1e-12
        min_ev = 1e9
        for bname, dim, g_arr, t_arr, v_arr in psd_blocks:
            tri_vals = np.zeros(dim * (dim + 1) // 2)
            np.add.at(tri_vals, t_arr, pv[g_arr] * v_arr)
            M = np.zeros((dim, dim))
            idx = 0
            for j in range(dim):
                for i in range(j + 1):
                    val = tri_vals[idx] if i == j else tri_vals[idx] / math.sqrt(2.0)
                    M[i, j] = M[j, i] = val
                    idx += 1
            ev = float(np.min(np.linalg.eigvalsh(M)))
            if ev < min_ev:
                min_ev = ev
        print(f"  Verify PSD on {nm:8s}: min_eig = {min_ev:+.3e}", flush=True)
        assert min_ev > -1e-12, f"PSD CHECK FAILED on {nm}: {min_ev}"

    data = {
        "all_g": all_g, "all_s": all_s,
        "sub2": sub2, "sub3": sub3, "sub4": sub4, "sub5": sub5,
        "psd_blocks": psd_blocks,
    }
    with open(CACHE_PATH, "wb") as f:
        pickle.dump(data, f, protocol=pickle.HIGHEST_PROTOCOL)
    print(f"Saved cache to {CACHE_PATH} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    build_and_cache()
