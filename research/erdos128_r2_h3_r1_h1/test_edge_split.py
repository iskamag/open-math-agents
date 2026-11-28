import numpy as np
from test_q_partition import complete_maximal
from diagnose_F3 import andrasfai, color3, eval_detailed

def eval_edge_split(A, w, part):
    """PURELY ZERO-SORTING edge-based split for every edge uv in E(C_i, C_j):
    A1 = N_{Ci}(v), A0 = Ci \ A1
    B1 = N_{Cj}(u), B0 = Cj \ B1
    Cu = N_{Ck}(u), Cv = N_{Ck}(v), C0 = Ck \ (Cu U Cv)
    S1 = A1 U B0 U Cv  (internal edges: e(A1, B0) + e(B0, Cv))
    S2 = A0 U B1 U Cu  (internal edges: e(A0, B1) + e(A0, Cu))
    Note: S1, S2, C0 partition V!
    Also check:
      - balanced uniform split of C0 into S1, S2 (when |S1|<=0.5 and |S2|<=0.5),
      - uniform trimming of whichever of S1, S2 has size > 0.5 (deleting random fraction of A1, B0, or Cv!),
      - AND greedy/uniform bipartition D2(uv) putting each w in C0 on cheaper side!
    """
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]
    deg = A @ w

    best_half_nosort = 1e9
    best_hsum_nosort = 1e9
    best_d2_edge = 1e9
    # Also compute edge-averaged value over ALL edges!
    # Wait: test min over edges first!
    for k in range(3):
        i, j = [c for c in range(3) if c != k]
        idx_i = np.where(C[i])[0]
        idx_j = np.where(C[j])[0]
        for u in idx_i:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            B1 = C[j] & nu; B0 = C[j] & (~nu)
            Cu = C[k] & nu
            for v in idx_j:
                if w[v] <= 1e-9 or A[u, v] < 0.5: continue
                nv = A[v] > 0.5
                A1 = C[i] & nv; A0 = C[i] & (~nv)
                Cv = C[k] & nv
                C0 = C[k] & (~nu) & (~nv)

                wA1 = float(np.sum(w[A1])); wA0 = W[i] - wA1
                wB1 = float(np.sum(w[B1])); wB0 = W[j] - wB1
                wCu = float(np.sum(w[Cu])); wCv = float(np.sum(w[Cv]))
                wC0 = W[k] - wCu - wCv

                wS1 = wA1 + wB0 + wCv
                wS2 = wA0 + wB1 + wCu

                eA1B0 = float((w * A1) @ (A @ (w * B0)))
                eB0Cv = float((w * B0) @ (A @ (w * Cv)))
                eA0B1 = float((w * A0) @ (A @ (w * B1)))
                eA0Cu = float((w * A0) @ (A @ (w * Cu)))
                eS1 = eA1B0 + eB0Cv
                eS2 = eA0B1 + eA0Cu

                # D2 bound: put each x in C0 on cheaper side of S1 vs S2
                c0_idx = np.where(C0)[0]
                if len(c0_idx) > 0:
                    d_S1 = A[c0_idx] @ (w * (A1 | B0))
                    d_S2 = A[c0_idx] @ (w * (A0 | B1))
                    d2_uv = eS1 + eS2 + float(np.sum(w[c0_idx] * np.minimum(d_S1, d_S2)))
                else:
                    d2_uv = eS1 + eS2
                best_d2_edge = min(best_d2_edge, d2_uv)

                # Case 1: Both |S1| <= 0.5 and |S2| <= 0.5 -> split C0 UNIFORMLY between S1 and S2!
                if wS1 <= 0.5 + 1e-12 and wS2 <= 0.5 + 1e-12:
                    if wC0 > 1e-12:
                        p1 = (0.5 - wS1) / wC0
                        p2 = (0.5 - wS2) / wC0
                        eC0_S1 = float((w * C0) @ (A @ (w * (A1 | B0))))
                        eC0_S2 = float((w * C0) @ (A @ (w * (A0 | B1))))
                        v1 = eS1 + p1 * eC0_S1
                        v2 = eS2 + p2 * eC0_S2
                    else:
                        v1, v2 = eS1, eS2
                    best_half_nosort = min(best_half_nosort, v1, v2)
                    best_hsum_nosort = min(best_hsum_nosort, 0.5 * (v1 + v2))

                # Case 2: |S1| > 0.5 -> trim S1 to 0.5 uniformly from ONE of its 3 parts (A1, B0, or Cv)!
                if wS1 >= 0.5 - 1e-12:
                    ex = wS1 - 0.5
                    if wB0 >= ex and wB0 > 1e-12:
                        # shrink B0 by factor (wB0 - ex)/wB0 -> ALL edges of S1 scale by that factor!!
                        # WAIT A SECOND!! B0 touches EVERY edge in S1 (both e(A1,B0) and e(B0,Cv))!!
                        best_half_nosort = min(best_half_nosort, ((wB0 - ex) / wB0) * eS1)
                    if wA1 >= ex and wA1 > 1e-12:
                        best_half_nosort = min(best_half_nosort, ((wA1 - ex) / wA1) * eA1B0 + eB0Cv)
                    if wCv >= ex and wCv > 1e-12:
                        best_half_nosort = min(best_half_nosort, eA1B0 + ((wCv - ex) / wCv) * eB0Cv)
                    # Also if |S1| > 0.5, S2 U C0 has size < 0.5, wait: what if we delete ALL of B0?
                    if wA1 + wCv >= 0.5 - 1e-12:
                        best_half_nosort = 0.0  # A1 U Cv is an INDEPENDENT SET of size >= 0.5!
                # Also check extending S2 by C0 + part of B0 (or A1, Cv)!
                if wS2 >= 0.5 - 1e-12:
                    ex = wS2 - 0.5
                    if wA0 >= ex and wA0 > 1e-12:
                        # A0 touches EVERY edge in S2 (both e(A0,B1) and e(A0,Cu))!!
                        best_half_nosort = min(best_half_nosort, ((wA0 - ex) / wA0) * eS2)
                    if wB1 >= ex and wB1 > 1e-12:
                        best_half_nosort = min(best_half_nosort, ((wB1 - ex) / wB1) * eA0B1 + eA0Cu)
                    if wCu >= ex and wCu > 1e-12:
                        best_half_nosort = min(best_half_nosort, eA0B1 + ((wCu - ex) / wCu) * eA0Cu)
                    if wB1 + wCu >= 0.5 - 1e-12:
                        best_half_nosort = 0.0

                # Case 3: |S1| > 0.5 -> ALSO extend S2 (which has size < 0.5) by ALL of C0 (if |S2 U C0| <= 0.5) + uniform from B0/A1/Cv!
                # Even simpler: S2 U (uniform of A1 U Cv)? No, S2 = A0 U B1 U Cu; adding from A1 keeps A independent, only adds edges to B1 U Cu!
                if wS2 <= 0.5 + 1e-12:
                    rem = 0.5 - wS2
                    # Extend S2 into A1 (only adds edges to B1 U Cu!)
                    if wA1 >= rem - 1e-12 and wA1 > 1e-12:
                        eA1_B1Cu = float((w * A1) @ (A @ (w * (B1 | Cu))))
                        best_half_nosort = min(best_half_nosort, eS2 + (rem / wA1) * eA1_B1Cu)
                    # Extend S2 into C0 (only adds edges to A0 U B1!)
                    if wC0 >= rem - 1e-12 and wC0 > 1e-12:
                        eC0_S2 = float((w * C0) @ (A @ (w * (A0 | B1))))
                        best_half_nosort = min(best_half_nosort, eS2 + (rem / wC0) * eC0_S2)
                if wS1 <= 0.5 + 1e-12:
                    rem = 0.5 - wS1
                    if wB1 >= rem - 1e-12 and wB1 > 1e-12:
                        eB1_A1Cv = float((w * B1) @ (A @ (w * (A1 | Cv))))
                        best_half_nosort = min(best_half_nosort, eS1 + (rem / wB1) * eB1_A1Cv)
                    if wC0 >= rem - 1e-12 and wC0 > 1e-12:
                        eC0_S1 = float((w * C0) @ (A @ (w * (A1 | B0))))
                        best_half_nosort = min(best_half_nosort, eS1 + (rem / wC0) * eC0_S1)

    return best_half_nosort, best_hsum_nosort, best_d2_edge

if __name__ == "__main__":
    import itertools
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    for name, G in [("C5", C5), ("Petersen", P), ("A_3", andrasfai(3)), ("A_4", andrasfai(4)), ("A_5", andrasfai(5))]:
        n = len(G); w = np.ones(n)/n; part = color3(G)
        bh, bhs, bd2 = eval_edge_split(G, w, part)
        print(f"{name:8s}: edge_nosort={bh:.5f}, hsum={bhs:.5f}, d2_edge={bd2:.5f}")

    # Adversarial SA attacking ONLY ZERO-SORTING edge_nosort (no F1, no Y_u, no X_u, NO SORTING ANYWHERE!)
    for sizes in [(4,4,4), (5,5,5), (6,6,6)]:
        na, nb, nc = sizes; n = na+nb+nc
        part = [0]*na + [1]*nb + [2]*nc
        best_v = -1.0; best_st = None
        for seed in range(6):
            rng = np.random.default_rng(seed * 809 + n * 41)
            A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
            w = np.ones(n) / n
            def get_sc(A, w):
                bh, bhs, bd2 = eval_edge_split(A, w, part)
                C = [np.asarray(part) == k for k in range(3)]
                mc = max(float(np.sum(w[C[k]])) for k in range(3))
                md = float(np.max(A @ w))
                pen = max(0.0, mc - 0.40) + max(0.0, md - 0.40)
                return bh - 0.5 * pen, bh, max(mc, md)
            sc, v, p = get_sc(A, w)
            if p <= 0.401 and v > best_v: best_v = v; best_st = (A.copy(), w.copy())
            for step in range(800):
                T = 0.0025 * (0.01 ** (step / 800))
                if rng.random() < 0.4:
                    non_edges = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
                    if not non_edges: continue
                    i, j = non_edges[rng.integers(len(non_edges))]
                    A2 = A.copy(); A2[i, j] = A2[j, i] = 1
                    common = np.where((A2[i] == 1) & (A2[j] == 1))[0]
                    for k in common:
                        if rng.random() < 0.5: A2[i, k] = A2[k, i] = 0
                        else: A2[j, k] = A2[k, j] = 0
                    A2 = complete_maximal(A2, part, rng)
                    w2 = w
                else:
                    A2 = A; w2 = w.copy()
                    i, j = rng.choice(n, size=2, replace=False)
                    delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.75 * step / 800)
                    delta = max(-w2[i], min(w2[j], delta))
                    w2[i] += delta; w2[j] -= delta
                sc2, v2, p2 = get_sc(A2, w2)
                if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                    A, w, sc, v = A2, w2, sc2, v2
                    if p2 <= 0.401 and v2 > best_v: best_v = v2; best_st = (A2.copy(), w2.copy())
        bA, bw = best_st
        bh, bhs, bd2 = eval_edge_split(bA, bw, part)
        ed = 0.5 * float(bw @ (bA @ bw))
        cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
        print(f"Attack edge_nosort {sizes}: max={best_v:.6f} | hsum={bhs:.5f} d2_edge={bd2:.5f} | e={ed:.5f} cls={np.round(cs,3)}")
