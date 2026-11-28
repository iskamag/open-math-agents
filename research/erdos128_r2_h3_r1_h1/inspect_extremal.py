import numpy as np
from test_q_partition import eval_q_bounds, complete_maximal
from diagnose_F3 import eval_detailed, andrasfai, color3

def eval_nbhd_f1(A, w, part):
    """PURELY ALGEBRAIC (NO SORTING!) bound from A U N_B(w) (using triangle-freeness e(N_A(w), N_B(w))=0):
    For every w in C[k], pick A = C[i] and fill (0.5 - W[i]) first from N_{C[j]}(w), then uniformly from C[j] \ N_{C[j]}(w).
    Also bound e(C[i], N_{C[j]}(w)) using ACTUAL e(C[i], N_{C[j]}(w)) AND its TF upper bound d_j(w) * (W[i] - d_i(w))."""
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]

    exact_nbhd = 1e9
    tf_nbhd = 1e9
    for k in range(3):
        for i in range(3):
            if i == k: continue
            j = 3 - i - k
            if W[i] > 0.5 + 1e-12 or W[i] + W[j] < 0.5 - 1e-12:
                continue
            rem = 0.5 - W[i]
            eij = float((w * C[i]) @ (A @ (w * C[j])))
            for u in np.where(C[k])[0]:
                if w[u] <= 1e-9: continue
                nu = A[u] > 0.5
                Nj = C[j] & nu
                Ni = C[i] & nu
                dj = float(np.sum(w[Nj]))
                di = float(np.sum(w[Ni]))
                e_i_Nj = float((w * C[i]) @ (A @ (w * Nj)))
                tf_cap = dj * (W[i] - di)
                if dj >= rem - 1e-12 and dj > 1e-12:
                    exact_nbhd = min(exact_nbhd, (rem / dj) * e_i_Nj)
                    tf_nbhd = min(tf_nbhd, rem * (W[i] - di))
                elif W[j] - dj > 1e-12:
                    # take all of Nj + random (rem - dj) from C[j] \ Nj
                    alpha_r = (rem - dj) / (W[j] - dj)
                    exact_nbhd = min(exact_nbhd, e_i_Nj + alpha_r * (eij - e_i_Nj))
                    # Note (1 - alpha_r) = (W[i] + W[j] - 0.5) / (W[j] - dj) >= 0!
                    tf_nbhd = min(tf_nbhd, (1.0 - alpha_r) * tf_cap + alpha_r * eij)
    return exact_nbhd, tf_nbhd

# Test on classic graphs + SA attack on min(f1_avg, 4L, exact_nbhd, q_min) (ALL NO-SORTING!)
if __name__ == "__main__":
    import itertools
    verts = list(itertools.combinations(range(5), 2))
    P = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    C5 = np.array([[1 if (i-j)%5 in (1,4) else 0 for j in range(5)] for i in range(5)])
    for name, G in [("C5", C5), ("Petersen", P), ("A_3", andrasfai(3)), ("A_4", andrasfai(4)), ("A_5", andrasfai(5))]:
        n = len(G); w = np.ones(n)/n; part = color3(G)
        en, tn = eval_nbhd_f1(G, w, part)
        print(f"{name:8s}: exact_nbhd={en:.5f}, tf_nbhd={tn:.5f}")

    # Attack min(f1_avg, 4L, exact_nbhd, q_min) vs min(f1_avg, 4L, tf_nbhd, q_min)
    for mode in ["exact_nbhd+q", "tf_nbhd+q"]:
        na, nb, nc = 5, 5, 5
        n = 15
        part = [0]*na + [1]*nb + [2]*nc
        best_val = -1.0; best_st = None
        for seed in range(6):
            rng = np.random.default_rng(seed * 509 + hash(mode) % 997)
            A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
            w = np.ones(n) / n
            def get_sc(A, w):
                dq = eval_q_bounds(A, w, part)
                en, tn = eval_nbhd_f1(A, w, part)
                v = min(dq["f1_avg"], dq["4L"], en if mode == "exact_nbhd+q" else tn, dq["q_min"])
                C = [np.asarray(part) == k for k in range(3)]
                mc = max(float(np.sum(w[C[k]])) for k in range(3))
                md = float(np.max(A @ w))
                pen = max(0.0, mc - 0.40) + max(0.0, md - 0.40)
                return v - 0.5 * pen, v, max(mc, md)
            sc, v, p = get_sc(A, w)
            if p <= 0.401 and v > best_val: best_val = v; best_st = (A.copy(), w.copy())
            for step in range(900):
                T = 0.0025 * (0.01 ** (step / 900))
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
                    delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.75 * step / 900)
                    delta = max(-w2[i], min(w2[j], delta))
                    w2[i] += delta; w2[j] -= delta
                sc2, v2, p2 = get_sc(A2, w2)
                if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                    A, w, sc, v = A2, w2, sc2, v2
                    if p2 <= 0.401 and v2 > best_val: best_val = v2; best_st = (A2.copy(), w2.copy())
        bA, bw = best_st
        dq = eval_q_bounds(bA, bw, part)
        dd = eval_detailed(bA, bw, part)
        en, tn = eval_nbhd_f1(bA, bw, part)
        ed = 0.5 * float(bw @ (bA @ bw))
        cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
        print(f"Attack {mode:14s}: max={best_val:.6f} | f1a={dq['f1_avg']:.5f} 4L={dq['4L']:.5f} en={en:.5f} tn={tn:.5f} qm={dq['q_min']:.5f} | F1+XY={dd['F1+XY']:.5f} e={ed:.5f} cls={np.round(cs,3)}")
