r"""
Test AVERAGED (zero-sorting, polynomial-friendly!) inequalities for:
  1. 2v (N(u) U N(u') for u, u' in C_i, with various weights: uniform, non-twin, size-weighted)
  2. edge (S1(uv) = N(v) U (B \ N_B(u)) for uv in E(A, B))
  3. Unconditional Fractional Rounding polynomial: p = 1/2 + lam*(1-s), q = 1/2 - lam*s!
     Check what lam = 0.5 (and lam = 0.65 when s in [0.23, 0.77]) gives on C5, Petersen, Andrasfai, and SA!
  4. Direct check of whether a FINITE set of purely averaged (flag-algebra-expressible!)
     polynomials on 3-colored TF graphs ALREADY kills all graphs with E0 > 0.02!
"""
import numpy as np

def make_c5():
    A = np.zeros((5, 5), dtype=float)
    for i in range(5): A[i, (i+1)%5] = A[(i+1)%5, i] = 1.0
    return A, np.full(5, 0.2), np.array([0, 1, 0, 1, 2])

def make_petersen():
    import itertools
    verts = list(itertools.combinations(range(5), 2))
    A = np.array([[1.0 if set(verts[i]).isdisjoint(verts[j]) else 0.0 for j in range(10)] for i in range(10)])
    part = np.zeros(10, dtype=int)
    rem = [i for i in range(10) if 0 not in verts[i]]
    used = set()
    for i in rem:
        if i in used: continue
        for j in rem:
            if A[i, j] > 0.5:
                part[i] = 1; part[j] = 2; used.add(i); used.add(j); break
    return A, np.full(10, 0.1), part

def make_andrasfai(k):
    n = 3*k - 1
    A = np.zeros((n, n), dtype=float)
    for i in range(n):
        for d in range(k, 2*k):
            A[i, (i+d)%n] = 1.0
    # 3-coloring of Andrasfai(k):
    # {0..k-1} is independent (size k), {k..2k-1} is independent (size k), {2k..3k-2} is independent (size k-1)
    part = np.array([0]*k + [1]*k + [2]*(k-1))
    return A, np.full(n, 1.0/n), part

def eval_averaged_families(A, w, part):
    """Evaluate purely averaged (polynomial-compatible!) upper bounds on E0 = min_{|S|=0.5} e(S)."""
    n = len(w)
    W = np.outer(w, w)
    AW = A * W
    e_tot = 0.5 * float(np.sum(AW))
    deg = A @ w
    cls_idx = [np.where(part == c)[0] for c in range(3)]
    cls_w = [float(np.sum(w[idx])) for idx in cls_idx]
    cls_e = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            if i != j:
                cls_e[i, j] = float(np.sum(AW[np.ix_(cls_idx[i], cls_idx[j])]))

    bounds = {}

    # 1. F1_avg (exact 3-vertex): for each (i, j), E0 <= (0.5 - w_i) * e(i, j) / w_j
    f1_vals = []
    for i in range(3):
        for j in range(3):
            if i != j and cls_w[j] > 1e-12 and cls_w[i] < 0.5:
                f1_vals.append((0.5 - cls_w[i]) * cls_e[i, j] / cls_w[j])
    bounds["F1"] = min(f1_vals) if f1_vals else 1.0

    # 2. Thm 4 avg (exact 4-vertex): for each i, E_{u in C_i}[(0.5 - d(u)) e(j,k) / (1 - w_i - d(u))] -> ratio of expectations
    thm4_vals = []
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        num = 0.0; den = 0.0
        for u in cls_idx[i]:
            num += w[u] * (0.5 - deg[u]) * cls_e[j, k]
            den += w[u] * (1.0 - cls_w[i] - deg[u])
        if den > 1e-12:
            thm4_vals.append(num / den)
    bounds["Thm4_avg"] = min(thm4_vals) if thm4_vals else 1.0

    # 3. Edge S1(uv) = N(v) U (C_j \ N_{C_j}(u)) for uv in E(C_i, C_j):
    # Compute EXACT averaged trim/extend bound AND smooth fractional rounding bound!
    # For each edge uv in E(C_i, C_j):
    #   S = N(v) U (C_j \ N_{C_j}(u)), size s = d(v) + w_j - d_{C_j}(u)
    #   e(S) = e(N(v), C_j \ N_{C_j}(u))
    #   Notice: if s >= 0.5, E0 <= e(S) / (4 s^2)  [or linear: E0 <= e(S) / (4s - 1)]
    #   If s < 0.5, extend S into C_k \ N_{C_k}(v) (indep!) or C_i \ N_{C_i}(v) (indep!) or N_{C_j}(u) (indep!):
    #   Wait: N_{C_j}(u) is disjoint from S and INDEPENDENT, and S U N_{C_j}(u) = N(v) U C_j (size d(v) + w_j)!
    #   Let's check BOTH:
    #   (a) Exact per-edge best extension/trim (averaged over edges uv in E(C_i, C_j), and worst-case over ordered pairs (i,j))
    #   (b) Purely polynomial unconditional fractional rounding with lam = 0.5 (and lam = 0.7 if valid):
    #       x_v = p = 0.5 + lam*(1-s) on S, q = 0.5 - lam*s outside S!
    edge_avg_exact = 1.0
    edge_poly5 = 1.0
    edge_lin_trim = 1.0
    for i in range(3):
        for j in range(3):
            if i == j: continue
            k = 3 - i - j
            # Directed edges u in C_i, v in C_j
            tot_ew = 0.0
            sum_exact = 0.0
            sum_poly5 = 0.0
            num_lin = 0.0; den_lin = 0.0
            for u in cls_idx[i]:
                for v in cls_idx[j]:
                    if A[u, v] < 0.5: continue
                    ew = w[u] * w[v]
                    tot_ew += ew
                    # S indicator
                    in_S = np.zeros(n)
                    in_S[A[v] > 0.5] = 1.0
                    in_S[cls_idx[j]] = 1.0 - A[u, cls_idx[j]]
                    s = float(np.dot(w, in_S))
                    e_S = 0.5 * float(in_S @ AW @ in_S)
                    # Unconditional polynomial lam=0.5
                    p = 1.0 - 0.5 * s; q = 0.5 * (1.0 - s)
                    x = q + (p - q) * in_S
                    e_poly5 = 0.5 * float(x @ AW @ x)
                    sum_poly5 += ew * e_poly5
                    # Exact trim/extend
                    if s >= 0.5:
                        val_ex = e_S * (0.5 / s)**2
                        num_lin += ew * e_S
                        den_lin += ew * (4*s - 1)
                    else:
                        # extend into best single color class remainder (independent!)
                        best_ex = 1.0
                        for rem_c in range(3):
                            rem_mask = np.zeros(n)
                            rem_mask[cls_idx[rem_c]] = 1.0 - in_S[cls_idx[rem_c]]
                            r_sz = float(np.dot(w, rem_mask))
                            if r_sz >= 0.5 - s - 1e-12 and r_sz > 1e-12:
                                frac = (0.5 - s) / r_sz
                                x2 = in_S + frac * rem_mask
                                best_ex = min(best_ex, 0.5 * float(x2 @ AW @ x2))
                        # also uniform extend into V\S
                        x_u = in_S + ((0.5 - s)/(1.0 - s)) * (1.0 - in_S)
                        best_ex = min(best_ex, 0.5 * float(x_u @ AW @ x_u))
                        val_ex = best_ex
                    sum_exact += ew * val_ex
            if tot_ew > 1e-12:
                edge_avg_exact = min(edge_avg_exact, sum_exact / tot_ew)
                edge_poly5 = min(edge_poly5, sum_poly5 / tot_ew)
                if den_lin > 1e-12:
                    edge_lin_trim = min(edge_lin_trim, num_lin / den_lin)
    bounds["edge_avg_exact"] = edge_avg_exact
    bounds["edge_poly5"] = edge_poly5

    # 4. 2v: U(u, u') = N(u) U N(u') for u, u' in C_i!
    # Check weighting: (a) uniform on u != u' (or all pairs), (b) weighted by (s - 0.5)_+ or (1 - overlap)!
    # Notice: N(u) U N(u') is a subset of C_j U C_k!
    # EVEN BETTER: if |N(u) U N(u')| < 0.5, extend into C_i (indep!) or C_j\U (indep!) or C_k\U (indep!).
    # Wait: what is the EXACT average when weighted by (w_u w_u' * (1 - adj_twin))?
    # Pure flag-algebra polynomial weights on (u, u') in C_i^2:
    #   w_unif = 1
    #   w_disj = 1[u, u' non-twin] -> in graphon, overlap is codeg(u, u') = |N(u) cap N(u')|!
    #   Look! Weight by (d(u) + d(u') - 2*codeg(u,u')) = symmetric difference |N(u) \Delta N(u')|! (1-vertex linear weight!)
    #   OR weight by 1[x in N(u) \ N(u')]!
    v2_unif = 1.0
    v2_symdiff = 1.0
    v2_poly5 = 1.0
    v2_min_pair = 1.0
    for i in range(3):
        tot_u = 0.0; sum_u = 0.0
        tot_sd = 0.0; sum_sd = 0.0
        sum_p5 = 0.0
        for u in cls_idx[i]:
            for u2 in cls_idx[i]:
                pw = w[u] * w[u2]
                in_U = np.maximum(A[u], A[u2])
                s = float(np.dot(w, in_U))
                e_U = 0.5 * float(in_U @ AW @ in_U)
                codeg = float(np.dot(w, A[u] * A[u2]))
                sd = deg[u] + deg[u2] - 2.0 * codeg  # symmetric difference size!

                if s >= 0.5:
                    val = e_U * (0.5 / s)**2
                else:
                    best_ex = 1.0
                    for rem_c in range(3):
                        rem_mask = np.zeros(n)
                        rem_mask[cls_idx[rem_c]] = 1.0 - in_U[cls_idx[rem_c]]
                        r_sz = float(np.dot(w, rem_mask))
                        if r_sz >= 0.5 - s - 1e-12 and r_sz > 1e-12:
                            x2 = in_U + ((0.5 - s) / r_sz) * rem_mask
                            best_ex = min(best_ex, 0.5 * float(x2 @ AW @ x2))
                    x_u = in_U + ((0.5 - s)/(1.0 - s)) * (1.0 - in_U)
                    best_ex = min(best_ex, 0.5 * float(x_u @ AW @ x_u))
                    val = best_ex
                v2_min_pair = min(v2_min_pair, val)
                tot_u += pw; sum_u += pw * val
                tot_sd += pw * sd; sum_sd += pw * sd * val
                # poly5
                p = 1.0 - 0.5*s; q = 0.5*(1.0 - s)
                xp = q + (p - q) * in_U
                sum_p5 += pw * sd * (0.5 * float(xp @ AW @ xp))
        if tot_u > 1e-12: v2_unif = min(v2_unif, sum_u / tot_u)
        if tot_sd > 1e-12:
            v2_symdiff = min(v2_symdiff, sum_sd / tot_sd)
            v2_poly5 = min(v2_poly5, sum_p5 / tot_sd)
    bounds["2v_unif"] = v2_unif
    bounds["2v_symdiff"] = v2_symdiff
    bounds["2v_sd_poly5"] = v2_poly5
    bounds["2v_min"] = v2_min_pair

    # 5. Also check C_i U N_{C_j}(w) (1-vertex! w in C_k) — BOTH averaged and exact min!
    t5b_avg = 1.0; t5b_min = 1.0
    for i in range(3):
        for j in range(3):
            if i == j: continue
            k = 3 - i - j
            tot_w = 0.0; sum_w = 0.0
            for v in cls_idx[k]:
                in_S = np.zeros(n)
                in_S[cls_idx[i]] = 1.0
                in_S[cls_idx[j]] = A[v, cls_idx[j]]
                s = float(np.dot(w, in_S))
                e_S = 0.5 * float(in_S @ AW @ in_S)
                if s >= 0.5:
                    val = e_S * (0.5 / s)**2
                else:
                    best_ex = 1.0
                    for rem_c in (j, k):
                        rem_mask = np.zeros(n)
                        rem_mask[cls_idx[rem_c]] = 1.0 - in_S[cls_idx[rem_c]]
                        r_sz = float(np.dot(w, rem_mask))
                        if r_sz >= 0.5 - s - 1e-12 and r_sz > 1e-12:
                            x2 = in_S + ((0.5 - s) / r_sz) * rem_mask
                            best_ex = min(best_ex, 0.5 * float(x2 @ AW @ x2))
                    val = best_ex
                t5b_min = min(t5b_min, val)
                tot_w += w[v]; sum_w += w[v] * val
            if tot_w > 1e-12:
                t5b_avg = min(t5b_avg, sum_w / tot_w)
    bounds["T5b_avg"] = t5b_avg
    bounds["T5b_min"] = t5b_min
    return bounds

if __name__ == "__main__":
    for name, (A, w, part) in [
        ("C5", make_c5()),
        ("Petersen", make_petersen()),
        ("Andrasfai_3", make_andrasfai(3)),
        ("Andrasfai_4", make_andrasfai(4)),
        ("Andrasfai_5", make_andrasfai(5)),
    ]:
        b = eval_averaged_families(A, w, part)
        s = " ".join(f"{k}={v:.5f}" for k, v in b.items())
        print(f"{name:12s}: {s}")

    # Quick SA trying to maximize min(F1, Thm4_avg, T5b_avg, edge_avg_exact, 2v_symdiff) on (5,5,5) with alpha<=0.4!
    rng = np.random.default_rng(42)
    n = 15
    part = np.array([0]*5 + [1]*5 + [2]*5)
    # Start from Petersen-like or random TF
    best_overall = 0.0
    best_b = None
    for trial in range(6):
        A = np.zeros((n, n))
        # random greedy TF
        pairs = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j]]
        rng.shuffle(pairs)
        for i, j in pairs:
            if np.dot(A[i], A[j]) == 0:
                A[i, j] = A[j, i] = 1.0
        w = np.full(n, 1.0/n)
        def score(A_m, w_v):
            if np.max(A_m @ w_v) > 0.4001: return -1.0, {}
            for c in range(3):
                if np.sum(w_v[part == c]) > 0.4001: return -1.0, {}
            b = eval_averaged_families(A_m, w_v, part)
            val = min(b["F1"], b["Thm4_avg"], b["T5b_avg"], b["edge_avg_exact"], b["2v_symdiff"])
            return val, b
        cur, cur_b = score(A, w)
        for step in range(400):
            T = 0.002 * (0.01 ** (step / 400.0))
            if rng.random() < 0.5:
                # flip edge
                i, j = pairs[rng.integers(len(pairs))]
                A2 = A.copy()
                if A2[i, j] > 0.5:
                    A2[i, j] = A2[j, i] = 0.0
                else:
                    if np.dot(A2[i], A2[j]) == 0:
                        A2[i, j] = A2[j, i] = 1.0
                    else:
                        continue
                nw, nb = score(A2, w)
                if nw > cur or (nw > 0 and rng.random() < np.exp((nw - cur) / T)):
                    A, cur, cur_b = A2, nw, nb
            else:
                w2 = w.copy()
                i, j = rng.integers(n), rng.integers(n)
                delta = rng.uniform(-0.02, 0.02)
                if w2[i] + delta > 0.005 and w2[j] - delta > 0.005:
                    w2[i] += delta; w2[j] -= delta
                    nw, nb = score(A, w2)
                    if nw > cur or (nw > 0 and rng.random() < np.exp((nw - cur) / T)):
                        w, cur, cur_b = w2, nw, nb
            if cur > best_overall:
                best_overall = cur; best_b = cur_b
    print(f"\nSA max min(F1, Thm4_avg, T5b_avg, edge_avg_exact, 2v_symdiff) on (5,5,5) cap=0.4: {best_overall:.6f}")
    if best_b:
        print("  At SA best:", " ".join(f"{k}={v:.5f}" for k, v in best_b.items()))
