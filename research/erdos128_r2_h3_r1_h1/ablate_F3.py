import numpy as np

def min_subset_given_fixed(A, w, fixed_mask, pool_mask):
    W_f = float(np.sum(w[fixed_mask]))
    if W_f > 0.5 + 1e-12:
        return 1e9
    rem = 0.5 - W_f
    if float(np.sum(w[pool_mask])) < rem - 1e-12:
        return 1e9
    deg_fixed = A @ (w * fixed_mask)
    pool_idx = np.where(pool_mask)[0]
    order = pool_idx[np.argsort(deg_fixed[pool_idx])]
    x = np.where(fixed_mask, w, 0.0)
    for i in order:
        if rem <= 1e-14:
            break
        take = min(w[i], rem)
        x[i] = take
        rem -= take
    return 0.5 * float(x @ (A @ x))

def eval_ablations(A, w, part):
    n = len(w)
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]
    deg = A @ w

    # 0) Pure_XY: ONLY Y_u = N(u) + cheapest from Ci, X_u = (B0 U C0) + cheapest from Ci, and B0+C0'/C0+B0'
    pure_XY = 1e9
    # 1) Pure_Y_only: ONLY Y_u = N(u) + cheapest from Ci
    pure_Y = 1e9
    # 2) Greedy_bip_trim: For each u in Ci, form greedy bipartition Y* = N(u) U A0*, X* = (B0 U C0) U A1*,
    #    take UNIFORM random trim of the larger side (NO sorting inside A0* or A1*!)
    greedy_bip = 1e9
    # 3) Pure_XY_plus_F1: Pure_XY + F1 (2-color Ci + cheapest Cj)
    f1 = 1e9
    for i in range(3):
        for j in range(3):
            if i == j: continue
            v = min_subset_given_fixed(A, w, C[i], C[j])
            if v < f1: f1 = v
    # 4) F1_avg_plus_greedy_bip: UNIFORM 2-color + greedy_bip + 4-line bound (NO sorting anywhere!)
    f1_avg = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        eij = float((w * C[i]) @ (A @ (w * C[j])))
        eik = float((w * C[i]) @ (A @ (w * C[k])))
        ejk = float((w * C[j]) @ (A @ (w * C[k])))
        if W[i] <= 0.5 and W[i] + W[j] >= 0.5 and W[j] > 1e-12:
            f1_avg = min(f1_avg, (0.5 - W[i]) / W[j] * eij)
        if W[i] <= 0.5 and W[i] + W[k] >= 0.5 and W[k] > 1e-12:
            f1_avg = min(f1_avg, (0.5 - W[i]) / W[k] * eik)

    four_line = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        ejk = float((w * C[j]) @ (A @ (w * C[k])))
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            du = float(deg[u])
            B1 = C[j] & nu; B0 = C[j] & (~nu)
            C1 = C[k] & nu; C0 = C[k] & (~nu)

            if du < 0.5 - 1e-12 and 1.0 - W[i] - du > 1e-12:
                four_line = min(four_line, ejk * (0.5 - du) / (1.0 - W[i] - du))

            # Y_u
            vy = min_subset_given_fixed(A, w, B1 | C1, C[i])
            if vy < pure_Y: pure_Y = vy
            if vy < pure_XY: pure_XY = vy
            # X_u
            vx = min_subset_given_fixed(A, w, B0 | C0, C[i])
            if vx < pure_XY: pure_XY = vx
            # B0+C0' and C0+B0'
            vb = min_subset_given_fixed(A, w, B0, C0)
            vc = min_subset_given_fixed(A, w, C0, B0)
            pure_XY = min(pure_XY, vb, vc)

            # Greedy bipartition trim (NO sorting!)
            common = A @ (w * nu)  # |N(x) cap N(u)|
            A0s = C[i] & (2.0 * common <= deg + 1e-12)
            A1s = C[i] & (~A0s)
            wA0 = float(np.sum(w[A0s]))
            wA1 = float(np.sum(w[A1s]))
            wB0 = float(np.sum(w[B0]))
            wC0 = float(np.sum(w[C0]))
            eB0C0 = float((w * B0) @ (A @ (w * C0)))
            if du <= 0.5 and du + wA0 >= 0.5 - 1e-12 and wA0 > 1e-12:
                eY = float(np.sum(w[A0s] * common[A0s]))
                greedy_bip = min(greedy_bip, (0.5 - du) / wA0 * eY)
            if wB0 + wC0 <= 0.5 and wB0 + wC0 + wA1 >= 0.5 - 1e-12 and wA1 > 1e-12:
                eX_cross = float(np.sum(w[A1s] * (deg[A1s] - common[A1s])))
                greedy_bip = min(greedy_bip, eB0C0 + (0.5 - wB0 - wC0) / wA1 * eX_cross)
            if wB0 + wC0 >= 0.5 - 1e-12:
                if wB0 <= 0.5 and wC0 > 1e-12:
                    greedy_bip = min(greedy_bip, (0.5 - wB0) / wC0 * eB0C0)
                if wC0 <= 0.5 and wB0 > 1e-12:
                    greedy_bip = min(greedy_bip, (0.5 - wC0) / wB0 * eB0C0)

    # 5) Pure_Bip_Half: Wait — what about taking the BETTER side of greedy bipartition WITHOUT even checking sizes,
    #    i.e., min(e(Y*), e(X*))? No, the smaller side has size < 0.5.
    #    What about min over ALL u in V of the exact 0.5-balanced (X_u, Y_u) sum / 2?!
    #    That's >= pure_XY! Let's check exact_balanced_half_sum = min_{u} 0.5 * min_{|A0|=0.5-d(u)} (e(X_u) + e(Y_u))!
    bal_half = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            du = float(deg[u])
            B0 = C[j] & (~nu); C0 = C[k] & (~nu)
            if du <= 0.5 and W[i] + du >= 0.5 - 1e-12:
                # choose A0 of weight (0.5 - du) minimizing sum_{x in A0} (2*common[x] - deg[x])
                common = A @ (w * nu)
                diff = 2.0 * common - deg
                idx = np.where(C[i])[0]
                order = idx[np.argsort(diff[idx])]
                rem = 0.5 - du
                eB0C0 = float((w * B0) @ (A @ (w * C0)))
                tot = eB0C0
                for x in order:
                    take = min(w[x], rem)
                    rem -= take
                    tot += take * common[x] + (w[x] - take) * (deg[x] - common[x])
                bal_half = min(bal_half, 0.5 * tot)

    # 6) greedy_bip_plus_4line = min(f1_avg, four_line, greedy_bip)
    no_sort_combo = min(f1_avg, four_line, greedy_bip)
    pure_XY_F1 = min(pure_XY, f1)
    bal_plus_4line = min(bal_half, four_line, f1_avg)
    return {
        "pure_Y": pure_Y,
        "pure_XY": pure_XY,
        "pure_XY_F1": pure_XY_F1,
        "greedy_bip": greedy_bip,
        "no_sort": no_sort_combo,
        "bal_half": bal_half,
        "bal+4L": bal_plus_4line,
    }

def complete_maximal(A, part, rng):
    n = len(part)
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if np.dot(A[i], A[j]) == 0:
            A[i, j] = A[j, i] = 1
    return A

def attack_key(key, na=5, nb=5, nc=5, seeds=6, steps=900, alpha_cap=0.40):
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_all = -1.0
    best_state = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 97 + hash(key) % 1000)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        def score_fn(A, w):
            res = eval_ablations(A, w, part)
            val = res[key]
            # enforce class sizes <= alpha_cap and max deg <= alpha_cap (necessary for alpha < 0.4)
            C = [np.asarray(part) == c for c in range(3)]
            max_c = max(float(np.sum(w[C[c]])) for c in range(3))
            max_d = float(np.max(A @ w))
            pen = max(0.0, max_c - alpha_cap) + max(0.0, max_d - alpha_cap)
            return val - 0.5 * pen, val, max(max_c, max_d), res
        sc, val, pen_v, _ = score_fn(A, w)
        if pen_v <= alpha_cap + 1e-4 and val > best_all:
            best_all = val; best_state = (A.copy(), w.copy())
        for step in range(steps):
            T = 0.003 * (0.02 ** (step / steps))
            if rng.random() < 0.45:
                non_edges = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
                if not non_edges: continue
                i, j = non_edges[rng.integers(len(non_edges))]
                A2 = A.copy()
                A2[i, j] = A2[j, i] = 1
                common = np.where((A2[i] == 1) & (A2[j] == 1))[0]
                for k in common:
                    if rng.random() < 0.5: A2[i, k] = A2[k, i] = 0
                    else: A2[j, k] = A2[k, j] = 0
                A2 = complete_maximal(A2, part, rng)
                w2 = w
            else:
                A2 = A
                w2 = w.copy()
                i, j = rng.choice(n, size=2, replace=False)
                delta = rng.uniform(-0.05, 0.05) * (1.0 - 0.7 * step / steps)
                delta = max(-w2[i], min(w2[j], delta))
                w2[i] += delta; w2[j] -= delta
            sc2, v2, p2, _ = score_fn(A2, w2)
            if sc2 >= sc or rng.random() < np.exp((sc2 - sc) / max(T, 1e-9)):
                A, w, sc, val = A2, w2, sc2, v2
                if p2 <= alpha_cap + 1e-3 and val > best_all:
                    best_all = val; best_state = (A.copy(), w.copy())
    bA, bw = best_state
    res = eval_ablations(bA, bw, part)
    e_dens = 0.5 * float(bw @ (bA @ bw))
    cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
    md = float(np.max(bA @ bw))
    print(f"Attack {key:10s} (n={n}, cap={alpha_cap}): max={best_all:.6f} | e={e_dens:.5f} maxd={md:.3f} cls={np.round(cs,3)} | no_sort={res['no_sort']:.5f} bal+4L={res['bal+4L']:.5f} pure_XY={res['pure_XY']:.5f}")

if __name__ == "__main__":
    for key in ["pure_Y", "pure_XY", "pure_XY_F1", "greedy_bip", "no_sort", "bal_half", "bal+4L"]:
        attack_key(key, na=5, nb=5, nc=5, seeds=6, steps=800, alpha_cap=0.40)
