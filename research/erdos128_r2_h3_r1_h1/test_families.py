import numpy as np

def min_subset_given_fixed(A, w, fixed_mask, pool_mask):
    """Given fixed vertices (taken in full, weight W_f <= 0.5) and a pool of candidate vertices
    (with W_f + W_pool >= 0.5), greedily pick cheapest (0.5 - W_f) weight from pool into fixed
    (ignoring internal edges within pool — Wait: if pool is an independent set, this is EXACT!).
    If pool is NOT independent, we compute the actual induced edge weight of fixed + cheapest pool."""
    n = len(w)
    W_f = float(np.sum(w[fixed_mask]))
    if W_f > 0.5 + 1e-12:
        return 1e9
    rem = 0.5 - W_f
    if float(np.sum(w[pool_mask])) < rem - 1e-12:
        return 1e9
    # Sort pool vertices by degree into fixed (tie-break by total degree into fixed+pool)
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

def family_eval(A, w, part):
    """Evaluate upper bounds from several elementary families of 0.5-subsets."""
    n = len(w)
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]

    # F1: Pure 2-color: take all of Ci + cheapest (0.5 - Wi) from Cj
    f1 = 1e9
    for i in range(3):
        for j in range(3):
            if i == j: continue
            v = min_subset_given_fixed(A, w, C[i], C[j])
            if v < f1: f1 = v

    # F2: Single-vertex neighborhood splits inside 2 colors (our 4-line theorem sets!)
    # For u in C[i], N(u) = B1 U C1 inside C[j] U C[k]
    f2 = f1
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            B1 = C[j] & nu; B0 = C[j] & (~nu)
            C1 = C[k] & nu; C0 = C[k] & (~nu)
            # 1) N(u) + cheapest from B0
            v = min_subset_given_fixed(A, w, B1 | C1, B0)
            if v < f2: f2 = v
            # 2) N(u) + cheapest from C0
            v = min_subset_given_fixed(A, w, B1 | C1, C0)
            if v < f2: f2 = v
            # 3) B1 U C + cheapest from B0
            v = min_subset_given_fixed(A, w, B1 | C[k], B0)
            if v < f2: f2 = v
            # 4) B U C1 + cheapest from C0
            v = min_subset_given_fixed(A, w, C[j] | C1, C0)
            if v < f2: f2 = v

    # F3: Single-vertex 3-color splits Y_u = N(u) U A0 and X_u = (B0 U C0) U A1
    f3 = f2
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            B1 = C[j] & nu; B0 = C[j] & (~nu)
            C1 = C[k] & nu; C0 = C[k] & (~nu)
            # Y_u = N(u) + cheapest from C[i]
            v = min_subset_given_fixed(A, w, B1 | C1, C[i])
            if v < f3: f3 = v
            # X_u = (B0 U C0) + cheapest from C[i]
            v = min_subset_given_fixed(A, w, B0 | C0, C[i])
            if v < f3: f3 = v
            # Also if |B0 U C0| > 0.5, take cheapest from B0 U C0? (already covered by taking B0 + C0' or C0 + B0')
            v = min_subset_given_fixed(A, w, B0, C0)
            if v < f3: f3 = v
            v = min_subset_given_fixed(A, w, C0, B0)
            if v < f3: f3 = v

    # F3b: UNIFORM (averaging!) version of F1 + F2 + F3 — NO sorting inside A, B, C!
    # Check if purely AVERAGING (quadratic/linear inequalities!) suffices or if sorting is needed!
    f3_avg = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        # Pure 2-color avg: Ci + random (0.5 - Wi) from Cj
        eij = float((w * C[i]) @ (A @ (w * C[j])))
        eik = float((w * C[i]) @ (A @ (w * C[k])))
        ejk = float((w * C[j]) @ (A @ (w * C[k])))
        if W[i] <= 0.5 and W[i] + W[j] >= 0.5 and W[j] > 1e-12:
            f3_avg = min(f3_avg, (0.5 - W[i]) / W[j] * eij)
        if W[i] <= 0.5 and W[i] + W[k] >= 0.5 and W[k] > 1e-12:
            f3_avg = min(f3_avg, (0.5 - W[i]) / W[k] * eik)
        # Our 4-line theorem bound: ejk >= (1 - Wi - d(u))/(0.5 - d(u)) * val  => val <= ejk * (0.5 - d(u)) / (1 - Wi - d(u))
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            du = float(A[u] @ w)
            if du < 0.5 - 1e-12 and 1.0 - W[i] - du > 1e-12:
                val4 = ejk * (0.5 - du) / (1.0 - W[i] - du)
                f3_avg = min(f3_avg, val4)
            # And uniform Y_u, X_u (excluding u? Wait: in continuum, u has weight w[u], try both including and excluding!)
            nu = A[u] > 0.5
            B0 = C[j] & (~nu); C0 = C[k] & (~nu)
            eB0C0 = float((w * B0) @ (A @ (w * C0)))
            if du <= 0.5 and W[i] + du >= 0.5 and W[i] > 1e-12:
                # uniform A0 in Ci
                Su = float((w * C[i]) @ (A @ (w * nu)))
                f3_avg = min(f3_avg, (0.5 - du) / W[i] * Su)
                f3_avg = min(f3_avg, eB0C0 + (W[i] + du - 0.5) / W[i] * (eij + eik - Su))

    # F4: Neighborhood + greedy independent set extension + cheapest rest
    # Also for every u in V: N(u) + cheapest (0.5 - d(u)) from V \ N(u) (greedy by deg into N(u))
    f4 = f3
    for u in range(n):
        if w[u] <= 1e-9: continue
        nu = A[u] > 0.5
        if float(np.sum(w[nu])) <= 0.5:
            # take N(u) + cheapest from ~nu
            v = min_subset_given_fixed(A, w, nu, ~nu)
            if v < f4: f4 = v

    return f1, f2, f3, f4, f3_avg

def complete_maximal(A, part, rng):
    n = len(part)
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(i+1, n) if part[i] != part[j] and A[i, j] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if np.dot(A[i], A[j]) == 0:
            A[i, j] = A[j, i] = 1
    return A

def attack_family(target_idx, name, na=4, nb=4, nc=4, seeds=8, steps=900):
    n = na + nb + nc
    part = [0]*na + [1]*nb + [2]*nc
    best_all = 0.0
    best_state = None
    for seed in range(seeds):
        rng = np.random.default_rng(seed * 31 + target_idx)
        A = complete_maximal(np.zeros((n, n), dtype=int), part, rng)
        w = np.ones(n) / n
        cur = family_eval(A, w, part)[target_idx]
        if cur > best_all:
            best_all = cur; best_state = (A.copy(), w.copy())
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
            nxt = family_eval(A2, w2, part)[target_idx]
            if nxt >= cur or rng.random() < np.exp((nxt - cur) / max(T, 1e-9)):
                A, w, cur = A2, w2, nxt
                if cur > best_all:
                    best_all = cur; best_state = (A.copy(), w.copy())
    bA, bw = best_state
    vals = family_eval(bA, bw, part)
    e_dens = 0.5 * float(bw @ (bA @ bw))
    cs = [bw[:na].sum(), bw[na:na+nb].sum(), bw[na+nb:].sum()]
    # Compute exact min_half on bA, bw using fast import
    from opt_3col import exact_min_half_small, max_indep_weight_small
    ex_min, _ = exact_min_half_small(bA, bw)
    ex_al = max_indep_weight_small(bA, bw)
    print(f"Attack {name:8s}: max={best_all:.6f} | all=(F1:{vals[0]:.5f}, F2:{vals[1]:.5f}, F3:{vals[2]:.5f}, F4:{vals[3]:.5f}, avg:{vals[4]:.5f}) | exact_min={ex_min:.5f}, alpha={ex_al:.4f}, e={e_dens:.5f}, classes={np.round(cs,3)}")
    return best_state

for idx, name in [(0, "F1"), (1, "F2"), (2, "F3"), (3, "F4"), (4, "F3_avg")]:
    attack_family(idx, name, na=4, nb=4, nc=4, seeds=6, steps=800)
