import numpy as np
from ablate_F3 import eval_ablations, complete_maximal, min_subset_given_fixed

def exact_or_fast_min(A, w):
    from opt_3col import exact_min_half_small, fast_min_half
    if len(w) <= 13:
        return exact_min_half_small(A, w)[0]
    return fast_min_half(A, w, n_restarts=100)[0]

def eval_detailed(A, w, part):
    A = A.astype(float)
    part = np.asarray(part)
    C = [part == c for c in range(3)]
    W = [float(np.sum(w[C[c]])) for c in range(3)]
    deg = A @ w
    # F1 (sorted) and F1_avg (unsorted)
    f1 = 1e9; f1_avg = 1e9
    for i in range(3):
        for j in range(3):
            if i == j: continue
            v = min_subset_given_fixed(A, w, C[i], C[j])
            f1 = min(f1, v)
            if W[i] <= 0.5 and W[i] + W[j] >= 0.5 and W[j] > 1e-12:
                eij = float((w * C[i]) @ (A @ (w * C[j])))
                f1_avg = min(f1_avg, (0.5 - W[i]) / W[j] * eij)

    # Also test: ONLY F1 + F2 (4-line sorted) vs F1 + pure_XY vs F1 + F2 + pure_XY
    # AND test: F1_avg + (Y_u, X_u with SINGLE threshold, no full sort)
    # Wait: what about pure_XY WITHOUT B0+C0' (just Y_u and X_u)?
    yu_best = 1e9; xu_best = 1e9; b0c0_best = 1e9; f2_best = 1e9
    for i in range(3):
        j, k = [c for c in range(3) if c != i]
        for u in np.where(C[i])[0]:
            if w[u] <= 1e-9: continue
            nu = A[u] > 0.5
            B1 = C[j] & nu; B0 = C[j] & (~nu)
            C1 = C[k] & nu; C0 = C[k] & (~nu)
            yu_best = min(yu_best, min_subset_given_fixed(A, w, B1 | C1, C[i]))
            xu_best = min(xu_best, min_subset_given_fixed(A, w, B0 | C0, C[i]))
            b0c0_best = min(b0c0_best, min_subset_given_fixed(A, w, B0, C0), min_subset_given_fixed(A, w, C0, B0))
            f2_best = min(f2_best,
                          min_subset_given_fixed(A, w, B1 | C1, B0),
                          min_subset_given_fixed(A, w, B1 | C1, C0),
                          min_subset_given_fixed(A, w, B1 | C[k], B0),
                          min_subset_given_fixed(A, w, C[j] | C1, C0))
    return {
        "F1": f1, "F1_avg": f1_avg, "F2": f2_best,
        "Y_u": yu_best, "X_u": xu_best, "B0C0": b0c0_best,
        "F1+XY": min(f1, yu_best, xu_best, b0c0_best),
        "F1+Y+X": min(f1, yu_best, xu_best),
        "F1+F2+XY": min(f1, f2_best, yu_best, xu_best, b0c0_best),
        "F1_avg+XY": min(f1_avg, yu_best, xu_best, b0c0_best),
    }

# Test on Andrasfai A_3, A_4, A_5, Petersen, C5
def andrasfai(k):
    n = 3 * k - 1
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for d in range(1, n):
            if d % 3 == 1:
                A[i, (i + d) % n] = 1
    return A

def color3(A):
    n = len(A)
    colors = [-1]*n
    order = np.argsort(-A.sum(axis=1))
    def bt(idx):
        if idx == n: return True
        v = order[idx]
        used = {colors[u] for u in range(n) if A[v,u] and colors[u] != -1}
        for c in range(3):
            if c not in used:
                colors[v] = c
                if bt(idx+1): return True
                colors[v] = -1
        return False
    assert bt(0)
    return colors

if __name__ == "__main__":
    print("=== Classic graphs ===")
    for k in [2, 3, 4, 5, 6]:
        G = andrasfai(k)
        n = len(G); w = np.ones(n)/n; part = color3(G)
        d = eval_detailed(G, w, part)
        print(f"A_{k} (n={n}): F1={d['F1']:.5f} F2={d['F2']:.5f} Y_u={d['Y_u']:.5f} X_u={d['X_u']:.5f} B0C0={d['B0C0']:.5f} | F1+XY={d['F1+XY']:.5f}")

    print("\n=== Hard attacks ===")
    for key in ["F1+Y+X", "F1+XY", "F1+F2+XY"]:
        hard_attack(key, (5,5,5), seeds=6, steps=1200, alpha_cap=None)
        hard_attack(key, (6,6,6), seeds=6, steps=1200, alpha_cap=0.39)
        hard_attack(key, (7,7,7), seeds=4, steps=1000, alpha_cap=None)
