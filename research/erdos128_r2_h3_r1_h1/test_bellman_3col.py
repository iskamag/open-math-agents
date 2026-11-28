import numpy as np
from test_F3_potential import F3_exact

# Compute 1D base curve F0(N) = min_{a+b+c=N, a<=0.4} F3_exact(a, b, c) on a fine grid N in [0.5, 1.0]
grid_N = np.linspace(0.5, 1.0, 101)  # step 0.005
F0 = np.zeros_like(grid_N)
for idx, N in enumerate(grid_N):
    if N <= 0.5 + 1e-12:
        F0[idx] = 0.02
        continue
    best = 1e9
    for a in np.linspace(N/3.0, min(0.3999, N), 40):
        for b in np.linspace(max(0.0, (N - a)/2.0), min(a, N - a), 40):
            c = max(0.0, N - a - b)
            v = F3_exact(a, b, c)
            if v < best: best = v
    F0[idx] = best

def eval_F(F_arr, xN):
    if xN <= 0.5:
        return 0.0
    if xN >= 1.0:
        return F_arr[-1]
    pos = (xN - 0.5) / 0.005
    i = int(pos)
    t = pos - i
    return (1.0 - t) * F_arr[i] + t * F_arr[min(i + 1, len(F_arr) - 1)]

def bellman_step_1d(F_arr):
    """For each N in grid_N, find minimum M >= F_arr(N) such that the lower convex hull of
    g(x) = F(N - x) + x^2 (for x in [0, 0.4], note for x > N - 0.5 we use linear secant
    (M - 0.02)/(N - 0.5) * (N - x) or just F(N-x)=0 for x >= N-0.5; actually in R1 for x > u=N-0.5,
    e(H - N(v)) >= 0 and e(N(v) + ...) gives (M - 0.02)/u * x! Wait: check R1's exact bound for x > u!).
    Recall R1's two_piece_step_contra:
      - If x <= u (= N - 0.5): Sv - x^2 <= M - F(N - x) - x^2
      - If x > u: Sv - x^2 <= ((M - 0.02) / u) * x - x^2  (from taking N(v) or subset of size u of N(v)!)
    We find the sup of M that is IMPOSSIBLE (i.e. convex envelope of h(x) at dbar = 2M/N is < 0,
    where h(x) = M - F(N - x) - x^2 for x <= u and ((M - 0.02)/u)*x - x^2 for x > u)."""
    F_new = F_arr.copy()
    xs = np.linspace(0.0, 0.4, 161)
    for idx in range(1, len(grid_N)):
        N = grid_N[idx]
        u = N - 0.5
        # Binary search for min feasible M in [F_arr[idx], 0.25]
        lo = F_arr[idx]
        hi = 0.25
        for _ in range(28):
            M = 0.5 * (lo + hi)
            dbar = 2.0 * M / N
            # Evaluate h(x) on xs
            h = np.empty_like(xs)
            for k, x in enumerate(xs):
                if x <= u + 1e-12:
                    h[k] = M - eval_F(F_arr, N - x) - x * x
                else:
                    h[k] = ((M - 0.02) / u) * x - x * x
            # Check if 0 is strictly above upper concave envelope of h at x = dbar
            # i.e. exists lam s.t. h(x) + lam * (dbar - x) < 0 for all x!
            # Equivalent: max_{x1 <= dbar <= x2} ( (dbar - x1)*h(x2) + (x2 - dbar)*h(x1) ) / (x2 - x1) < 0
            # Compute upper concave envelope value at dbar:
            left = xs <= dbar + 1e-12
            right = xs >= dbar - 1e-12
            # Wait: max over pairs (x1 <= dbar, x2 >= dbar) of linear interp at dbar
            # Fast O(m): check max_{x1 < dbar} max_{x2 > dbar} ...
            # Wait: even simpler! Concave envelope at dbar is min_lam max_x (h(x) - lam*(x - dbar))!
            # Since max_x (h(x) - lam*(x - dbar)) is convex in lam, ternary search on lam in [-1, 1]!
            l1, l2 = -1.0, 1.0
            for _ in range(30):
                m1 = l1 + (l2 - l1) / 3.0
                m2 = l2 - (l2 - l1) / 3.0
                v1 = np.max(h - m1 * (xs - dbar))
                v2 = np.max(h - m2 * (xs - dbar))
                if v1 < v2: l2 = m2
                else: l1 = m1
            env_val = np.max(h - 0.5*(l1+l2) * (xs - dbar))
            if env_val < -1e-9:
                # M is IMPOSSIBLE -> raise lo!
                lo = M
            else:
                hi = M
        F_new[idx] = max(F_arr[idx], lo)
    return F_new

print("Iter 0 (base F3): F(0.60)=%.5f, F(0.70)=%.5f, F(0.80)=%.5f, F(0.90)=%.5f, F(1.00)=%.5f" % (
    eval_F(F0, 0.60), eval_F(F0, 0.70), eval_F(F0, 0.80), eval_F(F0, 0.90), eval_F(F0, 1.00)))
F_cur = F0.copy()
for it in range(1, 16):
    F_cur = bellman_step_1d(F_cur)
    if it in (1, 2, 3, 5, 10, 15):
        print("Iter %2d          : F(0.60)=%.5f, F(0.70)=%.5f, F(0.80)=%.5f, F(0.90)=%.5f, F(1.00)=%.5f" % (
            it, eval_F(F_cur, 0.60), eval_F(F_cur, 0.70), eval_F(F_cur, 0.80), eval_F(F_cur, 0.90), eval_F(F_cur, 1.00)))

# Print full converged curve at key points!
print("\n=== Converged 1D 3-colorable Bellman fixed point F*(N) ===")
for N in [0.55, 0.60, 0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
    print(f"N={N:.2f}: F0={eval_F(F0, N):.5f} -> F*={eval_F(F_cur, N):.5f}")
