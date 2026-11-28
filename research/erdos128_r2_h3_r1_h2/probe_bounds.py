import numpy as np
from scipy.optimize import minimize

# 1. Exact Bellman recursion for general triangle-free graphs with e(V') > 0.02 for |V'| = 0.5
# For any subgraph H of size x in [0.5, 1.0], u = x - 0.5:
# At every vertex v of degree d:
#   - if d <= u: e(H - N(v)) = M - S_v >= F(x - d)  => S_v <= M - F(x - d)
#   - if d > u:  averaging u-subsets of N(v): M - (u/d) S_v >= 0.02 => S_v <= (M - 0.02)/u * d
# Also sum_v S_v = sum_v d_v^2 >= (sum d_v)^2 / x? Wait: S_v - d_v^2 has mean 0!
# In fact, for ANY degree distribution mu on [0, 0.4] with mean dbar = 2M/x:
#   E[S_v - d_v^2] = 0, and S_v - d_v^2 <= phi_M(d_v) where:
#     phi_M(d) = M - F(x - d) - d^2       for d <= u
#     phi_M(d) = ((M - 0.02)/u)*d - d^2   for d >= u
# So M is FORBIDDEN if the concave envelope of phi_M at dbar = 2M/x is <= 0!
# Let's compute the EXACT maximal Bellman potential F*(x) on a fine grid!

def solve_bellman(Ngrid=500, alpha_cap=0.40):
    xs = np.linspace(0.5, 1.0, Ngrid + 1)
    dx = 0.5 / Ngrid
    F = np.zeros(Ngrid + 1)
    F[0] = 0.02
    # Wait: for i = 1..Ngrid, find largest M such that concave_env(phi_M)(2M/x) <= 0
    for i in range(1, Ngrid + 1):
        x = xs[i]
        u = x - 0.5
        # Binary search for M in [F[i-1], 0.25 * x^2]
        lo, hi = F[i-1], min(0.25 * x * x, 0.20)
        # Discretize d on [0, min(alpha_cap, x)]
        d_max = min(alpha_cap, x)
        # include grid points k*dx for k=0..i and extra points up to d_max
        ds_lo = np.arange(0, i + 1) * dx
        ds_hi = np.linspace(u, d_max, 100)[1:] if d_max > u else np.array([])
        ds = np.concatenate([ds_lo, ds_hi])
        # For each M, evaluate phi_M(ds), compute upper concave hull at dbar = 2M/x
        def is_forbidden(M):
            dbar = 2.0 * M / x
            if dbar > d_max:
                return False
            phi = np.empty_like(ds)
            # first i+1 points have d = k*dx <= u, so x - d = xs[i - k]
            phi[:i+1] = M - F[i::-1] - ds_lo**2
            if len(ds_hi) > 0:
                phi[i+1:] = ((M - 0.02) / u) * ds_hi - ds_hi**2
            # Concave envelope at dbar <= 0 iff exists lam <= 0? No, ANY real lam!
            # WAIT: phi(0) = M - F(x) <= 0 if we are careful, actually at d=0, S_v - d_v^2 = 0 ALWAYS!
            # So we MUST enforce phi(0) = 0 (not M - F(x) which could be negative if F(x)>M; wait at d=0 we only know S_v-d_v^2=0)!
            phi[0] = 0.0
            # Concave envelope at dbar <= 0 iff max_{d1 <= dbar <= d2} convex_comb <= 0
            # Equivalently, exists slope lam such that phi(d) <= lam*(d - dbar) for all d
            # i.e. max_{d > dbar} phi(d)/(d - dbar) <= min_{d < dbar} phi(d)/(d - dbar)
            eps = 1e-12
            gt = ds > dbar + eps
            lt = ds < dbar - eps
            eq = (~gt) & (~lt)
            if np.any(eq) and np.max(phi[eq]) > 0:
                return False
            lb = np.max(phi[gt] / (ds[gt] - dbar)) if np.any(gt) else -1e9
            ub = np.min(phi[lt] / (ds[lt] - dbar)) if np.any(lt) else 1e9
            return lb <= ub + 1e-12

        for _ in range(40):
            mid = 0.5 * (lo + hi)
            if is_forbidden(mid):
                lo = mid
            else:
                hi = mid
        F[i] = lo
    return xs, F

xs, F = solve_bellman(Ngrid=500, alpha_cap=0.40)
print("=== EXACT BELLMAN POTENTIAL F*(x) (general TF, alpha <= 0.40) ===")
for target in [0.50, 0.55, 0.60, 0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
    idx = int(round((target - 0.5) / 0.5 * 500))
    # Compare with R2.H3.R1 Q1/Q2
    u = target - 0.5
    q1 = 0.02 + 0.08*u + 0.16*u*u
    q2 = 401/20000 + 83/1000*u + 0.125*u*u
    f_old = min(q1, q2)
    print(f"  x={target:.2f} (u={u:.2f}): F*(x)={F[idx]:.6f}  (old R2.H3.R1: {f_old:.6f}, gain: +{F[idx]-f_old:.6f})")

# 2. What D_2(G) bound does F*(x) IMMEDIATELY give?!
# For any bipartition (A, B) with |A| = a >= 0.5, |B| = 1 - a:
# Wait: e(A) + e(B) >= F*(a) + 0  (if a >= 0.5)
# Better! If we know F*(x) for x >= 0.5, how did R2.H3.R1 prove D_2 > 0.0296?
# Let's check! For ANY bipartition (A, B) with |A| = a in [0.5, 1]:
#   - e(A) >= F*(a)
#   - Also for any S subset B of size s = 0.5 - (1 - a)? Wait:
#     If a <= 0.6, let's check both e(A) + e(B) >= F*(a) and averaging inside A U B!
#     Wait: in R2.H3.R1, D_2 > 37/1250 = F(0.6) came from:
#     Either |A| >= 0.6 => e(A) >= F(0.6), OR |A| in [0.5, 0.6] => take A_sub U B?
#     WAIT: if |A| = 0.5 + u with u in [0, 0.1], |B| = 0.5 - u.
#     Random subset of A of size 2u + all of B has size 0.5 + u? No, size 0.5:
#     Put all of B (size 0.5 - u) + random u vertices of A => expected edges = e(B) + (u/(0.5+u))*e(A,B) + ... NO, e(A,B) is in the cut!
#     Wait: if we put all of B (0.5-u) + u vertices of A (independent? no), wait: how did R2.H3.R1 prove D_2 > 0.0296?!
#     For a bipartition (A, B), if we pick random subset of A of size p*a and B of size q*b?
#     Wait: if |A|=a, |B|=1-a, consider a random independent set? No, consider the cut (A, B) with |A|=a >= 0.5.
#     Wait: e(A) >= F*(a). If a = 0.6, F*(0.6) = ? Look at the output above!
#     AND for a in [0.5, 0.6]: take random subset S of A of size 0.5-b = a-0.5? No:
#     Wait: take ALL of B (size 1-a) and (a - 0.5) vertices of A? That has edges e(B) + ... wait it ALSO includes e(A, B)!
#     No, how do you get a lower bound on e(A) + e(B) without e(A,B)?!
#     Pick a vertex v in A (or B) and flip/delete N(v)!
#     Wait: in R2.H3.R1, D_2(G) > 37/1250 = Q_1(0.1) = F(0.6)!
#     Let's check F*(0.6) right now!
print(f"\nF*(0.60) = {F[100]:.6f} (vs 3/100 = 0.030000)")

# 3. Also test Bellman WITH a minimum-degree floor delta_min (e.g. for H2 with delta > c*n)!
print("\n=== BELLMAN F*(1.0) WITH MIN DEGREE FLOOR delta >= c*n (for global G) ===")
# Wait: subgraphs don't inherit delta, ONLY the top level x=1.0 has d_v >= c!
for c in [0.0, 0.10, 0.15, 0.20, 0.25, 0.28, 0.30, 0.31, 0.32, 0.33, 1/3]:
    # At x = 1.0, u = 0.5, d_v in [c, 0.40], mean dbar = 2M
    # M is forbidden if concave_env of phi_M on [c, 0.40] at 2M is <= 0
    lo, hi = F[-1], 0.20
    ds_lo = np.arange(0, 501) * (0.5 / 500)
    ds = ds_lo[(ds_lo >= c - 1e-12) & (ds_lo <= 0.40 + 1e-12)]
    idx_map = np.round(ds / (0.5 / 500)).astype(int)
    def is_forb_top(M):
        dbar = 2.0 * M
        if dbar < c - 1e-12 or dbar > 0.40 + 1e-12:
            return True # impossible mean
        phi = M - F[500 - idx_map] - ds**2
        if ds[0] == 0.0:
            phi[0] = 0.0
        eps = 1e-12
        gt = ds > dbar + eps
        lt = ds < dbar - eps
        eq = (~gt) & (~lt)
        if np.any(eq) and np.max(phi[eq]) > 0:
            return False
        lb = np.max(phi[gt] / (ds[gt] - dbar)) if np.any(gt) else -1e9
        ub = np.min(phi[lt] / (ds[lt] - dbar)) if np.any(lt) else 1e9
        return lb <= ub + 1e-12
    # Actually check for WHICH M in [0.09, 0.20] it is feasible!
    feas = [M for M in np.linspace(0.09, 0.20, 1101) if not is_forb_top(M)]
    if feas:
        print(f"  delta >= {c:.4f}: feasible e/n^2 in [{min(feas):.5f}, {max(feas):.5f}]")
    else:
        print(f"  delta >= {c:.4f}: INFEASIBLE!")
