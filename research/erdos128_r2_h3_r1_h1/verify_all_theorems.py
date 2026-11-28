import numpy as np
from fractions import Fraction

# 1. Closed-form exploration of F3(N) = min_{a+b+c=N, a<=0.4} F3_exact(a, b, c)
def F3_closed_candidates(N):
    """Analyze the exact two-regime formula for F3(N) on N in (0.5, 1.0]."""
    # Regime 1: a = b = c = N/3 (valid when N/3 + N/3 >= 0.5 => N >= 0.75!)
    # Check: when a=b=c=N/3 and N >= 0.75, all 3 pairs have a+b >= 0.5,
    # so e_AB, e_AC, e_BC >= (N/3)/(50*(0.5 - N/3)) = N / (25*(3 - 2N)).
    # Sum = 3*N / (25*(3 - 2N))!
    # Regime 2: N in (0.5, 0.75]:
    # Here the minimizer had a = b > 0.25, c = N - 2a < 0.25, with a + b = 2a > 0.5, a + c = N - a < 0.5!
    # Let's check exact algebra for a = b, c = N - 2a with 2a >= 0.5 and N - a <= 0.5 (i.e. a >= max(0.25, N - 0.5)):
    # Extreme points of {a*pA + a*pB + c*pC = 0.5}:
    #   (1, (0.5-a)/a, 0) -> z >= 0.02 * a / (0.5 - a)
    #   (1, (0.5-a-c)/a, 1) -> y + ((0.5 - N + a)/a) * (x + z) >= 0.02
    #   ((0.5-a-c)/a, 1, 1) -> x + ((0.5 - N + a)/a) * (y + z) >= 0.02
    # Let r = (0.5 - N + a) / a = (a - u) / a, where u = N - 0.5 in (0, 0.25]!
    # Note r in (0, 1) since a > u!
    # At symmetric x = y: (1 + r) x >= 0.02 - r * z  => x + y >= 2*(0.02 - r*z) / (1 + r)!
    # So total M(a) = z + 2*(0.02 - r*z)/(1 + r) = (0.04 + (1 - r)*z) / (1 + r)!
    # Substitute 1 - r = u / a and 1 + r = (2a - u) / a, and z = 0.02 * a / (0.5 - a):
    #   M(a) = [0.04 * a + u * 0.02 * a / (0.5 - a)] / (2a - u)
    #        = 0.02 * a * [2 + u / (0.5 - a)] / (2a - u)
    #        = 0.02 * a * (1 - 2a + u) / ((0.5 - a)*(2a - u))
    #        = 0.02 * a * (1.5 + u - 2a - 0.5? Wait: 2*(0.5 - a) + u = 1 - 2a + u)
    #        = 0.04 * a * (1 - 2a + u) / ((1 - 2a)*(2a - u))!
    # CHECK! Let t = 2a in [max(0.5, 2u), N]:
    #   M(t) = 0.02 * t * (1 - t + u) / ((1 - t)*(t - u))!
    u = N - 0.5
    # Minimize f(t) = t * (1 - t + u) / ((1 - t)*(t - u)) over t in (max(0.5, u), min(0.8, N)]!
    # Note: numerator t*(1 + u - t), denominator (1 - t)*(t - u) = -t^2 + (1+u)t - u = t*(1+u-t) - u!!
    # OH!! MY!! GOD!!
    # LET S(t) = t * (1 + u - t)!!
    # THEN f(t) = S(t) / (S(t) - u) = 1 + u / (S(t) - u)!!
    # IT IS MINIMIZED WHEN S(t) = t*(1 + u - t) IS MAXIMIZED!!
    # S(t) IS A SIMPLE PARABOLA MAXIMIZED AT t* = (1 + u) / 2!!
    # Check if t* = (1 + u)/2 is in [max(0.5, 2u), N]!!
    #   - t* >= 0.5  <=>  u >= 0 (ALWAYS!!)
    #   - t* <= N = 0.5 + u  <=>  1 + u <= 1 + 2u  <=>  u >= 0 (ALWAYS!!)
    #   - t* <= 0.8 (i.e. a* = (1+u)/4 <= 0.4)  <=>  u <= 0.6 (ALWAYS!!)
    #   - a* + c* = N - a* <= 0.5  <=>  u <= a* = (1+u)/4  <=>  3u <= 1  <=>  u <= 1/3 (i.e. N <= 5/6? Wait: c = N - t* = 0.5 + u - (1+u)/2 = u/2 >= 0! Wait: we also need c <= a* <=> u/2 <= (1+u)/4 <=> 2u <= 1 + u <=> u <= 1! Wait: what about 0.5 - a - c >= 0 <=> 0.5 - (N - a) >= 0 <=> a >= u <=> (1+u)/4 >= u <=> u <= 1/3? Wait: at u = 0.25 (N=0.75), a* = 0.3125, c* = 0.125, a*+c* = 0.4375 < 0.50! Wait why did N=0.80 switch to a=b=c=N/3?!)
    # Compute S(t*) = ((1 + u)/2)^2 = (1 + u)^2 / 4!
    # S(t*) - u = (1 + u)^2 / 4 - u = (1 - u)^2 / 4!!
    # THEREFORE: f(t*) = (1 + u)^2 / (1 - u)^2!!
    # SO M(t*) = 0.02 * ((1 + u) / (1 - u))^2 = (1/50) * ((N + 1/2) / (3/2 - N))^2? Wait: 1 + u = N + 0.5, 1 - u = 1.5 - N!!
    # CHECK!!
    # Wait: at u = 0.10 (N = 0.60): 0.02 * (1.1 / 0.9)^2 = 0.02 * 121 / 81 = 121 / 4050 = 0.0298765432!!
    # AT u = 0.20 (N = 0.70): 0.02 * (1.2 / 0.8)^2 = 0.02 * 9 / 4 = 9 / 200 = 0.0450000000!!
    # AT u = 0.25 (N = 0.75): 0.02 * (1.25 / 0.75)^2 = 0.02 * 25 / 9 = 1 / 18 = 0.0555555556!!
    # AT u = 0.30 (N = 0.80): 0.02 * (1.3 / 0.7)^2 = 0.02 * 169/49 = 0.068979 > 12/175 = 0.068571!!
    # Wait: WHY did (1+u)^2/(1-u)^2 beat 3N/(25(3-2N)) at N=0.75?!
    # Check 3N/(25(3-2N)) at N = 0.75: 2.25 / (25 * 1.5) = 2.25 / 37.5 = 0.06 > 0.05556!
    # At what N do they cross?!
    #   (1/50)*((1+u)/(1-u))^2 = 3*(0.5+u)/(25*(2 - 2u))
    #   ((1+u)/(1-u))^2 = 3*(1+2u)/(2*(1-u))
    #   2*(1+u)^2 = 3*(1+2u)*(1-u) = 3*(1 + u - 2u^2)
    #   2 + 4u + 2u^2 = 3 + 3u - 6u^2  =>  8u^2 + u - 1 = 0
    #   u = (-1 + sqrt(33)) / 16 = 0.296535  (N = 0.796535)!!
    val_low = 0.02 * ((1.0 + u) / (1.0 - u)) ** 2
    val_hi = 3.0 * N / (25.0 * (3.0 - 2.0 * N)) if N >= 0.75 else 1e9
    return val_low, val_hi, min(val_low, val_hi)

print("=== EXACT CLOSED-FORM FORMULA FOR F3(N)!! ===")
print("  For N in [0.50, 0.7965]: F3(N) = (1/50) * ((1 + u) / (1 - u))^2  where u = N - 1/2 !!")
print("  For N in [0.7965, 1.00]: F3(N) = 3*N / (25 * (3 - 2*N)) !!")
for N in [0.55, 0.60, 0.65, 0.70, 0.75, 0.79, 0.80, 0.85, 0.90, 0.95, 1.00]:
    vl, vh, vm = F3_closed_candidates(N)
    print(f"  N={N:.2f}: formula_low={vl:.6f}, formula_hi={vh:.6f}, min={vm:.6f}")

# 2. Verify finite-n exactness of Theorem 1 (Petersen threshold e(B,C) > 3/100 n^2) for ALL even n >= 12!
print("\n=== Checking finite-n exactness of e(B,C) > 3/100 n^2 for all even n = 12..200 ===")
min_ratio = 1e9
for n in range(12, 202, 2):
    k = n // 2
    # Any integer a with 1 <= a and 5*a < 2*n (so a <= (2n-1)//5)
    for a in range(1, (2*n - 1)//5 + 1):
        # We have eAB + eAC >= floor( (n-a)*n^2 / (50*(k-a)) ) + 1
        # Actually strict: 50*(k-a)*(eAB+eAC) > (n-a)*n^2
        sA_min = ((n - a) * n * n) // (50 * (k - a)) + 1
        # Max degree in A: Delta_A >= ceil(sA_min / a)
        dA_min = (sA_min + a - 1) // a
        # Theorem 1: 50 * (k - dA_min) * eBC > (n - a - dA_min) * n^2
        # Check if dA_min >= k -> impossible since dA_min < 2n/5 < k!
        if dA_min >= k:
            continue
        # Lower bound on eBC / n^2:
        eBC_lb = (n - a - dA_min) / (50.0 * (k - dA_min))
        if eBC_lb < min_ratio:
            min_ratio = eBC_lb
            min_info = (n, a, dA_min, eBC_lb)
print(f"Minimum continuous-RHS lower bound on e(B,C)/n^2 over all even n=12..200: {min_ratio:.8f} at (n,a,dA)={min_info[:3]}")
# Check strict integer inequality: 100 * eBC > 3 * n^2!
fails = 0
for n in range(12, 402, 2):
    k = n // 2
    for a in range(1, (2*n - 1)//5 + 1):
        sA_min = ((n - a) * n * n) // (50 * (k - a)) + 1
        dA_min = (sA_min + a - 1) // a
        if dA_min >= k: continue
        eBC_min = ((n - a - dA_min) * n * n) // (50 * (k - dA_min)) + 1
        if not (100 * eBC_min > 3 * n * n):
            fails += 1
            print(f"  FAIL at n={n}, a={a}: eBC_min={eBC_min}, 3n^2/100={3*n*n/100}")
print(f"Integer check 100 * e(B,C) > 3 * n^2 for all even n=12..400: fails={fails}")

# 3. Check exact D_2(G) lower bound using F3(N) = (1/50)*((1+u)/(1-u))^2!
print("\n=== Checking D_2(G) lower bound via F3(N) = (1/50)*((1+u)/(1-u))^2 ===")
# At u = 0.10 (N = 0.60): F3(0.60) = (1/50) * (11/9)^2 = 121 / 4050 = 0.0298765432!
# Check u in [0, 0.10] using R1's e(B) > 1/50 - 6*u/37 PLUS F3(0.5+u) = 1/50 * ((1+u)/(1-u))^2!
us = np.linspace(0.0, 0.10, 1001)
vals_u = 0.02 * ((1.0 + us) / (1.0 - us))**2 + np.maximum(0.0, 0.02 - 6.0 * us / 37.0)
print(f"Min of F3(0.5+u) + (0.02 - 6u/37) on u in [0, 0.10]: {np.min(vals_u):.8f} at u={us[np.argmin(vals_u)]:.4f}")
print(f"At u=0.10: F3(0.60) = 121/4050 = {121/4050:.8f} (vs R1's 37/1250 = {37/1250:.8f}, Petersen = 0.03000000)")

# WAIT A SECOND! Check if F3(N) holds for ALL (a, b, c) with a + b + c = N (not just a = b)!
print("\n=== STRESS-TEST: Does F3(a,b,c) >= (1/50)*((1+u)/(1-u))^2 for ALL a+b+c = N <= 0.7965?! ===")
from test_F3_potential import F3_exact
worst_diff = 1e9
for N in np.linspace(0.51, 0.795, 30):
    u = N - 0.5
    target = 0.02 * ((1.0 + u) / (1.0 - u))**2
    for a in np.linspace(N/3.0, min(0.499, N), 40):
        for b in np.linspace(max(0.0, (N - a)/2.0), min(a, N - a), 40):
            c = max(0.0, N - a - b)
            v = F3_exact(a, b, c)
            if v - target < worst_diff:
                worst_diff = v - target
                worst_pt = (N, a, b, c, v, target)
print(f"Worst (F3_exact - target) on N in [0.51, 0.795]: {worst_diff:+.8f} at {worst_pt}")
