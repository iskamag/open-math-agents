import numpy as np

# 1. Verify Case B polynomial SOS certificates!
# In Case B: k = n/2, u = N - k in (0, k), r = u / k in (0, 1), t = k - a in (0, u].
# Want: 1 + u*(u+t)/(t*(k-t)) >= min( ((2k+u)/(2k-u))^2, 3*(k+u)/(2k-u) ).
# Note: ((2k+u)/(2k-u))^2 <= 3*(k+u)/(2k-u) <=> (2+r)^2 <= 3*(1+r)*(2-r) <=> 4+4r+r^2 <= 6+3r-3r^2 <=> 4r^2+r-2 <= 0
# <=> r <= (-1 + sqrt(33))/8 = 0.59307033 (i.e. N/n <= 0.796535).
# Check Q1(t) = 8*k*t^2 - (4*k^2 + 4*k*u - u^2)*t + u*(2*k - u)^2 for r in (0, 0.60]:
print("=== Case B Subcase 1 (r = u/k <= 0.60): Q1(t) >= 0 on t in [0, u] ===")
# Split at r <= 3/10 (t_vertex >= u => Q1(t) >= Q1(u) = 2*u^3 > 0) vs 3/10 <= r <= 3/5 (discriminant < 0 => Q1(t) > 0 for all t!)
for r in np.linspace(0.30, 0.60, 31):
    disc = (4 + 4*r - r**2)**2 - 32*r*(2 - r)**2
    if disc >= 0:
        print(f"  WARN disc >= 0 at r={r}: {disc}")
rs = np.linspace(0.30, 0.60, 1001)
discs = (4 + 4*rs - rs**2)**2 - 32*rs*(2 - rs)**2
print(f"  Max discriminant on r in [0.30, 0.60]: {np.max(discs):.6f} (STRICTLY NEGATIVE!!)")
# Check vertex >= u on r in [0, 0.30]:
rs0 = np.linspace(0.0, 0.30, 1001)
print(f"  Min (4 - 12r - r^2) on r in [0, 0.30]: {np.min(4 - 12*rs0 - rs0**2):.6f} (STRICTLY POSITIVE!!)")

# Check Case B Subcase 2 (r = u/k >= 0.59, i.e. 10*u >= 6*k or even 5*u >= 3*k => 10*u >= 3*n):
# Want: 1 + u*(u+t)/(t*(k-t)) >= 3*(k+u)/(2k-u) = 1 + (k + 4u)/(2k - u)
# <=> u*(u+t)/(t*(k-t)) >= (k + 4u)/(2k - u)
# <=> (k + 4u)*t^2 - (k*(k + 4u) - u*(2k - u))*t + u^2*(2k - u) >= 0  (call Q2(t))!
# Check discriminant of Q2(t) on r in [0.59, 1.0]:
# Q2(t) = (1 + 4r)*t^2 - (1 + 2r + r^2)*k*t + r^2*(2 - r)*k^2
# Wait: coeff of t is -(k*(k+4u) - u*(2k-u)) = -(k^2 + 4ku - 2ku + u^2) = -(k+u)^2 !!
# OH!! MY!! GOD!! IT IS LITERALLY -(k + u)^2 !!
# Check: Q2(t) = (k + 4u)*t^2 - (k + u)^2 * t + u^2*(2k - u)!!
# Discriminant of Q2: D2 = (k + u)^4 - 4*(k + 4u)*u^2*(2k - u)
# = k^4 * [ (1 + r)^4 - 4*r^2*(1 + 4r)*(2 - r) ]!
rs2 = np.linspace(0.59, 1.0, 1001)
disc2 = (1 + rs2)**4 - 4 * rs2**2 * (1 + 4*rs2) * (2 - rs2)
print(f"=== Case B Subcase 2 (r = u/k in [0.59, 1.0]): Q2(t) = (k+4u)t^2 - (k+u)^2 t + u^2(2k-u) ===")
print(f"  Max discriminant of Q2 on r in [0.59, 1.0]: {np.max(disc2):.6f} (at r={rs2[np.argmax(disc2)]:.4f})")
# Check minimum of Q2(t) over ALL t in [0, u] for r in [0.59, 1.0]!
# Wait: at r=0.59: (1.59)^4 - 4*(0.3481)*(3.36)*(1.41) = 6.391 - 6.597 = -0.206 < 0!
# At r=1.0: 16 - 4*(1)*(5)*(1) = 16 - 20 = -4 < 0!!
# IT IS STRICTLY NEGATIVE ON THE ENTIRE INTERVAL [0.59, 1.0]!!

# 2. Now re-verify Theorem A finite-n exactness for ALL even n = 12..100 with CORRECT formula ((n+u)/(n-u))^2!
print("\n=== Re-checking finite-n exactness of Theorem A for ALL even n=12..100, ALL triples (a,b,c) ===")
fails_A = 0
min_slack_A = 1e9
for n in range(12, 102, 2):
    k = n // 2
    E0 = n * n / 50.0
    for N in range(k + 1, n + 1):
        u = N - k
        t2 = 3.0 * N * n * n / (25.0 * (3 * n - 2 * N))
        t1 = E0 * ((n + u) / (n - u)) ** 2
        target = min(t1, t2) if 4 * N >= 3 * n else t1
        a_max = (2 * n - 1) // 5
        for a in range((N + 2) // 3, min(a_max, N) + 1):
            for b in range((N - a + 1) // 2, min(a, N - a) + 1):
                c = N - a - b
                if b + c >= k:
                    lb = ((N - a) / (k - a) + c / (k - b)) * E0
                elif a + c >= k:
                    lb = (1.0 + (u / a) * ((b + c) / (k - a))) * E0
                elif a + b >= k:
                    lb = ((a + b) / (a + b - u) + (u / (a + b - u)) * (b / (k - a))) * E0
                else:
                    lb = ((k + u) / (k - u)) * E0
                if lb - target < min_slack_A:
                    min_slack_A = lb - target
                if lb < target - 1e-9:
                    fails_A += 1
                    if fails_A <= 10:
                        print(f"  FAIL A: n={n}, N={N}, (a,b,c)=({a},{b},{c}), lb={lb:.6f}, target={target:.6f}")
print(f"Theorem A finite-n check (even n=12..100, ALL triples): fails={fails_A}, min_slack={min_slack_A:+.8f}")

# 3. Verify Theorem B (D_2(G) > 121/4050 n^2) for ALL finite even n = 12..300 AND all r = 0..k!
# Also verify what happens if we use ONLY a super-simple bound on e(B) for 10*r < n vs R1's 6*r*n/37!
print("\n=== Re-checking finite-n D_2(G) > 121/4050 n^2 for ALL even n=12..300 ===")
fails_D2 = 0
min_d2 = 1e9
for n in range(12, 302, 2):
    k = n // 2
    for r in range(0, k + 1):
        # |A| = k + r, |B| = k - r
        if 10 * r >= n:
            t1 = (1.0 / 50.0) * ((n + r) / (n - r)) ** 2
            t2 = 3.0 * (k + r) / (25.0 * (3 * n - 2 * (k + r))) if 4 * (k + r) >= 3 * n else 1e9
            lb = min(t1, t2)
        else:
            # 10*r < n: A has e(A) > (1/50)*((n+r)/(n-r))^2, B has e(B) > 1/50 - 6*r/(37*n)
            fA = (1.0 / 50.0) * ((n + r) / (n - r)) ** 2
            fB = (1.0 / 50.0) - 6.0 * r / (37.0 * n)
            lb = fA + fB
        if lb < min_d2:
            min_d2 = lb
            min_d2_at = (n, r)
        if lb < 121.0 / 4050.0 - 1e-12:
            fails_D2 += 1
print(f"Theorem B finite-n check (even n=12..300): fails={fails_D2}, min_lb={min_d2:.8f} at {min_d2_at} vs 121/4050={121/4050:.8f}")

# Check exact worst-case of fA + fB on 10*r < n (actually at r/n -> 0.10^-):
r_lim = 0.10
print(f"At r/n = 0.10^-: fA(0.60) + fB(0.40) = {0.02*(1.1/0.9)**2:.6f} + {0.02 - 0.6/37:.6f} = {0.02*(1.1/0.9)**2 + 0.02 - 0.6/37:.6f} >> 121/4050 = {121/4050:.6f}!")
# WAIT A SECOND! Because fA + fB >= 0.03366 >> 0.02988 at r/n = 0.10, even a MUCH SIMPLER bound on e(B) works!!
# Check: e(B) > 1/50 - 2*r/(10*n) = 1/50 - r/(5*n) (i.e. 0.20*r/n! Which is JUST from e(A,B) + 2e(B) = sum_{v in B} d(v) <= ...?
# Check what simple bound on e(B) gives fA + fB >= 121/4050 on [0, 0.10]:
# Need fB >= 121/4050 - fA! At r/n = 0.10: fA = 121/4050, so we ONLY need fB >= 0 on [0, 0.10]!!
# WAIT A SECOND!! CHECK fA(r) + (0.02 - 0.20 * r) ON r in [0, 0.10]!!
rs_chk = np.linspace(0.0, 0.10, 1001)
val_simple = 0.02 * ((1 + rs_chk)/(1 - rs_chk))**2 + (0.02 - 0.20 * rs_chk)
print(f"EVEN WITH fB = 0.02 - 0.20*(r/n): min on [0, 0.10] is {np.min(val_simple):.8f} vs 121/4050 = {121/4050:.8f}!!")
# Check 0.02 - c*(r/n) for c = 0.20, 0.22, 0.25!
for c_lin in [0.18, 0.20, 0.22, 0.25]:
    vals = 0.02 * ((1 + rs_chk)/(1 - rs_chk))**2 + np.maximum(0.0, 0.02 - c_lin * rs_chk)
    print(f"  With fB = max(0, 0.02 - {c_lin:.2f}*u): min on [0, 0.10] = {np.min(vals):.8f} (at u={rs_chk[np.argmin(vals)]:.4f})")
