import numpy as np

def F3_exact(a, b, c):
    """Exact minimum of x + y + z (x=e_BC, y=e_AC, z=e_AB >= 0) such that
    for all p=(pA,pB,pC) in [0,1]^3 with a*pA + b*pB + c*pC = 0.5:
      pB*pC*x + pA*pC*y + pA*pB*z >= 0.02.
    Sort a >= b >= c >= 0; require a+b+c >= 0.5 and a <= 0.5."""
    s = sorted([a, b, c], reverse=True)
    a, b, c = s[0], s[1], s[2]
    N = a + b + c
    if N < 0.5 - 1e-12:
        return 0.0
    if a >= 0.5 - 1e-12:
        return 1e9  # independent set of size >= 0.5!
    # Enumerate all extreme points of {p in [0,1]^3 : a*pA + b*pB + c*pC = 0.5}
    # At an extreme point, at least 2 coordinates are in {0, 1}.
    pts = []
    for fixed_idx in [(0,1), (0,2), (1,2)]:
        free = 3 - fixed_idx[0] - fixed_idx[1]
        lens = [a, b, c]
        if lens[free] <= 1e-14:
            continue
        for v0 in (0.0, 1.0):
            for v1 in (0.0, 1.0):
                rem = 0.5 - lens[fixed_idx[0]] * v0 - lens[fixed_idx[1]] * v1
                pf = rem / lens[free]
                if -1e-12 <= pf <= 1.0 + 1e-12:
                    p = [0.0, 0.0, 0.0]
                    p[fixed_idx[0]] = v0
                    p[fixed_idx[1]] = v1
                    p[free] = min(1.0, max(0.0, pf))
                    pts.append(p)
    # Also handle exact corners in {0,1}^3
    for pA in (0.0, 1.0):
        for pB in (0.0, 1.0):
            for pC in (0.0, 1.0):
                if abs(a*pA + b*pB + c*pC - 0.5) < 1e-11:
                    pts.append([pA, pB, pC])
    # Constraints: c0*x + c1*y + c2*z >= 0.02, with x,y,z >= 0
    # Solve 3-var LP by enumerating all vertices (intersections of 3 planes among constraints + x,y,z=0)
    cons = []
    for pA, pB, pC in pts:
        row = np.array([pB*pC, pA*pC, pA*pB], dtype=float)
        if np.all(row <= 1e-14):
            return 1e9  # zero-edge half exists!
        cons.append((row, 0.02))
    # Add non-negativity
    all_planes = cons + [(np.array([1.,0.,0.]), 0.0), (np.array([0.,1.,0.]), 0.0), (np.array([0.,0.,1.]), 0.0)]
    best = 1e9
    m = len(all_planes)
    for i in range(m):
        for j in range(i+1, m):
            for k in range(j+1, m):
                M = np.vstack([all_planes[i][0], all_planes[j][0], all_planes[k][0]])
                if abs(np.linalg.det(M)) < 1e-14:
                    continue
                rhs = np.array([all_planes[i][1], all_planes[j][1], all_planes[k][1]])
                sol = np.linalg.solve(M, rhs)
                if np.all(sol >= -1e-11):
                    ok = True
                    for row, r in cons:
                        if float(row @ sol) < r - 1e-11:
                            ok = False
                            break
                    if ok:
                        val = float(np.sum(sol))
                        if val < best:
                            best = val
    return best

# Check minimum of F3(a, b, c) for FIXED N = a+b+c and max class a <= 0.4!
print("=== Exact F3(a, b, c) vs R1's general TF bound F_R1(N) ===")
def F_R1(N):
    u = N - 0.5
    if u <= 0: return 0.0
    if 10 * u <= 1.0:
        return 0.02 + 0.08 * u + 0.16 * u * u
    return 401.0/20000.0 + 0.083 * u + 0.125 * u * u

for N in [0.55, 0.60, 0.65, 0.70, 0.72, 0.74, 0.76, 0.80, 0.85, 0.90, 1.00]:
    min_f3 = 1e9
    best_abc = None
    for a in np.linspace(N/3.0, min(0.3999, N), 60):
        for b in np.linspace(max(0.0, (N - a)/2.0), min(a, N - a), 60):
            c = N - a - b
            if c < -1e-9: continue
            c = max(0.0, c)
            v = F3_exact(a, b, c)
            if v < min_f3:
                min_f3 = v; best_abc = (a, b, c)
    # Also check with a = 1/3 fixed (if N >= 1/3)
    f3_bal = F3_exact(min(1/3, N), (N - min(1/3, N))/2, (N - min(1/3, N))/2) if N <= 1.0 else 0
    print(f"N={N:.2f} (u={N-0.5:.2f}): F_R1={F_R1(N):.5f} | min_F3={min_f3:.5f} at {np.round(best_abc,3)} | F3(a=1/3,sym)={f3_bal:.5f}")

# NOW TEST: What lower bound on e(G) does e - 4*e^2 >= min_F3(1 - 2*e) (OR Jensen over d(v)) give?!
print("\n=== Testing e - 4e^2 vs min_F3(1 - 2e) (1-step Cauchy-Schwarz!) ===")
for e in np.linspace(0.12, 0.16, 21):
    N = 1.0 - 2.0 * e
    min_f3 = 1e9
    for a in np.linspace(N/3.0, min(0.3999, N), 50):
        for b in np.linspace(max(0.0, (N - a)/2.0), min(a, N - a), 50):
            c = max(0.0, N - a - b)
            v = F3_exact(a, b, c)
            if v < min_f3: min_f3 = v
    lhs = e - 4.0 * e * e
    print(f"e={e:.4f} (N=1-2e={N:.4f}): e-4e^2={lhs:.5f} vs min_F3(1-2e)={min_f3:.5f}  (gap={lhs - min_f3:+.5f})")
