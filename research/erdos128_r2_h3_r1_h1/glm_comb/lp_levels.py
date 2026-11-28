"""Abstract LP: given only the level-set constraints
     f(s) + g(a-s) <= a   (0<=s<=a),   0<=f<=b, 0<=g<=c, f,g non-increasing,
   maximise  min( (1/b) int f , (1/c) int g ).
Compare with the target  tau = 1/(50*(1/2 - a))   (normalised n=1).
If max <= tau, Conjecture B' follows from the level-set constraints alone.
"""
import numpy as np
from scipy.optimize import linprog


def solve(a, b, c, N=200):
    # variables: f_0..f_{N-1}, g_0..g_{N-1}, t   (maximise t)
    # s_i = i*a/(N-1);  f_i = f(s_i); g_i = g(s_i)
    nv = 2 * N + 1
    cvec = np.zeros(nv)
    cvec[-1] = -1.0  # maximise t
    A_ub, b_ub = [], []
    s = np.array([i * a / (N - 1) for i in range(N)])

    def idxg(sval):
        # index j with s_j closest to a - sval
        return int(round((a - sval) * (N - 1) / a))

    # f_i + g_{a-s_i} <= a
    for i in range(N):
        row = np.zeros(nv)
        row[i] = 1
        row[N + idxg(s[i])] = 1
        A_ub.append(row)
        b_ub.append(a)
    # (1/b) * (a/N) sum f >= t   ->  -sum f * (a/(N b)) + t <= 0
    row = np.zeros(nv)
    row[:N] = -a / (N * b)
    row[-1] = 1
    A_ub.append(row)
    b_ub.append(0.0)
    row = np.zeros(nv)
    row[N:2 * N] = -a / (N * c)
    row[-1] = 1
    A_ub.append(row)
    b_ub.append(0.0)
    # monotonicity f_i >= f_{i+1}
    for i in range(N - 1):
        row = np.zeros(nv)
        row[i + 1] = 1
        row[i] = -1
        A_ub.append(row)
        b_ub.append(0.0)
        row = np.zeros(nv)
        row[N + i + 1] = 1
        row[N + i] = -1
        A_ub.append(row)
        b_ub.append(0.0)
    bounds = [(0, b)] * N + [(0, c)] * N + [(0, None)]
    res = linprog(cvec, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    return -res.fun if res.success else np.nan


if __name__ == "__main__":
    print(f"{'a':>6s} {'b':>6s} {'c':>6s} {'LPmax':>9s} {'tau':>9s} {'LP/tau':>8s}")
    for a in [1/3, 0.34, 0.36, 0.38, 0.39, 0.399, 0.4]:
        for (b, c) in [(a, 1 - 2 * a), (1 - 2 * a, a), ((1 - a) / 2, (1 - a) / 2),
                       (0.5 * (a + (1 - 2 * a)), 1 - a - 0.5 * (a + (1 - 2 * a)))]:
            if b < 1 - 2 * a - 1e-12 or c < 1 - 2 * a - 1e-12 or b > a + 1e-12 or c > a + 1e-12:
                continue
            v = solve(a, b, c)
            tau = 1.0 / (50 * (0.5 - a))
            print(f"{a:6.3f} {b:6.3f} {c:6.3f} {v:9.5f} {tau:9.5f} {v/tau:8.3f}")
