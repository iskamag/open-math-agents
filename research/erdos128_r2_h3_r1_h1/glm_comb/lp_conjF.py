"""Abstract LP for Conjecture F.

Given only  f(s)+g(a-s) <= a  (0<=s<a),  0<=f<=b, 0<=g<=c, f,g non-increasing,
maximise   min( F, G ),   F = sum_s (f(s)-(b-q))_+ ,  G = sum_s (g(s)-(c-q))_+ ,
with q = 1/2 - a,  b+c = 1-a,  2q <= b,c <= a.   (normalised n=1)
Target: F,G <= 1/50 = 0.02.
"""
import numpy as np
from scipy.optimize import linprog


def solve(a, b, c, N=300):
    q = 0.5 - a
    if q <= 0:
        return 0.0
    # variables f_0..f_{N-1}, g_0..g_{N-1}, u_s, v_s (positive parts), t
    # F = sum u, G = sum v ; u_s >= f_s - (b-q), u_s>=0 ; v_s >= g_s - (c-q)
    nv = 2 * N + 2 * N + 1
    cvec = np.zeros(nv)
    cvec[-1] = -1.0
    A_ub, b_ub = [], []
    s = np.array([i * a / (N - 1) for i in range(N)])

    def jg(sval):
        return int(round((a - sval) * (N - 1) / a))

    for i in range(N):
        # f_i + g_{a-s_i} <= a
        row = np.zeros(nv)
        row[i] = 1
        row[N + jg(s[i])] = 1
        A_ub.append(row)
        b_ub.append(a)
        # u_i >= f_i - (b-q)  ->  f_i - u_i <= b-q
        row = np.zeros(nv)
        row[i] = 1
        row[2 * N + i] = -1
        A_ub.append(row)
        b_ub.append(b - q)
        row = np.zeros(nv)
        row[N + i] = 1
        row[3 * N + i] = -1
        A_ub.append(row)
        b_ub.append(c - q)
    # sum u >= t  -> -sum u + t <= 0
    row = np.zeros(nv)
    row[2 * N:3 * N] = -1
    row[-1] = 1
    A_ub.append(row)
    b_ub.append(0.0)
    row = np.zeros(nv)
    row[3 * N:4 * N] = -1
    row[-1] = 1
    A_ub.append(row)
    b_ub.append(0.0)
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
    bounds = [(0, b)] * N + [(0, c)] * N + [(0, None)] * (2 * N) + [(0, None)]
    res = linprog(cvec, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    return -res.fun if res.success else np.nan


if __name__ == "__main__":
    print(f"{'a':>6s} {'b':>6s} {'c':>6s} {'LPmax':>9s} {'1/50':>7s} {'ratio':>7s}")
    for a in [1/3, 0.34, 0.36, 0.38, 0.39, 0.399, 0.4]:
        for (b, c) in [(a, 1 - 2 * a), (1 - 2 * a, a), ((1 - a) / 2, (1 - a) / 2),
                       (0.5 * (a + (1 - 2 * a)), 1 - a - 0.5 * (a + (1 - 2 * a)))]:
            if b < 1 - 2 * a - 1e-12 or c < 1 - 2 * a - 1e-12 or b > a + 1e-12 or c > a + 1e-12:
                continue
            v = solve(a, b, c)
            print(f"{a:6.3f} {b:6.3f} {c:6.3f} {v:9.5f} {0.02:7.4f} {v/0.02:7.3f}")
