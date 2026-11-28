"""Find hard H1-feasible weighted graphs using the parent's tuned SA, then
verify the two-family conjecture and compute the LP certificate Psi.
"""
import sys, os
import numpy as np
sys.path.insert(0, "/home/iskam/src/vibe/maths/e128_h3_tri")
from opt_3col import sa_search, exact_min_half_small, max_indep_weight_small, fast_min_half
import search
from core import min_half_exact, alpha_exact, F1_sort, Xu_family
from test_claimC import bipartite


def weighted_psi(A, w, part):
    """Weighted version of Psi: min over independent class-sets S with bipartite
    complement of  min { sum_{v in S'} d_S(v) y_v : y in [0,1], sum w_v y_v = 1/2 - w(S),
    y_u + y_v <= 1 for u~v in complement }  (LP, integral-extreme-point)."""
    from scipy.optimize import linprog
    m = A.shape[0]
    best = np.inf
    arg = None
    # enumerate independent sets of classes
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        ok = all(not A[i, j] for i, j in __import__("itertools").combinations(S, 2))
        if not ok:
            continue
        comp = [i for i in range(m) if i not in S]
        if not bipartite(A, comp):
            continue
        a = float(w[S].sum())
        q = 0.5 - a
        if q < -1e-12:
            continue
        if q < 1e-12:
            best = 0.0
            arg = (S, None)
            continue
        if float(w[comp].sum()) < q - 1e-12:
            continue
        dS = A[np.ix_(comp, S)] @ w[S] if S else np.zeros(len(comp))
        mm = len(comp)
        A_ub, b_ub = [], []
        for ii in range(mm):
            for jj in range(ii + 1, mm):
                if A[comp[ii], comp[jj]]:
                    row = np.zeros(mm)
                    row[ii] = 1
                    row[jj] = 1
                    A_ub.append(row)
                    b_ub.append(1.0)
        res = linprog(dS, A_ub=np.array(A_ub) if A_ub else None,
                      b_ub=np.array(b_ub) if b_ub else None,
                      A_eq=w[comp].reshape(1, -1), b_eq=np.array([q]),
                      bounds=[(0, 1)] * mm, method="highs")
        if res.success and res.fun < best:
            best = float(res.fun)
            arg = (S, res.x)
    return best, arg


def report(label, A, w, part):
    d = search.eval_weighted(A, w, part, exact=True)
    ps, arg = weighted_psi(A, w, part)
    print(f"--- {label} (m={A.shape[0]}) ---")
    print("  A =", A.astype(int).tolist())
    print("  part =", part.tolist())
    print("  w =", np.round(w, 5).tolist())
    print(f"  min_half={d['mh']:.6f}  alpha={d['alpha']:.4f}  e={d['e']:.4f}  "
          f"D2={d['D2']:.4f}  classes={np.round(d['Wc'],3)}")
    print(f"  eAB={d['eAB']:.4f} eAC={d['eAC']:.4f} eBC={d['eBC']:.4f}")
    print(f"  F1={d['F1']:.6f}  min Xu={d['Xu']:.6f}  min(F1,Xu)={min(d['F1'],d['Xu']):.6f}")
    print(f"  Psi(best good IS) = {ps:.6f}   [E0 = 0.020000]   arg S={arg[0] if arg else None}")
    return d, ps


if __name__ == "__main__":
    import itertools
    cases = []
    # 1. unconstrained
    for (na, nb, nc) in [(4, 4, 4), (5, 4, 3), (5, 5, 5), (4, 3, 3)]:
        for seed in range(4):
            v, al, ed, cs, bA, bw = sa_search(na, nb, nc, alpha_cap=None, steps=1500, seed=seed)
            cases.append((f"unconstrained ({na},{nb},{nc}) s{seed}", bA, bw, np.array([0]*na+[1]*nb+[2]*nc)))
    # 2. alpha <= 0.39
    for (na, nb, nc) in [(4, 4, 4), (5, 4, 3), (5, 5, 5)]:
        for seed in range(4):
            v, al, ed, cs, bA, bw = sa_search(na, nb, nc, alpha_cap=0.39, steps=2000, seed=100+seed)
            if al <= 0.395:
                cases.append((f"alpha<=0.39 ({na},{nb},{nc}) s{seed}", bA, bw, np.array([0]*na+[1]*nb+[2]*nc)))
    # sort by min_half
    scored = []
    for lab, A, w, part in cases:
        d = search.eval_weighted(A, w, part, exact=True)
        scored.append((d["mh"], lab, A, w, part))
    scored.sort(key=lambda t: -t[0])
    for mh, lab, A, w, part in scored[:8]:
        report(lab, A, w, part)
