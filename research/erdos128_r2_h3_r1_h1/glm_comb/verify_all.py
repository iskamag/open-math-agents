"""Comprehensive verification of the two-family conjecture and all candidate
certificates, across many families, with emphasis on the H1 regime alpha < 2n/5.

Certificates computed for every weighted 3-colourable TF graph (A, w, part):
  mh      : exact  min_{0<=x<=w, |x|=1/2} e(x)
  F1      : F1_sort  (all of a class + cheapest fill from another class)
  Xu      : min_u X_u
  T6      : Theorem 6 with A = a maximum independent set (bipartite complement)
  Psi     : LP  min { e(I u T) : I indep with bipartite complement, T indep fill }
"""
import sys
import numpy as np
from itertools import combinations, product
from scipy.optimize import linprog
sys.path.insert(0, "/home/iskam/src/vibe/maths/e128_h3_tri")
from core import (min_half_exact, alpha_exact, F1_sort, Xu_family, c5, petersen,
                  cycle, mobius, andrasfai, blowup, color3, is_tf)
from c5_exact import min_half_enum
from test_claimC import bipartite
import search


def weighted_psi(A, w):
    m = A.shape[0]
    best = np.inf
    arg = None
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        if not all(not A[i, j] for i, j in combinations(S, 2)):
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
        cost = dS * w[comp]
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
        res = linprog(cost, A_ub=np.array(A_ub) if A_ub else None,
                      b_ub=np.array(b_ub) if b_ub else None,
                      A_eq=w[comp].reshape(1, -1), b_eq=np.array([q]),
                      bounds=[(0, 1)] * mm, method="highs")
        if res.success and res.fun < best:
            best = float(res.fun)
            arg = (S, res.x)
    return best, arg


def weighted_thm6(A, w):
    """Theorem 6 with A = a maximum independent class-set with bipartite complement."""
    m = A.shape[0]
    best = np.inf
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        if not all(not A[i, j] for i, j in combinations(S, 2)):
            continue
        comp = [i for i in range(m) if i not in S]
        if not bipartite(A, comp):
            continue
        a = float(w[S].sum())
        q = 0.5 - a
        if q <= 1e-12:
            best = 0.0
            continue
        # bipartition of comp
        col = {}
        ok = True
        for s in comp:
            if s in col:
                continue
            col[s] = 0
            stack = [s]
            while stack:
                u = stack.pop()
                for v in comp:
                    if A[u, v]:
                        if v not in col:
                            col[v] = 1 - col[u]
                            stack.append(v)
                        elif col[v] == col[u]:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                break
        if not ok:
            continue
        # both bipartition orientations
        for flip in (0, 1):
            B = [v for v in comp if col[v] == flip]
            C = [v for v in comp if col[v] == 1 - flip]
            if sum(w[v] for v in B) < q - 1e-12 or sum(w[v] for v in C) < q - 1e-12:
                continue
            dS = A[:, S] @ w[S] if S else np.zeros(m)
            # sorted fill from B
            def fill(P):
                rem = q
                cst = 0.0
                for v in sorted(P, key=lambda i: dS[i]):
                    take = min(w[v], rem)
                    cst += take * dS[v]
                    rem -= take
                    if rem <= 1e-15:
                        break
                return cst
            eB = fill(B)
            eC = fill(C)
            best = min(best, eB, eC)
    return best


def eval_all(A, w, part, verbose=False):
    d = search.eval_weighted(A, w, part, exact=True)
    ps, arg = weighted_psi(A, w)
    t6 = weighted_thm6(A, w)
    out = dict(mh=d["mh"], F1=d["F1"], Xu=d["Xu"], Psi=ps, T6=t6,
               alpha=d["alpha"], e=d["e"], D2=d["D2"], Wc=d["Wc"],
               eij=(d["eAB"], d["eAC"], d["eBC"]), fam=min(d["F1"], d["Xu"]))
    return out


def h1_ok(d, slack=1e-9):
    """Check the H1 side conditions (normalised)."""
    if d["alpha"] >= 0.4 - 1e-9:
        return False
    if any(W <= 0.2 for W in d["Wc"]):
        return False
    if any(e <= 0.03 for e in d["eij"]):
        return False
    if d["D2"] <= 121 / 4050:
        return False
    if d["e"] <= 0.12:
        return False
    return True


# ------------------------------------------------------------------ families

def gen_petersen_blowups(nmax=40, rng=None):
    """Petersen blow-ups as 10-twin-class weighted graphs (exact, no 2^n DP)."""
    rng = rng or np.random.default_rng(0)
    H = petersen().astype(float)
    col = color3(petersen())
    out = []
    for _ in range(500):
        mult = rng.integers(1, 5, size=10)
        n = int(mult.sum())
        if n % 2:
            continue
        w = mult / float(n)
        out.append((H, w, np.array(col)))
    return out


def gen_andrasfai():
    out = []
    for m in [3, 5, 7]:
        A = andrasfai(m)
        n = A.shape[0]
        col = color3(A)
        out.append((A.astype(float), np.ones(n) / n, np.array(col)))
    return out


def gen_mobius():
    out = []
    for n in [8, 10, 12, 14, 16, 18]:
        A = mobius(n)
        col = color3(A)
        out.append((A.astype(float), np.ones(n) / n, np.array(col)))
    return out


def gen_cycles():
    out = []
    for n in range(6, 22, 2):
        A = cycle(n)
        col = color3(A)
        out.append((A.astype(float), np.ones(n) / n, np.array(col)))
    return out


def gen_random_weighted(m=9, n=200, seed=0):
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(n):
        part = rng.integers(0, 3, size=m)
        A = np.zeros((m, m))
        for i in range(m):
            for j in range(i + 1, m):
                if part[i] != part[j] and rng.random() < 0.45:
                    A[i, j] = A[j, i] = 1
        # remove triangles
        for _ in range(30):
            tri = None
            for i in range(m):
                nb = np.where(A[i])[0]
                for a in range(len(nb)):
                    for b in range(a + 1, len(nb)):
                        if A[nb[a], nb[b]]:
                            tri = (i, nb[a], nb[b])
                            break
                    if tri:
                        break
                if tri:
                    break
            if tri is None:
                break
            i, x, y = tri
            A[i, x] = A[x, i] = 0
        w = rng.dirichlet(np.ones(m) * 0.7)
        out.append((A, w, part))
    return out


def summarize(name, cases, restrict_h1=True):
    worst = {k: (-1, None) for k in ["mh", "F1", "Xu", "fam", "Psi", "T6"]}
    cnt = 0
    h1cnt = 0
    for (A, w, part) in cases:
        d = eval_all(A, w, part)
        cnt += 1
        if restrict_h1 and not h1_ok(d):
            continue
        h1cnt += 1
        for k in worst:
            if d[k] > worst[k][0]:
                worst[k] = (d[k], d)
    print(f"[{name}] cases={cnt} H1-feasible={h1cnt}")
    for k in ["mh", "fam", "F1", "Xu", "Psi", "T6"]:
        if worst[k][1] is not None:
            print(f"    max {k:4s} = {worst[k][0]:.6f}   (alpha={worst[k][1]['alpha']:.4f}, "
                  f"Wc={np.round(worst[k][1]['Wc'],3)}, e={worst[k][1]['e']:.4f})")
        else:
            print(f"    max {k:4s} = (none)")
    return worst


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "families"):
        summarize("Petersen blowups", gen_petersen_blowups())
        summarize("Andrasfai", gen_andrasfai())
        summarize("Mobius", gen_mobius())
        summarize("Cycles", gen_cycles())
    if which in ("all", "random"):
        summarize("random weighted", gen_random_weighted(9, 300, 0))
        summarize("random weighted m=10", gen_random_weighted(10, 300, 1))
    if which in ("all", "uncond"):
        summarize("Petersen blowups (no H1 filter)", gen_petersen_blowups(), restrict_h1=False)
        summarize("Andrasfai (no H1 filter)", gen_andrasfai(), restrict_h1=False)
