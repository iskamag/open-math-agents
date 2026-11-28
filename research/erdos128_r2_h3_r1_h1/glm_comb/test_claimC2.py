"""Refined structural tests in the H1-relevant regime.

(Q1) For TF 3-colourable G with alpha(G) <= k (the regime where min_half can be >0),
     does there EXIST a maximum independent set I with G[V\\I] bipartite?
(Q2) Same, for TF 3-colourable with alpha < 2n/5.
(Q3) For such I, how large is  d_q^B + d_q^C  versus alpha?  (Theorem 6 saving term)
"""
import numpy as np
from itertools import combinations
from core import is_tf, color3, min_half_exact, alpha_exact
from test_claimC import bipartite, max_indep_sets


def exists_good_maxIS(A):
    n = A.shape[0]
    out = []
    for I in max_indep_sets(A):
        comp = [v for v in range(n) if v not in I]
        out.append((I, bipartite(A, comp)))
    return out


def analyze(A):
    n = A.shape[0]
    w = np.ones(n) / n
    mh = min_half_exact(A, w)
    al = alpha_exact(A, w)
    res = exists_good_maxIS(A)
    good = [I for I, ok in res if ok]
    return dict(n=n, mh=mh, alpha=al, nMaxIS=len(res), nGood=len(good),
                good=good, bad=[I for I, ok in res if not ok])


def random_tf_3col(n, rng, p=None):
    if p is None:
        p = rng.uniform(0.2, 0.6)
    part = rng.integers(0, 3, size=n)
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for j in range(i + 1, n):
            if part[i] != part[j] and rng.random() < p:
                A[i, j] = A[j, i] = 1
    for _ in range(20):
        tri = None
        for i in range(n):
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
    if color3(A) is None:
        return None
    return A


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    print("=== Q1/Q2: existence of a maximum independent set with bipartite complement ===")
    for n in [8, 10, 12, 14, 16]:
        cnt = dict(total=0, alpha_le_k=0, alpha_lt_2n5=0, no_good_le_k=0, no_good_lt_2n5=0)
        for _ in range(600 if n <= 12 else 200):
            A = random_tf_3col(n, rng)
            if A is None:
                continue
            w = np.ones(n) / n
            al = alpha_exact(A, w)
            cnt["total"] += 1
            good_exists = any(ok for _, ok in exists_good_maxIS(A))
            if al <= n // 2:
                cnt["alpha_le_k"] += 1
                if not good_exists:
                    cnt["no_good_le_k"] += 1
                    if cnt["no_good_le_k"] <= 2:
                        print("  NO GOOD MAX IS (alpha<=k), n=", n, "alpha=", al)
                        print(A.astype(int))
            if 5 * al < 2 * n - 1e-9:
                cnt["alpha_lt_2n5"] += 1
                if not good_exists:
                    cnt["no_good_lt_2n5"] += 1
        print(f"  n={n}: {cnt}")
