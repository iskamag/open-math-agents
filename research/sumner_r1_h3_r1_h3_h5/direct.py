"""Direct middle-window allocation for heart size 5.

Lemma (direct allocation, h=5, n-k=5).  Let D have heart H (5 vertices) and leaf
demands a_v (out-leaves, v in P) and b_v (in-leaves, v in M), a+b = k, m = 2k+8.
Let sigma be a median order.  Choose a window [c, c+W-1], c = 2b + t, and an
embedding j : V(H) -> [0,W-1] (all H-arcs present in the window pattern).
Define, for each v,
   insupply(v)  = (c + j(v))/2 - z_{j(v)},   z_j = #{q in [c, c+j-1] : v_q -> v_{c+j}}
   outsupply(v) = (m-1-c-j(v))/2 - y_{j(v)}, y_j = #{q in (c+j, c+W-1] : v_{c+j} -> v_q}
Then the leaves can be allocated disjointly (Hall) whenever
   b <= min_{v in M} insupply(v)   and   a <= min_{v in P} outsupply(v).
Indeed the in-leaves are matched into [0, c-1] and the out-leaves into [c+W, m-1];
the two regions are disjoint, and Hall's condition for a subset S reduces to
sum_{S} b_v <= max_{v in S} insupply(v) >= min_{v in M} insupply(v) >= b.

Since c = 2b+t and m-1 = 2a+2b+7 the two conditions become
   t + j(v) >= 2 z_{j(v)}   for all v in M,
   t + j(v) <= 7 - 2 y_{j(v)} for all v in P.
"""

from __future__ import annotations

import itertools
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from core import DTree
from patterns import Pattern, gen_patterns
from plans import Case, enumerate_cases


def embedding_ok(H: DTree, pat: Pattern, j: Dict[int, int]) -> bool:
    for (u, v) in H.arcs:
        if not ((pat[j[u]] >> j[v]) & 1):
            return False
    return True


def all_embeddings(H: DTree, pat: Pattern, W: int):
    """All injective maps j: V(H) -> [0,W-1] realising H's arcs."""
    res = []
    for perm in itertools.permutations(range(W), 5):
        j = {i: perm[i] for i in range(5)}
        if embedding_ok(H, pat, j):
            res.append(j)
    return res


def zy(pat: Pattern, W: int, c: int, jv: int):
    """z = #{q in [c, c+jv-1] : v_q -> v_{c+jv}}, y = #{q in (c+jv, c+W-1] : v_{c+jv}->v_q}.
    The pattern is on local positions 0..W-1 (position c+t is local t)."""
    z = sum(1 for q in range(0, jv) if (pat[q] >> jv) & 1)
    y = sum(1 for q in range(jv + 1, W) if (pat[jv] >> q) & 1)
    return z, y


def direct_condition(H: DTree, P: FrozenSet[int], M: FrozenSet[int],
                     pat: Pattern, W: int, tmin: int, tmax: int) -> bool:
    """Is there t in [tmin,tmax] and an embedding j with the two Hall conditions?"""
    for j in all_embeddings(H, pat, W):
        okt = False
        for t in range(tmin, tmax + 1):
            ok = True
            for v in M:
                z, _ = zy(pat, W, 0, j[v])
                if t + j[v] < 2 * z:
                    ok = False
                    break
            if ok:
                for v in P:
                    _, y = zy(pat, W, 0, j[v])
                    if t + j[v] > 7 - 2 * y:
                        ok = False
                        break
            if ok:
                okt = True
                break
        if okt:
            return True
    return False


if __name__ == "__main__":
    import time
    t0 = time.time()
    cases = enumerate_cases()
    print("cases:", len(cases))
    # window fit: t >= -2b (c>=0) and t <= 2a+8-W (c+W-1 <= m-1); since a,b symbolic
    # with a+b>=5, take the widest range that works for some a,b: a,b>=1 => a can be
    # large, b>=1; for W=5 the range [-2b, 2a+3] contains [-1,4] whenever a>=1,b>=1.
    # We use t in [-2, 5] (covers all a,b>=1 cases).
    pats = {W: gen_patterns(W) for W in (5, 6, 7)}
    print({W: len(p) for W, p in pats.items()})
    bad = {W: [] for W in (5, 6, 7)}
    for c in cases:
        for W in (5, 6, 7):
            if any(not direct_condition(c.H, c.P, c.M, pat, W, -2, 5) for pat in pats[W]):
                bad[W].append(c)
    for W in (5, 6, 7):
        print(f"W={W}: cases failing some pattern: {len(bad[W])}")
    # summarize failures by (|P|,|M|)
    from collections import Counter
    for W in (5, 6, 7):
        cnt = Counter((len(c.P), len(c.M)) for c in bad[W])
        print(f"  W={W} by (|P|,|M|):", sorted(cnt.items()))
    print("time %.1fs" % (time.time() - t0))
