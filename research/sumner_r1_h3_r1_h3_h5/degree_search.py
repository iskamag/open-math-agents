"""Degree-constrained heart embedding: does it always exist?  Does Hall then hold?"""

from __future__ import annotations

import random
import time
from typing import Dict, List, Optional, Sequence, Tuple

from core import DTree
from embed import _matching
from tournaments import Tournament, gen_adversarial


def degree_embedding_exists(G: Tournament, H: DTree, a: Sequence[int], b: Sequence[int],
                            extra: int = 4, limit: int = 500000) -> bool:
    """Is there an embedding phi with d^+(phi(v)) >= a[v]+extra and d^-(phi(v)) >= b[v]+extra?"""
    demand = [a[v] + b[v] for v in range(H.n)]
    order = sorted(range(H.n), key=lambda v: (-demand[v], -H.deg(v)))
    root = order[0]
    bfs = [root]
    seen = {root}
    queue = [root]
    while queue:
        u = queue.pop(0)
        m = H.und[u]
        while m:
            bb = m & -m
            v = bb.bit_length() - 1
            if v not in seen:
                seen.add(v)
                bfs.append(v)
                queue.append(v)
            m ^= bb
    phi: Dict[int, int] = {}
    used = 0
    cnt = [0]

    def rec(idx: int) -> bool:
        nonlocal used
        if cnt[0] > limit:
            return False
        if idx == H.n:
            cnt[0] += 1
            return True
        v = bfs[idx]
        allowed = None
        for u in range(H.n):
            if u in phi:
                if H.has(u, v):
                    s = G.out[phi[u]]
                elif H.has(v, u):
                    s = G.inn[phi[u]]
                else:
                    continue
                allowed = s if allowed is None else (allowed & s)
        if allowed is None:
            cand = range(G.n)
        else:
            cand = [x for x in range(G.n) if (allowed >> x) & 1]
        for x in cand:
            if (used >> x) & 1:
                continue
            if G.outdeg(x) < a[v] + extra or G.indeg(x) < b[v] + extra:
                continue
            phi[v] = x
            used |= 1 << x
            if rec(idx + 1):
                return True
            used &= ~(1 << x)
            del phi[v]
        return False

    return rec(0)


def hall_ok(G: Tournament, H: DTree, a: Sequence[int], b: Sequence[int],
            phi: Dict[int, int]) -> bool:
    leaves = []
    for v in range(H.n):
        leaves += [("out", v)] * a[v] + [("in", v)] * b[v]
    if not leaves:
        return True
    used = set(phi.values())
    cand = []
    for (typ, v) in leaves:
        nbrs = G.out[phi[v]] if typ == "out" else G.inn[phi[v]]
        s = set()
        m = nbrs
        while m:
            bb = m & -m
            q = bb.bit_length() - 1
            if q not in used:
                s.add(q)
            m ^= bb
        cand.append(s)
    return _matching(len(leaves), G.n, cand) is not None


if __name__ == "__main__":
    from nk5 import nk5_trees_up_to_iso
    from alloc_search import search_embedding_with_alloc
    rng = random.Random(2024)
    trees = nk5_trees_up_to_iso(5)
    print("trees:", len(trees))
    ts = gen_adversarial(10, rng, count=6)
    t0 = time.time()
    for ti, T in enumerate(ts):
        deg_fail = 0
        hall_fail = 0
        for tr in trees:
            D = tr.build()
            if not degree_embedding_exists(T, tr.core, tr.a, tr.b):
                deg_fail += 1
            phi = search_embedding_with_alloc(T, tr.core, tr.a, tr.b, 10)
            if phi is None:
                hall_fail += 1
        print(f"tournament {ti}: degree-embedding fails {deg_fail}, alloc fails {hall_fail}")
    print("time %.1fs" % (time.time() - t0))
