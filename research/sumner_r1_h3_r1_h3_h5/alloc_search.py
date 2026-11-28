"""Search for a heart embedding that admits a valid leaf allocation (Hall)."""

from __future__ import annotations

import itertools
import random
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from core import DTree, NKE5Tree
from embed import _matching, verify_embedding
from tournaments import Tournament


def leaf_alloc_ok(G: Tournament, H: DTree, a: Sequence[int], b: Sequence[int],
                  phi: Dict[int, int]) -> bool:
    """Check Hall's condition for allocating all leaves given the heart embedding."""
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


def search_embedding_with_alloc(G: Tournament, H: DTree, a: Sequence[int],
                                b: Sequence[int], n_tree: int,
                                limit: int = 200000) -> Optional[Dict[int, int]]:
    """Enumerate heart embeddings; return the first that admits a leaf allocation."""
    Vp = G.Vplus(n_tree)
    Vm = G.Vminus(n_tree)
    # candidate order: vertices with positive demand first (most constrained)
    demand = [a[v] + b[v] for v in range(H.n)]
    order = sorted(range(H.n), key=lambda v: (-demand[v], -H.deg(v)))
    # BFS order for arc propagation, but prioritise demand: use order[0] as root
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
    count = [0]

    def rec(idx: int) -> bool:
        nonlocal used
        if count[0] > limit:
            return False
        if idx == H.n:
            count[0] += 1
            return leaf_alloc_ok(G, H, a, b, phi)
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
            # degree pruning: vertex v needs out-degree >= a[v], in-degree >= b[v]
            if G.outdeg(x) < a[v] or G.indeg(x) < b[v]:
                continue
            phi[v] = x
            used |= 1 << x
            if rec(idx + 1):
                return True
            used &= ~(1 << x)
            del phi[v]
        return False

    return dict(phi) if rec(0) else None


if __name__ == "__main__":
    import random
    from tournaments import gen_adversarial
    from nk5 import nk5_trees_up_to_iso
    rng = random.Random(99)
    trees = nk5_trees_up_to_iso(5)
    print("trees:", len(trees))
    ts = gen_adversarial(10, rng, count=4)
    t0 = time.time()
    total_fail = 0
    for ti, T in enumerate(ts):
        fails = 0
        for tr in trees:
            D = tr.build()
            phi = search_embedding_with_alloc(T, tr.core, tr.a, tr.b, 10)
            if phi is None:
                fails += 1
        print(f"tournament {ti}: {fails} trees without alloc-embedding")
        total_fail += fails
    print("total fails:", total_fail, "time %.1fs" % (time.time() - t0))
