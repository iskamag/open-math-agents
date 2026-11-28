"""Embedding search and leaf allocation."""

from __future__ import annotations

import itertools
import random
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from core import DTree
from tournaments import Tournament


# ---------------------------------------------------------------------------
# V+/V- constrained embedding of the heart
# ---------------------------------------------------------------------------

def find_vpvm_embedding(G: Tournament, H: DTree, P: FrozenSet[int], M: FrozenSet[int],
                        n_tree: int) -> Optional[Dict[int, int]]:
    """Find an injective phi: V(H) -> V(G) preserving H's arcs with phi(P) subset V+
    and phi(M) subset V-.  Returns the map or None."""
    Vp = G.Vplus(n_tree)
    Vm = G.Vminus(n_tree)
    # candidate sets
    cand = []
    for v in range(H.n):
        if v in P and v in M:
            c = Vp & Vm  # impossible (V+ and V- are disjoint)
        elif v in P:
            c = Vp
        elif v in M:
            c = Vm
        else:
            c = set(range(G.n))
        cand.append(c)
    # order vertices: most constrained first (fewest candidates), but keep connectivity
    order = sorted(range(H.n), key=lambda v: (len(cand[v]), -H.deg(v)))
    # We need the search to place vertices so that arcs to already-placed are checkable.
    # Build a BFS order from the first vertex in `order`.
    start = order[0]
    bfs = [start]
    seen = {start}
    queue = [start]
    while queue:
        u = queue.pop(0)
        m = H.und[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            if v not in seen:
                seen.add(v)
                bfs.append(v)
                queue.append(v)
            m ^= b
    # bfs is a valid order where each vertex after the first has a placed neighbour
    phi: Dict[int, int] = {}
    used = 0

    def rec(idx: int) -> bool:
        nonlocal used
        if idx == H.n:
            return True
        v = bfs[idx]
        # candidates from already-placed neighbours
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
        base = cand[v]
        if allowed is None:
            it = iter(sorted(base))
        else:
            it = (x for x in range(G.n) if (allowed >> x) & 1 and x in base)
        for x in it:
            if (used >> x) & 1:
                continue
            phi[v] = x
            used |= 1 << x
            if rec(idx + 1):
                return True
            used &= ~(1 << x)
            del phi[v]
        return False

    return dict(phi) if rec(0) else None


# ---------------------------------------------------------------------------
# Bipartite matching for leaf allocation
# ---------------------------------------------------------------------------

def _matching(len_l: int, len_r: int, adj: Sequence[Set[int]]) -> Optional[Dict[int, int]]:
    """Hopcroft-Karp style simple augmenting matching.  adj[i] = neighbours of left i."""
    match_l = [-1] * len_l
    match_r = [-1] * len_r

    def try_kuhn(u: int, visited: Set[int]) -> bool:
        for v in adj[u]:
            if v in visited:
                continue
            visited.add(v)
            if match_r[v] == -1 or try_kuhn(match_r[v], visited):
                match_r[v] = u
                match_l[u] = v
                return True
        return False

    for u in range(len_l):
        if match_l[u] == -1:
            if not try_kuhn(u, set()):
                return None
    return {u: match_l[u] for u in range(len_l)}


def allocate_leaves(G: Tournament, H: DTree, P: FrozenSet[int], M: FrozenSet[int],
                    a: Sequence[int], b: Sequence[int], phi: Dict[int, int]):
    """Given the heart embedding phi, allocate all leaves.  Returns a list of
    (leaf_vertex_id, position) or None."""
    leaves = []  # (type, core vertex)
    for v in range(H.n):
        for _ in range(a[v]):
            leaves.append(("out", v))
        for _ in range(b[v]):
            leaves.append(("in", v))
    if not leaves:
        return []
    used_positions = set(phi.values())
    # build candidate sets
    cand_sets: List[Set[int]] = []
    for (typ, v) in leaves:
        if typ == "out":
            nbrs = G.out[phi[v]]
        else:
            nbrs = G.inn[phi[v]]
        s = set()
        m = nbrs
        while m:
            bb = m & -m
            q = bb.bit_length() - 1
            if q not in used_positions:
                s.add(q)
            m ^= bb
        cand_sets.append(s)
    match = _matching(len(leaves), G.n, cand_sets)
    if match is None:
        return None
    return [(leaves[i], match[i]) for i in range(len(leaves))]


# ---------------------------------------------------------------------------
# Exact embedding of a full tree (for cross-checking)
# ---------------------------------------------------------------------------

def embed_tree_exact(D: DTree, G: Tournament) -> Optional[Dict[int, int]]:
    """Exact backtracking embedding of an oriented tree into a tournament."""
    n = D.n
    # order by BFS from a vertex of max degree
    root = max(range(n), key=lambda v: D.deg(v))
    bfs = [root]
    seen = {root}
    queue = [root]
    while queue:
        u = queue.pop(0)
        m = D.und[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            if v not in seen:
                seen.add(v)
                bfs.append(v)
                queue.append(v)
            m ^= b
    # better: order by (degree desc) among ready vertices
    phi: Dict[int, int] = {}
    used = 0
    # candidate pruning: a vertex with out-degree d needs image out-degree >= d
    min_out = [D.outdeg(v) for v in range(n)]
    min_in = [D.indeg(v) for v in range(n)]

    def rec(idx: int) -> bool:
        nonlocal used
        if idx == n:
            return True
        v = bfs[idx]
        allowed = None
        for u in range(n):
            if u in phi:
                if D.has(u, v):
                    s = G.out[phi[u]]
                elif D.has(v, u):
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
            if G.outdeg(x) < min_out[v] or G.indeg(x) < min_in[v]:
                continue
            phi[v] = x
            used |= 1 << x
            if rec(idx + 1):
                return True
            used &= ~(1 << x)
            del phi[v]
        return False

    return dict(phi) if rec(0) else None


# ---------------------------------------------------------------------------
# Verification of a full tree embedding
# ---------------------------------------------------------------------------

def verify_embedding(D: DTree, G: Tournament, phi: Dict[int, int]) -> bool:
    if len(set(phi.values())) != D.n:
        return False
    for (u, v) in D.arcs:
        if not G.has(phi[u], phi[v]):
            return False
    return True
