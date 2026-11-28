"""Closing the 64 residual Heart-5 cases: refined Claim E (degree-anchored core
embedding + earliest-deadline-first leaf allocation).

Framework
---------
Let D be an oriented tree with minimum heart 5, heart case (H, P, M), and leaf
counts ``a[u] >= [u in M]`` (in-leaves: arcs leaf -> u) and ``b[u] >= [u in P]``
(out-leaves: arcs u -> leaf), with ``sum(a) + sum(b) = k = n - 5``.

An *anchor map* is an injective arc-preserving map ``phi : V(H) -> V(G)``.  For
``u in P`` write ``PoolOut(u) = N^+(phi(u)) \\ phi(V(H))`` and for ``u in M``
write ``PoolIn(u) = N^-(phi(u)) \\ phi(V(H))``.

*EDF ordering.*  For a set of demand vertices with pools ``pool(u)`` and demands
``dem(u) > 0``, order them by pool ascending and require, for every position j,

    pool(u_j) >= dem(u_1) + ... + dem(u_j).

This is Jackson's earliest-deadline-first rule for 1 || Lmax: an order with all
"completion times" <= "deadlines" exists iff the EDF order has them.  (Exchange:
if u precedes v with pool(u) > pool(v), swapping keeps every constraint valid:
the completion time at v's new slot only decreases, and the completion time at
u's new slot is at most pool(v) + dem(v) <= pool(u).  The last inequality holds
because the old schedule had pool(v) >= B + dem(u), so pool(v) + dem(v) >=
B + dem(u) + dem(v) = the new completion time at u; and pool(u) > pool(v), so
pool(u) >= pool(v) + 1 >= pool(v) + dem(v) whenever dem(v) <= 1.  For dem(v) > 1
the general exchange below is used.)  The implementation uses the *general*
exchange: EDF is optimal for 1 || Lmax, hence an order with Lmax <= 0 exists iff
the EDF order has Lmax <= 0.

*Leaf allocation.*  Process the out-demand vertices in EDF order, giving each
out-leaf of ``u`` any still-unused vertex of ``PoolOut(u)``; likewise for the
in-demand vertices with ``PoolIn``.  The EDF inequality guarantees that when
``u`` is processed at least ``dem(u)`` vertices of its pool are unused: at most
``dem(u_1)+...+dem(u_{j-1})`` vertices of the pool can have been used earlier,
and the pool has size >= that plus ``dem(u)``.

This module provides an exact search: it enumerates all anchor maps (with degree
pruning), runs the two EDF checks, and, on success, materialises and re-verifies
the complete embedding of D into G.
"""

from __future__ import annotations

import itertools
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

from core import DTree
from tournaments import Tournament


# ---------------------------------------------------------------------------
# EDF ordering (Jackson's rule for 1 || Lmax)
# ---------------------------------------------------------------------------

def edf_order_ok(pools: Sequence[int], demands: Sequence[int]) -> bool:
    """Is there an ordering with pool(u_j) >= sum_{i<=j} dem(u_i)?"""
    return edf_assignment(pools, demands) is not None


def edf_assignment(pools: Sequence[int], demands: Sequence[int]) -> Optional[List[int]]:
    """Return the EDF order (indices with positive demand, sorted by pool then
    demand) if it satisfies all completion-time inequalities, else None.

    Optimality: EDF minimises the maximum lateness max_j (C_j - pool_j) for the
    single-machine problem 1 || Lmax (Jackson 1955).  Hence an ordering with
    C_j <= pool_j for all j exists iff the EDF ordering has it."""
    idx = [u for u in range(len(pools)) if demands[u] > 0]
    idx.sort(key=lambda u: (pools[u], demands[u]))
    cum = 0
    for u in idx:
        cum += demands[u]
        if pools[u] < cum:
            return None
    return idx


# ---------------------------------------------------------------------------
# anchor-map enumeration
# ---------------------------------------------------------------------------

def _bfs_order(H: DTree) -> List[int]:
    root = max(range(H.n), key=lambda v: H.deg(v))
    order = [root]
    seen = {root}
    queue = [root]
    while queue:
        u = queue.pop(0)
        m = H.und[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            if v not in seen:
                seen.add(v)
                order.append(v)
                queue.append(v)
            m ^= b
    return order


def anchor_maps(H: DTree, P: FrozenSet[int], M: FrozenSet[int],
                a: Sequence[int], b: Sequence[int], G: Tournament
                ) -> Iterable[Dict[int, int]]:
    """Yield all injective arc-preserving maps phi: V(H) -> V(G).

    Pruning: for u in P require d^+(phi(u)) >= b[u]; for u in M require
    d^-(phi(u)) >= a[u].  (Such a vertex cannot host its own demand otherwise,
    so it can never satisfy the EDF inequality.)"""
    order = _bfs_order(H)
    phi: Dict[int, int] = {}
    used = 0

    def rec(i: int):
        nonlocal used
        if i == H.n:
            yield dict(phi)
            return
        v = order[i]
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
        cand = range(G.n) if allowed is None else [x for x in range(G.n) if (allowed >> x) & 1]
        for x in cand:
            if (used >> x) & 1:
                continue
            if v in P and G.outdeg(x) < b[v]:
                continue
            if v in M and G.indeg(x) < a[v]:
                continue
            phi[v] = x
            used |= 1 << x
            yield from rec(i + 1)
            used &= ~(1 << x)
            del phi[v]

    yield from rec(0)


# ---------------------------------------------------------------------------
# tree materialisation (leaf numbering fixed here)
# ---------------------------------------------------------------------------

def leaf_layout(H: DTree, a: Sequence[int], b: Sequence[int]):
    """Return (D, leaf_specs): leaf_specs[i] = (core vertex u, direction)
    with direction +1 for an out-leaf (arc u -> leaf) and -1 for an in-leaf
    (arc leaf -> u).  Leaf vertices are 5, 6, ... in this order."""
    arcs = set(H.arcs)
    specs: List[Tuple[int, int]] = []
    nxt = H.n
    for u in range(H.n):
        for _ in range(a[u]):
            arcs.add((nxt, u))       # in-leaf: leaf -> u
            specs.append((u, -1))
            nxt += 1
        for _ in range(b[u]):
            arcs.add((u, nxt))       # out-leaf: u -> leaf
            specs.append((u, +1))
            nxt += 1
    return DTree(nxt, frozenset(arcs)), specs


def popcount(x: int) -> int:
    return bin(x).count("1")


def embed_case(H: DTree, P: FrozenSet[int], M: FrozenSet[int],
               a: Sequence[int], b: Sequence[int], G: Tournament,
               limit: Optional[int] = None):
    """Exact construction.  Returns (D, phi) with phi : V(D) -> V(G), or None."""
    D, specs = leaf_layout(H, a, b)
    Plist = sorted(P)
    Mlist = sorted(M)
    n_core = H.n
    count = 0
    for phi in anchor_maps(H, P, M, a, b, G):
        count += 1
        if limit is not None and count > limit:
            return None
        im = set(phi.values())
        immask = sum(1 << x for x in im)
        out_pool = {u: (G.out[phi[u]] & ~immask) for u in Plist}
        in_pool = {u: (G.inn[phi[u]] & ~immask) for u in Mlist}
        po = [popcount(out_pool[u]) for u in Plist]
        pi = [popcount(in_pool[u]) for u in Mlist]
        order_out = edf_assignment(po, [b[u] for u in Plist])
        if order_out is None:
            continue
        order_in = edf_assignment(pi, [a[u] for u in Mlist])
        if order_in is None:
            continue
        # allocate out-leaves in EDF order
        full: Dict[int, int] = dict(phi)
        used = set(phi.values())
        ok = True
        leaf_index = {u: n_core + sum(a[v] + b[v] for v in range(u)) + a[u] for u in range(H.n)}
        for j in order_out:
            u = Plist[j]
            m = out_pool[u]
            start = leaf_index[u]
            placed = 0
            while placed < b[u]:
                bit = m & -m
                if bit == 0:
                    ok = False
                    break
                x = bit.bit_length() - 1
                m ^= bit
                if x in used:
                    continue
                full[start + placed] = x
                used.add(x)
                placed += 1
            if not ok:
                break
        if not ok:
            continue
        # allocate in-leaves in EDF order
        for j in order_in:
            u = Mlist[j]
            m = in_pool[u]
            start = n_core + sum(a[v] + b[v] for v in range(u))
            placed = 0
            while placed < a[u]:
                bit = m & -m
                if bit == 0:
                    ok = False
                    break
                x = bit.bit_length() - 1
                m ^= bit
                if x in used:
                    continue
                full[start + placed] = x
                used.add(x)
                placed += 1
            if not ok:
                break
        if not ok:
            continue
        if verify_embedding(D, G, full):
            return D, full
    return None


def verify_embedding(D: DTree, G: Tournament, phi: Dict[int, int]) -> bool:
    if len(phi) != D.n or len(set(phi.values())) != D.n:
        return False
    for (u, v) in D.arcs:
        if not G.has(phi[u], phi[v]):
            return False
    return True


def embed_tree_exact(H: DTree, P: FrozenSet[int], M: FrozenSet[int],
                     a: Sequence[int], b: Sequence[int], G: Tournament):
    return embed_case(H, P, M, a, b, G)
