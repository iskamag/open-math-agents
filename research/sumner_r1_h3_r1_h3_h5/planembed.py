"""Constructive verification of the h=5 pure-plan glue lemma.

Given a plan (W, s0, s1, pos, fR, fL, delta) for a heart case (H,P,M), a concrete
tree D with those masks, a tournament G and a median order, this module builds the
two greedy interval embeddings and glues them, then checks the result.
"""

from __future__ import annotations

import itertools
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from core import DTree
from tournaments import Tournament


# ---------------------------------------------------------------------------
# greedy interval embedding (Dross-Havet / greedy_right_interval)
# ---------------------------------------------------------------------------

def greedy_right(children: Dict[int, List[int]], roots: Sequence[int], G: Tournament,
                 order: Sequence[int], lo: int, length: int) -> Optional[Dict[int, int]]:
    """Embed the out-branching forest with the given children lists and ordered roots
    into positions [lo, lo+length-1], root j at lo+j.  Returns vertex->position or None."""
    p = len(roots)
    pos_of: Dict[int, int] = {}
    at: Dict[int, int] = {}
    for j, r in enumerate(roots):
        pos_of[r] = lo + j
        at[lo + j] = r
    remaining = set()
    for v, cs in children.items():
        for c in cs:
            remaining.add(c)
    for t in range(lo, lo + length):
        if t < lo + p:
            continue
        # find min s < t with a placed vertex u having an unplaced child c and order[s]->order[t]
        chosen = None
        for s in range(lo, t):
            u = at.get(s)
            if u is None:
                continue
            for c in children.get(u, []):
                if c in remaining and G.has(order[s], order[t]):
                    chosen = (s, u, c)
                    break
            if chosen:
                break
        if chosen:
            s, u, c = chosen
            pos_of[c] = t
            at[t] = c
            remaining.discard(c)
    if remaining:
        return None
    return pos_of


def greedy_left(children: Dict[int, List[int]], roots: Sequence[int], G: Tournament,
                order: Sequence[int], hi: int, length: int) -> Optional[Dict[int, int]]:
    """Dual: embed the in-branching forest into [hi+1-length, hi], root j at hi-j.
    Arcs go child->parent, so a child c of u (at s) may be placed at t < s if
    order[t]->order[s]."""
    p = len(roots)
    pos_of: Dict[int, int] = {}
    at: Dict[int, int] = {}
    for j, r in enumerate(roots):
        pos_of[r] = hi - j
        at[hi - j] = r
    remaining = set()
    for v, cs in children.items():
        for c in cs:
            remaining.add(c)
    for t in range(hi, hi - length, -1):
        if t > hi - p:
            continue
        chosen = None
        for s in range(hi, t, -1):
            u = at.get(s)
            if u is None:
                continue
            for c in children.get(u, []):
                if c in remaining and G.has(order[t], order[s]):
                    chosen = (s, u, c)
                    break
            if chosen:
                break
        if chosen:
            s, u, c = chosen
            pos_of[c] = t
            at[t] = c
            remaining.discard(c)
    if remaining:
        return None
    return pos_of


# ---------------------------------------------------------------------------
# build the two forests from a plan
# ---------------------------------------------------------------------------

def build_forests(D: DTree, Hverts: Sequence[int], A: Sequence[int], B: Sequence[int],
                  plan, maskP: FrozenSet[int], maskM: FrozenSet[int]):
    """Return (right_children, right_roots, left_children, left_roots, cutR, cutL).

    D is the concrete tree; Hverts/A/B are its heart decomposition; plan is
    (W,s0,s1,pos,fR,fL,delta) with pos a map heart-index -> window slot.
    Dummy vertices are represented as ('dummy', slot) tuples (not in D)."""
    W, s0, s1, pos, fR, fL, delta = plan
    # map heart index (0..4) -> actual D vertex
    hidx = {i: Hverts[i] for i in range(len(Hverts))}
    Aset = set(A)
    # cut children: for fR(f)=h, pick a child of h in A; for fL(f)=h, pick a B-parent of h
    cutR: Dict[int, int] = {}   # heart index -> A child
    for f, h in fR.items():
        if h is None:
            continue
        cs = [x for x in A if D.has(hidx[h], x)]
        if not cs:
            return None
        cutR[h] = cs[0]
    cutL: Dict[int, int] = {}   # heart index -> B parent
    for f, h in fL.items():
        if h is None:
            continue
        ps = [y for y in B if D.has(y, hidx[h])]
        if not ps:
            return None
        cutL[h] = ps[0]

    # right forest: vertices H ∪ A ∪ dummies
    right_children: Dict[int, List[int]] = {}
    right_roots: List[int] = []
    dummy_id = 0
    slot_to_root: Dict[int, int] = {}
    inv_pos = {pos[h]: h for h in range(len(Hverts))}
    for t in range(s0, s1 + 1):
        if t in inv_pos:
            right_roots.append(hidx[inv_pos[t]])
            slot_to_root[t] = hidx[inv_pos[t]]
        elif fR.get(t) is not None:
            right_roots.append(cutR[fR[t]])
            slot_to_root[t] = cutR[fR[t]]
        else:
            d = ("dummyR", dummy_id); dummy_id += 1
            right_roots.append(d)
            slot_to_root[t] = d
    # children of each vertex in the right forest
    for h in range(len(Hverts)):
        v = hidx[h]
        cs = [x for x in A if D.has(v, x) and cutR.get(h) != x]
        if cs:
            right_children[v] = cs
    for x in A:
        cs = [y for y in A if D.has(x, y) and y not in cutR.values()]
        if cs:
            right_children[x] = cs
    # dummies have no children

    # left forest (roots in DECREASING slot order: root at slot s1 sits at hi)
    left_children: Dict[int, List[int]] = {}
    left_roots: List[int] = []
    dummy_id = 0
    slot_to_root_L: Dict[int, int] = {}
    for t in range(s1, s0 - 1, -1):
        if t in inv_pos:
            left_roots.append(hidx[inv_pos[t]])
            slot_to_root_L[t] = hidx[inv_pos[t]]
        elif fL.get(t) is not None:
            left_roots.append(cutL[fL[t]])
            slot_to_root_L[t] = cutL[fL[t]]
        else:
            d = ("dummyL", dummy_id); dummy_id += 1
            left_roots.append(d)
            slot_to_root_L[t] = d
    for h in range(len(Hverts)):
        v = hidx[h]
        cs = [y for y in B if D.has(y, v) and cutL.get(h) != y]
        if cs:
            left_children[v] = cs
    for y in B:
        cs = [z for z in B if D.has(z, y) and z not in cutL.values()]
        if cs:
            left_children[y] = cs

    return (right_children, right_roots, left_children, left_roots, cutR, cutL,
            slot_to_root, slot_to_root_L)


def plan_embedding(D: DTree, Hverts: Sequence[int], A: Sequence[int], B: Sequence[int],
                   maskP: FrozenSet[int], maskM: FrozenSet[int], plan,
                   G: Tournament, order: Sequence[int], n_tree: int):
    """Build the full embedding from a plan.  Returns (phi, diagnostics) or None."""
    W, s0, s1, pos, fR, fL, delta = plan
    kA = sum(1 for x in A if D.outdeg(x) == 0)
    kB = sum(1 for y in B if D.indeg(y) == 0)
    r = len(B) + kB + delta
    lo = r + s0
    hi = r + s1
    m = len(order)
    if lo < 0 or hi >= m:
        return None
    built = build_forests(D, Hverts, A, B, plan, maskP, maskM)
    if built is None:
        return None
    (rc, rr, lc, lr, cutR, cutL, slotR, slotL) = built
    # right embedding into [lo, m-1]
    phR = greedy_right(rc, rr, G, order, lo, m - lo)
    if phR is None:
        return None
    # left embedding into [0, hi]
    phL = greedy_left(lc, lr, G, order, hi, hi + 1)
    if phL is None:
        return None
    # glue
    phi: Dict[int, int] = {}
    for v in Hverts:
        if v in phR and v in phL and phR[v] != phL[v]:
            return None
        phi[v] = phR.get(v, phL.get(v))
    for x in A:
        if x in phR:
            phi[x] = phR[x]
    for y in B:
        if y in phL:
            phi[y] = phL[y]
    if len(phi) != D.n or len(set(phi.values())) != D.n:
        return None
    # positions -> vertices
    phi = {v: order[p] for v, p in phi.items()}
    for (u, v) in D.arcs:
        if not G.has(phi[u], phi[v]):
            return None
    return phi
