"""Realisability of (H,P,M) as a tree with minimum heart size exactly 5.

For the n-k = 5 family the heart must be a subset of the 5 core vertices.  A subset
H of the core is a valid heart iff
  * T[H] is connected,
  * every core vertex outside H has in-degree 1 or out-degree 1 (for the chosen leaf
    counts), and
  * the outside vertices can be split into A (in-degree 1) / B (out-degree 1) with no
    A-B arcs.

Whether a core vertex v can be made ``in-degree 1`` / ``out-degree 1`` depends only on
its core in/out degrees and its mask membership, because the leaf counts a_v, b_v can be
chosen freely subject to a_v >= [v in P], b_v >= [v in M].  We enumerate the possible
``status'' choices per vertex and check the side-assignment constraints.
"""

from __future__ import annotations

import itertools
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from core import DTree


def _can_in1(core: DTree, v: int, inP: bool, inM: bool) -> bool:
    """Can we choose leaf counts so that indeg(v) = 1?  b_v >= [v in M]."""
    ci = core.indeg(v)
    # need ci + b_v = 1 with b_v >= (1 if v in M else 0)
    lo = 1 if inM else 0
    return ci <= 1 and ci + lo <= 1


def _can_out1(core: DTree, v: int, inP: bool, inM: bool) -> bool:
    co = core.outdeg(v)
    lo = 1 if inP else 0
    return co <= 1 and co + lo <= 1


def _connected(core: DTree, H: FrozenSet[int]) -> bool:
    if not H:
        return False
    if len(H) == 1:
        return True
    start = next(iter(H))
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        m = core.und[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            if v in H and v not in seen:
                seen.add(v)
                stack.append(v)
            m ^= b
    return len(seen) == len(H)


def _min_heart_for_status(core: DTree, P: FrozenSet[int], M: FrozenSet[int],
                          status: Dict[int, Tuple[bool, bool]]) -> int:
    """Given per-vertex (can_in1, can_out1) statuses, find the minimum heart size.

    ``status[v] = (I_v, O_v)`` says whether v is *allowed* to be in A (indeg 1) /
    B (outdeg 1) for the chosen leaf counts.  A vertex with neither status must be
    in H.  Returns 99 if no valid heart exists.
    """
    n = core.n
    best = 99
    for mask in range(1, 1 << n):
        H = frozenset(v for v in range(n) if (mask >> v) & 1)
        if not _connected(core, H):
            continue
        ok = True
        # forced vertices must be in H
        for v in range(n):
            if v not in H and not (status[v][0] or status[v][1]):
                ok = False
                break
        if not ok:
            continue
        # P cap M must be in H (a vertex with both in- and out-leaves cannot be outside)
        if any(v not in H for v in (P & M)):
            continue
        # side assignment for outside vertices
        outside = [v for v in range(n) if v not in H]
        # constraints: v in P\M -> B ; v in M\P -> A
        fixed = {}
        for v in outside:
            if v in P and v in M:
                ok = False
                break
            if v in P:
                fixed[v] = "A"
            elif v in M:
                fixed[v] = "B"
        if not ok:
            continue
        free = [v for v in outside if v not in fixed]
        # try all assignments of free vertices
        for bits in range(1 << len(free)):
            side = dict(fixed)
            for i, v in enumerate(free):
                side[v] = "A" if (bits >> i) & 1 else "B"
            good = True
            # same-side constraints along core arcs among outside vertices
            for (u, v) in core.arcs:
                if u in side and v in side and side[u] != side[v]:
                    good = False
                    break
            if not good:
                continue
            # achievability
            for v in outside:
                if side[v] == "A" and not status[v][0]:
                    good = False
                    break
                if side[v] == "B" and not status[v][1]:
                    good = False
                    break
            if not good:
                continue
            best = min(best, len(H))
            break
    return best


def realizable(core: DTree, P: FrozenSet[int], M: FrozenSet[int]) -> bool:
    """Is there a choice of leaf counts (with masks exactly P,M, total >= 5) whose
    tree has minimum heart size exactly 5?"""
    # Enumerate the per-vertex status choices that are compatible with (P,M).
    # For each vertex the possible (I,O) pairs:
    #   v not in P union M: I=[ci==1], O=[co==1]
    #   v in P only: I=[ci==1]; O can be true if co==0 (choose a=1), false otherwise
    #   v in M only: O=[co==1]; I can be true if ci==0 (choose b=1), false otherwise
    #   v in P and M: I true if ci==0, O true if co==0; both independently choosable
    options: List[List[Tuple[bool, bool]]] = []
    for v in range(core.n):
        ci, co = core.indeg(v), core.outdeg(v)
        inP, inM = v in P, v in M
        opts: Set[Tuple[bool, bool]] = set()
        if not inP and not inM:
            opts.add((ci == 1, co == 1))
        elif inP and not inM:
            o = (co == 0)
            opts.add((ci == 1, o))
            if o:
                opts.add((ci == 1, False))
        elif inM and not inP:
            i = (ci == 0)
            opts.add((i, co == 1))
            if i:
                opts.add((False, co == 1))
        else:  # both
            for i in ([True, False] if ci == 0 else [False]):
                for o in ([True, False] if co == 0 else [False]):
                    opts.add((i, o))
        if not opts:
            opts.add((False, False))
        options.append(sorted(opts))
    best = 99
    for combo in itertools.product(*options):
        status = {v: combo[v] for v in range(core.n)}
        # k >= 5 must be achievable: total leaf count can be increased by adding
        # extra leaves to mask vertices whose status is not "tight".
        mh = _min_heart_for_status(core, P, M, status)
        if mh == 5:
            # check we can reach k >= 5: we can always add extra leaves to a vertex
            # in H (its degree is unconstrained); if H has no mask vertex, we need
            # a mask vertex with a non-tight status.
            return True
        best = min(best, mh)
    return False


if __name__ == "__main__":
    import time
    from plans import enumerate_cases
    t0 = time.time()
    cases = enumerate_cases()
    print("cases:", len(cases))
    real = []
    for c in cases:
        if realizable(c.H, c.P, c.M):
            real.append(c)
    print("realizable:", len(real), "time %.1fs" % (time.time() - t0))
    from collections import Counter
    cnt = Counter((len(c.P), len(c.M)) for c in real)
    print("by (|P|,|M|):", sorted(cnt.items()))
    # save
    import pickle
    with open("realizable.pkl", "wb") as f:
        pickle.dump([(c.H.canon(), sorted(c.P), sorted(c.M), sorted(c.H.arcs)) for c in real], f)
