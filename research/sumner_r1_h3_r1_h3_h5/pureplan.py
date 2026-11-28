"""Optimised pure-plan feasibility for heart size h = 5 (n-k = 5 arithmetic).

This module is the *verifier* for the finite case analysis.  For every heart case
(H,P,M) (up to isomorphism and arc reversal) and every window pattern (a tournament
on W ordered positions satisfying the median-order conditions M2R/M2L), it checks
whether a valid pure plan exists.  A plan is a tuple

    (W, s0, s1, pos, fR, fL, delta)

where [s0,s1] is the sub-window holding the heart, pos : V(H) -> [s0,s1] is injective
and realises H's arcs, fR/fL assign each free slot to None (dummy) or to a heart vertex
(cut), and the two counting inequalities hold:

  (R)  (5-|P|) + 2|DumR| + |E_R| + s0 + delta <= 4 + q_R          (n-k = 5)
  (L)  (10-|M|) + 2|DumL| + |E_L| - q_L - s1 - 2 <= delta

together with the sufficient window bounds  2|M| + delta >= 0  and
delta + W <= 2|P| + 7.

The lemma `embeds_heart_five_of_pure_plan` (proved in proof.md) turns a valid plan into
an embedding of D into G.
"""

from __future__ import annotations

import itertools
from functools import lru_cache
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from core import DTree
from patterns import Pattern, gen_patterns
from plans import Case, enumerate_cases

NK = 5
H = 5


# ---------------------------------------------------------------------------
# embeddings of the heart into a window pattern
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _embeddings_cached(H_arcs: Tuple[Tuple[int, int], ...], pat: Pattern, W: int,
                       s0: int, s1: int) -> Tuple[Tuple[int, ...], ...]:
    """All injective maps pos: {0..4} -> [s0,s1] realising the arcs of H."""
    arcs = H_arcs
    slots = list(range(s0, s1 + 1))
    res: List[Tuple[int, ...]] = []
    # order vertices by BFS from vertex 0 so arcs to placed vertices prune early
    und = [[] for _ in range(5)]
    for (u, v) in arcs:
        und[u].append(v)
        und[v].append(u)
    order = [0]
    seen = {0}
    queue = [0]
    while queue:
        u = queue.pop(0)
        for v in und[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                queue.append(v)
    pos = [-1] * 5
    used = 0

    def rec(idx: int):
        nonlocal used
        if idx == 5:
            res.append(tuple(pos))
            return
        v = order[idx]
        for t in slots:
            if (used >> t) & 1:
                continue
            ok = True
            for u in range(5):
                if pos[u] >= 0:
                    if (u, v) in arcs:
                        if not ((pat[pos[u]] >> t) & 1):
                            ok = False
                            break
                    elif (v, u) in arcs:
                        if not ((pat[t] >> pos[u]) & 1):
                            ok = False
                            break
            if not ok:
                continue
            pos[v] = t
            used |= 1 << t
            rec(idx + 1)
            used &= ~(1 << t)
            pos[v] = -1

    rec(0)
    return tuple(res)


def embeddings(H: DTree, pat: Pattern, W: int, s0: int, s1: int):
    return _embeddings_cached(tuple(sorted(H.arcs)), pat, W, s0, s1)


# ---------------------------------------------------------------------------
# plan validity
# ---------------------------------------------------------------------------

def _prefix_len(slots: Sequence[int], ok) -> int:
    n = 0
    for t in slots:
        if ok(t):
            n += 1
        else:
            break
    return n


def _suffix_len(slots: Sequence[int], ok) -> int:
    n = 0
    for t in reversed(slots):
        if ok(t):
            n += 1
        else:
            break
    return n


def plan_delta_range(P: FrozenSet[int], M: FrozenSet[int], W: int, s0: int, s1: int,
                     pos: Sequence[int], fR: Dict[int, Optional[int]],
                     fL: Dict[int, Optional[int]]) -> Tuple[int, int]:
    """Return (lo, hi) for delta; valid iff lo <= hi."""
    slots = list(range(s0, s1 + 1))
    posset = set(pos)
    free = [t for t in slots if t not in posset]
    DumR = sum(1 for f in free if fR.get(f) is None)
    DumL = sum(1 for f in free if fL.get(f) is None)
    ER = {fR[f] for f in free if fR.get(f) is not None}
    EL = {fL[f] for f in free if fL.get(f) is not None}
    inv = {pos[h]: h for h in range(5)}

    def okR(t):
        if t in posset:
            return inv[t] not in P
        return fR.get(t) is None

    def okL(t):
        if t in posset:
            return inv[t] not in M
        return fL.get(t) is None

    qR = _prefix_len(slots, okR)
    qL = _suffix_len(slots, okL)
    lo = max((10 - len(M)) + 2 * DumL + len(EL) - qL - s1 - 2, -2 * len(M))
    hi = min(4 + qR - (5 - len(P)) - 2 * DumR - len(ER) - s0, 2 * len(P) + 7 - W)
    return lo, hi


def find_plan(case: Case, pat: Pattern, W: int):
    """Search all plans of width W; return a witness or None."""
    P, M = case.P, case.M
    for s0 in range(0, W - 4):
        for s1 in range(s0 + 4, W):
            for pos in embeddings(case.H, pat, W, s0, s1):
                slots = list(range(s0, s1 + 1))
                posset = set(pos)
                free = [t for t in slots if t not in posset]
                # options per free slot
                options = []
                for f in free:
                    opts = [(None, None)]
                    for h in P:
                        if pos[h] < f and ((pat[pos[h]] >> f) & 1):
                            opts.append((h, None))
                    for h in M:
                        if f < pos[h] and ((pat[f] >> pos[h]) & 1):
                            opts.append((None, h))
                    options.append(opts)
                for combo in itertools.product(*options):
                    fR = {f: c[0] for f, c in zip(free, combo)}
                    fL = {f: c[1] for f, c in zip(free, combo)}
                    valsR = [v for v in fR.values() if v is not None]
                    valsL = [v for v in fL.values() if v is not None]
                    if len(set(valsR)) != len(valsR) or len(set(valsL)) != len(valsL):
                        continue
                    lo, hi = plan_delta_range(P, M, W, s0, s1, pos, fR, fL)
                    if lo <= hi:
                        return (W, s0, s1, tuple(pos), dict(fR), dict(fL), lo)
    return None


def feasible(case: Case, pat: Pattern, W: int) -> bool:
    return find_plan(case, pat, W) is not None


def case_feasible(case: Case, W: int, pats: Sequence[Pattern]) -> bool:
    return all(feasible(case, p, W) for p in pats)


if __name__ == "__main__":
    import time
    from collections import Counter
    t0 = time.time()
    cases = enumerate_cases()
    print("cases:", len(cases))
    pats = {W: gen_patterns(W) for W in (5, 6, 7)}
    print({W: len(p) for W, p in pats.items()})
    for W in (5, 6, 7):
        bad = [c for c in cases if not case_feasible(c, W, pats[W])]
        print(f"W={W}: failing cases {len(bad)} / {len(cases)}  (time {time.time()-t0:.1f}s)")
        if W == 5:
            bad5 = bad
    print("done", time.time() - t0)
