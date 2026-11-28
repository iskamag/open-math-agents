"""Pure-plan feasibility for heart size h = 5 (n-k = 5 arithmetic).

A *plan* for a heart (H,P,M) on a window pattern ``pat`` of width W consists of
  * a window sub-interval [s0, s1] with s1-s0+1 >= 5,
  * an injective position map  pos : V(H) -> [s0, s1],
  * for every free slot f in [s0,s1] \\ im(pos), values fR(f), fL(f) in {None} u V(H),
and it is valid when all arc requirements hold and the two counting inequalities

  (R)  (2h-|P|) + 2*|DumR| + |E_R| + s0 + delta  <=  (n-k) + 3 + q_R
  (L)  (2h-|M|) + 2*|DumL| + |E_L| - q_L - s1 - 2 <=  delta

hold for some integer delta, together with the sufficient window bounds
  2|M| + delta >= 0,      delta + W <= 2|P| + (n-k) + 2.

Here h = 5 and n-k = 5, so (R) is  (10-|P|)+...+s0+delta <= 8+q_R and (L) is
(10-|M|)+...-q_L-s1-2 <= delta.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

from core import DTree, NKE5Tree
from patterns import Pattern, gen_patterns

NK = 5          # n - k
H_SIZE = 5


@dataclass(frozen=True)
class Case:
    """A heart case: oriented heart H on vertices 0..4, masks P, M."""
    H: DTree
    P: FrozenSet[int]
    M: FrozenSet[int]

    def key(self):
        return (self.H.canon(), tuple(sorted(self.P)), tuple(sorted(self.M)))


def leaf_mask_ok(H: DTree, P: FrozenSet[int], M: FrozenSet[int]) -> bool:
    for v in H.leaves():
        if v not in P and v not in M:
            return False
    return True


def enumerate_cases() -> List[Case]:
    """All (H,P,M) up to isomorphism of H and arc reversal, with every H-leaf covered
    and at least one of P,M nonempty."""
    from core import oriented_trees_up_to_iso
    cores = oriented_trees_up_to_iso(5)
    cases: Dict[tuple, Case] = {}
    for H in cores:
        auts = H.automorphisms()
        vs = list(range(5))
        for r in range(1, 6):
            for P in itertools.combinations(vs, r):
                P = frozenset(P)
                for s in range(0, 6):
                    for M in itertools.combinations(vs, s):
                        M = frozenset(M)
                        if not P and not M:
                            continue
                        if not leaf_mask_ok(H, P, M):
                            continue
                        # canonical key under Aut(H) and reversal
                        best = None
                        for aut in auts:
                            Pa = frozenset(aut[x] for x in P)
                            Ma = frozenset(aut[x] for x in M)
                            k1 = (H.canon(), tuple(sorted(Pa)), tuple(sorted(Ma)))
                            if best is None or k1 < best:
                                best = k1
                        # reversal: H^rev with (M,P)
                        Hr = H.reversed()
                        for aut in Hr.automorphisms():
                            Pa = frozenset(aut[x] for x in M)
                            Ma = frozenset(aut[x] for x in P)
                            k2 = (Hr.canon(), tuple(sorted(Pa)), tuple(sorted(Ma)))
                            if best is None or k2 < best:
                                best = k2
                        if best not in cases:
                            cases[best] = Case(H, P, M)
    return list(cases.values())


# ---------------------------------------------------------------------------
# Plan feasibility
# ---------------------------------------------------------------------------

def _longest_prefix(slots: Sequence[int], ok) -> int:
    n = 0
    for t in slots:
        if ok(t):
            n += 1
        else:
            break
    return n


def _longest_suffix(slots: Sequence[int], ok) -> int:
    n = 0
    for t in reversed(slots):
        if ok(t):
            n += 1
        else:
            break
    return n


def plan_feasible(case: Case, pat: Pattern, W: int, s0: int, s1: int,
                  pos: Dict[int, int],
                  fR: Dict[int, Optional[int]], fL: Dict[int, Optional[int]]) -> bool:
    """Check one concrete plan (positions/cuts already fixed) for arithmetic validity."""
    H, P, M = case.H, case.P, case.M
    slots = list(range(s0, s1 + 1))
    free = [t for t in slots if t not in set(pos.values())]
    # arc requirements
    for (u, v) in H.arcs:
        if not ((pat[pos[u]] >> pos[v]) & 1):
            return False
    for f in free:
        h = fR.get(f)
        if h is not None:
            if h not in P or not (pos[h] < f):
                return False
            if not ((pat[pos[h]] >> f) & 1):
                return False
        h = fL.get(f)
        if h is not None:
            if h not in M or not (f < pos[h]):
                return False
            if not ((pat[f] >> pos[h]) & 1):
                return False
        if fR.get(f) is not None and fL.get(f) is not None:
            return False
    DumR = sum(1 for f in free if fR.get(f) is None)
    DumL = sum(1 for f in free if fL.get(f) is None)
    ER = {fR[f] for f in free if fR.get(f) is not None}
    EL = {fL[f] for f in free if fL.get(f) is not None}

    def okR(t):
        if t in pos.values():
            return next(h for h in pos if pos[h] == t) not in P
        return fR.get(t) is None

    def okL(t):
        if t in pos.values():
            return next(h for h in pos if pos[h] == t) not in M
        return fL.get(t) is None

    qR = _longest_prefix(slots, okR)
    qL = _longest_suffix(slots, okL)
    # delta range  (corrected arithmetic for h = 5)
    #   (R)  (5-|P|) + 2|DumR| + |E_R| + s0 + delta <= (n-k)-1 + qR = 4 + qR
    #   (L)  (10-|M|) + 2|DumL| + |E_L| - qL - s1 - 2 <= delta
    lo = max((10 - len(M)) + 2 * DumL + len(EL) - qL - s1 - 2, -2 * len(M))
    hi = min(4 + qR - (5 - len(P)) - 2 * DumR - len(ER) - s0, 2 * len(P) + NK + 2 - W)
    return lo <= hi


def feasible(case: Case, pat: Pattern, W: int, want_plan: bool = False):
    """Search all plans of the given width; return a plan (or bool)."""
    H, P, M = case.H, case.P, case.M
    best = None
    for s0 in range(0, W - 4):
        for s1 in range(s0 + 4, W):
            slots = list(range(s0, s1 + 1))
            # positions: injective maps V(H) -> slots
            for posv in itertools.permutations(slots, 5):
                pos = {i: posv[i] for i in range(5)}
                # quick heart-arc check
                ok = True
                for (u, v) in H.arcs:
                    if not ((pat[pos[u]] >> pos[v]) & 1):
                        ok = False
                        break
                if not ok:
                    continue
                free = [t for t in slots if t not in set(posv)]
                # assign fR/fL on free slots: each slot one of
                #   (None,None), (None,h in M), (h in P,None)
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
                    # injectivity of fR / fL values
                    valsR = [v for v in fR.values() if v is not None]
                    valsL = [v for v in fL.values() if v is not None]
                    if len(set(valsR)) != len(valsR) or len(set(valsL)) != len(valsL):
                        continue
                    if plan_feasible(case, pat, W, s0, s1, pos, fR, fL):
                        if want_plan:
                            return (s0, s1, pos, fR, fL)
                        return True
    return None if want_plan else False


if __name__ == "__main__":
    cases = enumerate_cases()
    print("cases (H,P,M) up to iso+reversal:", len(cases))
    from collections import Counter
    cnt = Counter((len(c.P), len(c.M)) for c in cases)
    print("by (|P|,|M|):", sorted(cnt.items()))
    pats5 = gen_patterns(5)
    print("W=5 patterns:", len(pats5))
    bad = []
    for c in cases:
        ok = True
        for pat in pats5:
            if not feasible(c, pat, 5):
                ok = False
                break
        if not ok:
            bad.append(c)
    print("cases failing some W=5 pattern:", len(bad))
    for c in bad:
        print("   FAIL", c.key(), "P=", sorted(c.P), "M=", sorted(c.M),
              "arcs=", sorted(c.H.arcs))
