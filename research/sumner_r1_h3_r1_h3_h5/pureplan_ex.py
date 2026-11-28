"""Pure-plan feasibility with the EXACT Lemma-A arithmetic and the CORRECT
profile semantics.

Corrected arithmetic (vs. the conservative reading of proof.md §3.1):
  (C1) q_R / q_L count *isolated roots* of the greedy forests.  At n-k = 5 every
       free slot is isolated (its root is a dummy, or the cut child, an A-leaf),
       and a heart slot of u in P (resp. M) is isolated iff u is an *exhausted*
       cut.
  (C2) |E_R| / |E_L| count only *exhausted* cuts (b_u = 1 resp. a_v = 1).
  (C3) window bounds from the exact greedy hypotheses at the minimal tree:
       delta >= -s0 - 2|M|  and  delta + s1 <= 2|P| + 7.

Profile semantics (the subtle part).  For a heart case (H, P, M) the trees with
minimum heart EXACTLY 5 are parametrised by *status classes*: a class fixes
  E_forced  = {u in P : core_out(u) = 0 and O_u}      (b_u must be 1)
  EM_forced = {v in M : core_in(v) = 0 and I_v}       (a_v must be 1)
while on the FREE coordinates  freeP = {u in P : core_out(u) >= 1},
freeM = {v in M : core_in(v) >= 1} the exhaustion bits are arbitrary (flipping
b_u there changes no status, hence no minimum heart).  A plan is valid for a
tree iff its arithmetic holds for that tree's profile (E, EM); since hi depends
on E only through E ^ CutP and lo on EM only through EM ^ CutL, a plan covers a
whole class iff it covers the class's WORST corner:
      max_{y in class-subcube} lo(y)  <=  min_{x in class-subcube} hi(x).
The case-level claim therefore is: for every pattern and every in-scope class
there is a plan covering the class.  (Checking only "maximal" profiles is NOT
sufficient: a smaller profile can collapse q_L and be harder.)
"""

from __future__ import annotations

import itertools
from functools import lru_cache
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from core import DTree
from patterns import Pattern
from plans import Case
from realizable import _min_heart_for_status

NK = 5


# ---------------------------------------------------------------------------
# status classes
# ---------------------------------------------------------------------------

def status_classes(case: Case) -> List[Tuple[FrozenSet[int], FrozenSet[int],
                                             FrozenSet[int], FrozenSet[int]]]:
    """All in-scope classes as (E_forced, EM_forced, freeP, freeM).

    A class is in scope iff some leaf counts (a, b) with a_v >= [v in M],
    b_u >= [u in P], sum = k >= max(5,|P|+|M|) induce statuses with minimum
    heart exactly 5.  Enumerated via the status model of realizable.py."""
    H, P, M = case.H, case.P, case.M
    freeP = frozenset(u for u in P if H.outdeg(u) >= 1)
    freeM = frozenset(v for v in M if H.indeg(v) >= 1)
    nfreeP = sorted(P - freeP)
    nfreeM = sorted(M - freeM)
    classes = set()
    # possible status bits: for v not in freeP-type coords the bit is forced by
    # the leaf count; enumerate the achievable (I, O) per vertex.
    optsI, optsO = [], []
    for v in range(5):
        ci, co = H.indeg(v), H.outdeg(v)
        inP, inM = v in P, v in M
        Io = set()
        if not inP and not inM:
            Io.add((ci == 1, co == 1))
        elif inP and not inM:
            o = (co == 0)
            Io.add((ci == 1, o))
            if o:
                Io.add((ci == 1, False))
        elif inM and not inP:
            i = (ci == 0)
            Io.add((i, co == 1))
            if i:
                Io.add((False, co == 1))
        else:
            for i in ([True, False] if ci == 0 else [False]):
                for o in ([True, False] if co == 0 else [False]):
                    Io.add((i, o))
        if not Io:
            Io.add((False, False))
        optsI.append(sorted(Io))
    for combo in itertools.product(*optsI):
        status = {v: combo[v] for v in range(5)}
        if _min_heart_for_status(H, P, M, status) != 5:
            continue
        Efor = frozenset(u for u in nfreeP if status[u][1])
        EMfor = frozenset(v for v in nfreeM if status[v][0])
        classes.add((Efor, EMfor, freeP, freeM))
    return sorted(classes, key=lambda c: (sorted(c[0]), sorted(c[1])))


# ---------------------------------------------------------------------------
# embeddings of the heart into a window pattern
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _embeddings_cached(H_arcs: Tuple[Tuple[int, int], ...], pat: Pattern, W: int,
                       s0: int, s1: int) -> Tuple[Tuple[int, ...], ...]:
    arcs = H_arcs
    slots = list(range(s0, s1 + 1))
    res: List[Tuple[int, ...]] = []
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


def _prefix_len(slots, ok) -> int:
    n = 0
    for t in slots:
        if ok(t):
            n += 1
        else:
            break
    return n


def _suffix_len(slots, ok) -> int:
    n = 0
    for t in reversed(slots):
        if ok(t):
            n += 1
        else:
            break
    return n


# ---------------------------------------------------------------------------
# per-plan arithmetic tables
# ---------------------------------------------------------------------------

def plan_tables(case: Case, W: int, s0: int, s1: int, pos, fR, fL):
    """Return (CutP, CutL, hi(x), lo(y), inv, slots, free) with hi/lo as dicts
    over subsets x of CutP / y of CutL (bitmask keyed)."""
    P, M = case.P, case.M
    slots = list(range(s0, s1 + 1))
    posset = set(pos)
    free = [t for t in slots if t not in posset]
    CutP = sorted(set(v for v in fR.values() if v is not None))
    CutL = sorted(set(v for v in fL.values() if v is not None))
    DumR = sum(1 for f in free if fR[f] is None)
    DumL = sum(1 for f in free if fL[f] is None)
    inv = {pos[h]: h for h in range(5)}
    pos_of = {h: pos[h] for h in range(5)}
    np_ = len(CutP)
    nm = len(CutL)
    hi = {}
    lo = {}
    for xm in range(1 << np_):
        xs = {CutP[i] for i in range(np_) if (xm >> i) & 1}
        # q_R: prefix of slots that are free, heart of u not in P, or exhausted
        # right cut in xs
        def okR(t):
            if t in posset:
                h = inv[t]
                if h in P:
                    return h in xs
                return True
            return True
        qR = _prefix_len(slots, okR)
        ER = sum(1 for u in CutP if u in xs)
        hi[xm] = min(4 + qR - (5 - len(P)) - 2 * DumR - ER - s0,
                     2 * len(P) + 7 - s1)
    for ym in range(1 << nm):
        ys = {CutL[i] for i in range(nm) if (ym >> i) & 1}

        def okL(t):
            if t in posset:
                h = inv[t]
                if h in M:
                    return h in ys
                return True
            return True
        qL = _suffix_len(slots, okL)
        EL = sum(1 for v in CutL if v in ys)
        lo[ym] = max((10 - len(M)) + 2 * DumL + EL - qL - s1 - 2,
                     -s0 - 2 * len(M))
    return CutP, CutL, hi, lo, inv, slots, free


def class_covered(case: Case, cls, CutP, CutL, hi, lo):
    """Is the class's worst corner covered: max_y lo(y) <= min_x hi(x)?"""
    Efor, EMfor, freeP, freeM = cls
    idxP = {u: i for i, u in enumerate(CutP)}
    idxL = {v: i for i, v in enumerate(CutL)}
    freebitsP = [idxP[u] for u in CutP if u in freeP]
    forcebitsP = [idxP[u] for u in CutP if u in Efor]
    freebitsL = [idxL[v] for v in CutL if v in freeM]
    forcebitsL = [idxL[v] for v in CutL if v in EMfor]
    minhi = None
    for extra in range(1 << len(freebitsP)):
        xm = 0
        for b in forcebitsP:
            xm |= 1 << b
        for j, b in enumerate(freebitsP):
            if (extra >> j) & 1:
                xm |= 1 << b
        h = hi[xm]
        if minhi is None or h < minhi:
            minhi = h
    maxlo = None
    for extra in range(1 << len(freebitsL)):
        ym = 0
        for b in forcebitsL:
            ym |= 1 << b
        for j, b in enumerate(freebitsL):
            if (extra >> j) & 1:
                ym |= 1 << b
        l = lo[ym]
        if maxlo is None or l > maxlo:
            maxlo = l
    return maxlo <= minhi


# ---------------------------------------------------------------------------
# feasibility
# ---------------------------------------------------------------------------

def _class_profiles(cls):
    """Enumerate the profiles of a class as (E, EM) with the free parts as
    explicit bitmask pairs over (freeP, freeM)."""
    Efor, EMfor, freeP, freeM = cls
    out = []
    fP = sorted(freeP)
    fM = sorted(freeM)
    for xm in range(1 << len(fP)):
        for ym in range(1 << len(fM)):
            E = set(Efor) | {fP[i] for i in range(len(fP)) if (xm >> i) & 1}
            EM = set(EMfor) | {fM[i] for i in range(len(fM)) if (ym >> i) & 1}
            out.append((xm, ym, frozenset(E), frozenset(EM)))
    return out


def _trace_covered(case, E, EM, CutP, CutL, hi, lo):
    idxP = {u: i for i, u in enumerate(CutP)}
    idxL = {v: i for i, v in enumerate(CutL)}
    xm = 0
    for u in CutP:
        if u in E:
            xm |= 1 << idxP[u]
    ym = 0
    for v in CutL:
        if v in EM:
            ym |= 1 << idxL[v]
    return lo[ym] <= hi[xm]


def feasible_classes(case: Case, pat: Pattern, W: int,
                     classes: Optional[Sequence] = None,
                     target_delta: Optional[int] = None,
                     max_plans: Optional[int] = None):
    """Return the list of (class index, profile index) pairs NOT covered by any
    plan (empty = every in-scope profile of every class is covered).

    Coverage is per profile: profile (E, EM) is covered by a plan iff
    lo(EM^CutL) <= hi(E^CutP) for that plan.  Plans are enumerated until every
    profile is covered (early exit)."""
    if classes is None:
        classes = status_classes(case)
    profiles = [ _class_profiles(c) for c in classes ]
    # flatten with (class index, profile index)
    uncovered = set()
    for ci, profs in enumerate(profiles):
        for pi in range(len(profs)):
            uncovered.add((ci, pi))
    P, M = case.P, case.M
    nplans = 0
    for s0 in range(0, W - 4):
        for s1 in range(s0 + 4, W):
            for pos in _embeddings_cached(tuple(sorted(case.H.arcs)), pat, W, s0, s1):
                slots = list(range(s0, s1 + 1))
                posset = set(pos)
                free = [t for t in slots if t not in posset]
                options = []
                for f in free:
                    opts = [(None, None)]
                    for h in sorted(P):
                        if pos[h] < f and ((pat[pos[h]] >> f) & 1):
                            opts.append((h, None))
                    for h in sorted(M):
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
                    nplans += 1
                    if max_plans is not None and nplans > max_plans:
                        return sorted(uncovered), nplans
                    CutP, CutL, hi, lo, inv, slots2, free2 = \
                        plan_tables(case, W, s0, s1, pos, fR, fL)
                    if target_delta is not None:
                        ok = False
                        for xm in hi:
                            for ym in lo:
                                if lo[ym] <= target_delta <= hi[xm]:
                                    ok = True
                                    break
                            if ok:
                                break
                        if not ok:
                            continue
                    for (ci, pi) in list(uncovered):
                        xm, ym, E, EM = profiles[ci][pi]
                        if _trace_covered(case, E, EM, CutP, CutL, hi, lo):
                            uncovered.discard((ci, pi))
                    if not uncovered:
                        return [], nplans
    return sorted(uncovered), nplans


def feasible_pattern(case: Case, pat: Pattern, W: int,
                     classes: Optional[Sequence] = None) -> bool:
    unc, _ = feasible_classes(case, pat, W, classes)
    return not unc


# ---------------------------------------------------------------------------
# per-profile constructive search (for the end-to-end pipeline)
# ---------------------------------------------------------------------------

def find_plan_profile(case: Case, pat: Pattern, W: int,
                      E: FrozenSet[int], EM: FrozenSet[int],
                      target_delta: Optional[int] = None):
    """Find a plan valid for the *concrete* profile (E, EM) of a given tree
    (optionally pinned to a window offset delta).  Returns
    (W, s0, s1, pos, fR, fL, delta) or None."""
    P, M = case.P, case.M
    for s0 in range(0, W - 4):
        for s1 in range(s0 + 4, W):
            for pos in _embeddings_cached(tuple(sorted(case.H.arcs)), pat, W, s0, s1):
                slots = list(range(s0, s1 + 1))
                posset = set(pos)
                free = [t for t in slots if t not in posset]
                options = []
                for f in free:
                    opts = [(None, None)]
                    for h in sorted(P):
                        if pos[h] < f and ((pat[pos[h]] >> f) & 1):
                            opts.append((h, None))
                    for h in sorted(M):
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
                    CutP, CutL, hi, lo, inv, slots2, free2 = \
                        plan_tables(case, W, s0, s1, pos, fR, fL)
                    idxP = {u: i for i, u in enumerate(CutP)}
                    idxL = {v: i for i, v in enumerate(CutL)}
                    xm = 0
                    for u in CutP:
                        if u in E:
                            xm |= 1 << idxP[u]
                    ym = 0
                    for v in CutL:
                        if v in EM:
                            ym |= 1 << idxL[v]
                    l0, h0 = lo[ym], hi[xm]
                    if l0 > h0:
                        continue
                    if target_delta is None:
                        return (W, s0, s1, tuple(pos), dict(fR), dict(fL), l0)
                    if not (l0 <= target_delta <= h0):
                        continue
                    return (W, s0, s1, tuple(pos), dict(fR), dict(fL), target_delta)
    return None
