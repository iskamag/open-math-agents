"""End-to-end constructive test of Lemma A (the Heart-5 Pure-Plan Glue Lemma).

Picks random realisable heart cases that are plan-covered, builds random concrete
trees with those masks, random 2-strong non-near-regular tournaments, computes median
orders, extracts the actual window pattern, finds a pure plan for it, runs the greedy
construction of planembed.py, and verifies the resulting embedding arc-by-arc.
"""

from __future__ import annotations

import random
import time
from typing import Dict, List, Optional, Sequence, Tuple

from core import DTree, NKE5Tree
from plans import enumerate_cases, Case
from realizable import realizable
import pureplan
from patterns import gen_patterns
from tournaments import Tournament, gen_adversarial
from planembed import plan_embedding
from embed import verify_embedding


def concrete_tree(case: Case, k: int = 5) -> Optional[NKE5Tree]:
    """Build a concrete n-k=5 tree realising the masks of `case` with k leaves.

    Convention (heart): P = vertices with A-children = *out*-leaves (arc core->leaf,
    counted by NKE5Tree.b); M = vertices with B-parents = *in*-leaves (arc leaf->core,
    counted by NKE5Tree.a)."""
    a = [0] * 5
    b = [0] * 5
    for v in case.P:
        b[v] += 1
    for v in case.M:
        a[v] += 1
    tot = sum(a) + sum(b)
    if tot > k:
        return None
    if tot < k:
        # add extra leaves at a masked vertex (its status is unaffected because
        # extra leaves go to a vertex whose demand direction already exceeds 1)
        v = sorted(case.P | case.M)[0]
        if v in case.P:
            b[v] += k - tot
        else:
            a[v] += k - tot
    return NKE5Tree(case.H, tuple(a), tuple(b))


def heart_parts(D: DTree):
    """Return (Hverts, A, B) for an n-k=5 tree: H = core, A = in-degree-1 leaves,
    B = out-degree-1 leaves."""
    Hverts = list(range(5))
    A = []
    B = []
    for x in range(5, D.n):
        if D.indeg(x) == 1:
            A.append(x)
        elif D.outdeg(x) == 1:
            B.append(x)
        else:
            raise ValueError("non-leaf outside core?")
    return Hverts, A, B


def run(trials: int = 40, seed: int = 0, W: int = 5) -> Tuple[int, int, int]:
    rng = random.Random(seed)
    cases = [c for c in enumerate_cases() if realizable(c.H, c.P, c.M)]
    pats = gen_patterns(W)
    # only cases where a plan exists for EVERY width-W pattern
    covered = []
    for c in cases:
        ok = True
        for p in pats:
            if not pureplan.feasible(c, p, W):
                ok = False
                break
        if ok:
            covered.append(c)
    print(f"covered cases at W={W}: {len(covered)}", flush=True)
    built = 0
    verified = 0
    skipped = 0
    for t in range(trials):
        c = rng.choice(covered)
        tr = concrete_tree(c, k=5)
        if tr is None:
            skipped += 1
            continue
        D = tr.build()
        Hverts, A, B = heart_parts(D)
        # sanity: masks of the concrete tree match the case
        P2 = frozenset(v for v in range(5) if any(D.has(v, x) for x in A))
        M2 = frozenset(v for v in range(5) if any(D.has(y, v) for y in B))
        assert P2 == c.P and M2 == c.M, (P2, M2, c.P, c.M)
        T = gen_adversarial(10, rng, count=1)[0]
        order = T.median_order(tries=60)
        if order is None or not T._is_median(order):
            skipped += 1
            continue
        # choose the window position r = |B|+k_B+delta with delta in a small range
        kB = len(B)
        found = False
        for delta in range(-2 * len(c.M), 2 * len(c.P) + 3):
            r = len(B) + kB + delta
            if r < 0 or r + W - 1 >= T.n:
                continue
            pat = T.pattern(order, r, W)
            plan = pureplan.find_plan(c, pat, W)
            if plan is None:
                continue
            # reconcile delta: the plan is valid for any delta in its range; use ours
            Wp, s0, s1, posp, fRp, fLp, lop = plan
            lo2, hi2 = pureplan.plan_delta_range(c.P, c.M, Wp, s0, s1, posp, fRp, fLp)
            if not (lo2 <= delta <= hi2):
                continue
            plan = (Wp, s0, s1, posp, fRp, fLp, delta)
            phi = plan_embedding(D, Hverts, A, B, c.P, c.M, plan, T, order, 10)
            built += 1
            if phi is not None and verify_embedding(D, T, phi):
                verified += 1
                found = True
            else:
                print(f"  !! plan construction failed at trial {t}, case {c.key()}")
                import pickle
                pickle.dump((c.H.arcs, sorted(c.P), sorted(c.M), tr.a, tr.b,
                             T.out, order, plan), open('failcase.pkl', 'wb'))
            break
        if not found:
            skipped += 1
    return built, verified, skipped


if __name__ == "__main__":
    t0 = time.time()
    built, verified, skipped = run(trials=60, seed=20261128, W=5)
    print(f"plan-based embeddings: constructed {built}, verified {verified}, "
          f"skipped {skipped}  ({time.time()-t0:.1f}s)")
