"""Generate all n-k=5 trees up to isomorphism and test exact embedding."""

from __future__ import annotations

import itertools
import random
import time
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple

from core import DTree, NKE5Tree, oriented_trees_up_to_iso
from embed import embed_tree_exact, verify_embedding
from tournaments import Tournament, gen_adversarial


def compositions(total: int, parts: int):
    if parts == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in compositions(total - i, parts - 1):
            yield (i,) + rest


def nk5_trees_up_to_iso(k: int) -> List[NKE5Tree]:
    """All trees with 5 internal vertices and k leaves, up to core isomorphism.

    Leaves of the same orientation at the same core vertex are interchangeable, so a
    tree is determined by the core (oriented 5-tree) and the counts (a_v, b_v)."""
    res = []
    seen = set()
    for core in oriented_trees_up_to_iso(5):
        auts = core.automorphisms()
        for a in compositions(k, 5):
            for b in compositions(k - sum(a), 5):
                # canonicalise under Aut(core)
                best = None
                ccanon = core.canon()
                for aut in auts:
                    aa = tuple(a[aut[i]] for i in range(5))
                    bb = tuple(b[aut[i]] for i in range(5))
                    key = (ccanon, aa, bb)
                    if best is None or key < best:
                        best = key
                if best in seen:
                    continue
                seen.add(best)
                res.append(NKE5Tree(core, a, b))
    return res


if __name__ == "__main__":
    t0 = time.time()
    trees = nk5_trees_up_to_iso(5)
    print("n=10,k=5 trees up to iso:", len(trees), "time %.1fs" % (time.time() - t0))
    # sample exact embedding on a few tournaments
    rng = random.Random(7)
    ts = gen_adversarial(10, rng, count=3)
    print("tournaments:", len(ts))
    t0 = time.time()
    fails = []
    for ti, T in enumerate(ts):
        cnt = 0
        for tr in trees:
            D = tr.build()
            phi = embed_tree_exact(D, T)
            if phi is None or not verify_embedding(D, T, phi):
                cnt += 1
                fails.append((ti, tr))
        print(f"  tournament {ti}: {cnt} trees failed")
    print("total fails:", len(fails), "time %.1fs" % (time.time() - t0))
    for ti, tr in fails[:10]:
        print("  FAIL", ti, tr.core.canon(), tr.a, tr.b)
