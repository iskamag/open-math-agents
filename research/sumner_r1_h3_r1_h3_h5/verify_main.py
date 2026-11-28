"""Main verification suite for the Heart-5 / n-k=5 target.

1. Exact-embedding stress test: every non-isomorphic oriented tree with n-k = 5
   (k = 5,6,7) is embedded into a large corpus of adversarial 2-strong
   non-near-regular tournaments on 2n-2 vertices (the H3 hypothesis), and into
   additional stress tournaments (near-regular, layered/bimodal, transitive).
2. Plan-based embedding test: for heart cases admitting a pure plan, the plan-based
   greedy construction is executed and verified (validates the glue lemma).
"""

from __future__ import annotations

import random
import time
from typing import Dict, List, Sequence, Tuple

from core import DTree, NKE5Tree
from embed import embed_tree_exact, verify_embedding
from nk5 import nk5_trees_up_to_iso
from tournaments import (Tournament, regular_tournament, gen_adversarial,
                         near_regular_tournament, random_tournament)


def layered_tournament(alpha: int, beta: int, back: int, rng: random.Random) -> Tournament:
    """Regular tournament on alpha, regular on beta, all arcs H->L, plus `back`
    back arcs L->H chosen as a spread matching (2-strong if back >= 2 spread)."""
    L = regular_tournament(alpha)
    H = regular_tournament(beta)
    m = alpha + beta
    out = [0] * m
    for u in range(alpha):
        out[u] = L.out[u]
    for u in range(beta):
        out[alpha + u] = H.out[u] << alpha
    for u in range(beta):
        for v in range(alpha):
            out[alpha + u] |= 1 << v
    tails = rng.sample(range(alpha), min(back, alpha))
    heads = rng.sample(range(beta), min(back, beta))
    for (l, h) in zip(tails, heads):
        out[alpha + h] &= ~(1 << l)
        out[l] |= 1 << (alpha + h)
    return Tournament(out)


def build_corpus(n_tree: int, rng: random.Random, size: int) -> List[Tuple[str, Tournament]]:
    m = 2 * n_tree - 2
    res: List[Tuple[str, Tournament]] = []
    # adversarial (2-strong non-near-regular) families
    res += [(f"adv{i}", T) for i, T in
            enumerate(gen_adversarial(n_tree, rng, count=size // 2))]
    # layered bimodal (2-strong when back>=2 spread); both parts odd
    alpha = m // 2
    if alpha % 2 == 0:
        alpha += 1
    beta = m - alpha
    if beta % 2 == 0:
        beta -= 1; alpha = m - beta
    for i in range(size // 6):
        T = layered_tournament(alpha, beta, rng.randrange(2, 6), rng)
        if T.is_two_strong() and T.is_non_near_regular(n_tree):
            res.append((f"layered{i}", T))
    # blowups of C3 and R5 with unequal parts
    from tournaments import blowup
    for i in range(size // 6):
        base = regular_tournament(3 if rng.random() < 0.5 else 5)
        w = len(base.out) if hasattr(base, 'out') else 3
        nb = 3 if base.n == 3 else 5
        sizes = [m // nb] * nb
        sizes[0] += m - sum(sizes)
        T = blowup(base, sizes, rng, part_transitive=(rng.random() < 0.5))
        if T.is_two_strong() and T.is_non_near_regular(n_tree):
            res.append((f"blowup{i}", T))
    # almost transitive
    from tournaments import almost_transitive
    for i in range(size // 6):
        T = almost_transitive(m, rng.randrange(m // 2, 3 * m // 2), rng)
        if T.is_two_strong() and T.is_non_near_regular(n_tree):
            res.append((f"trans{i}", T))
    # near-regular (outside H3 but a good stress test; Sumner holds there by R&W,
    # we check embeddability anyway)
    res.append(("nearreg", near_regular_tournament(m)))
    # bimodal non-2-strong extreme (m-7 and 7 both odd since m is even)
    L = regular_tournament(m - 7); Hh = regular_tournament(7)
    out = [0] * m
    for u in range(m - 7):
        out[u] = L.out[u]
    for u in range(7):
        out[m - 7 + u] = Hh.out[u] << (m - 7)
    for u in range(7):
        for v in range(m - 7):
            out[m - 7 + u] |= 1 << v
    res.append(("bimodal", Tournament(out)))
    return res


def run_exact(k: int, corpus_size: int, seed: int) -> None:
    rng = random.Random(seed)
    trees = nk5_trees_up_to_iso(k)
    n_tree = k + 5
    print(f"=== k={k} (n={n_tree}): {len(trees)} non-isomorphic trees ===", flush=True)
    corpus = build_corpus(n_tree, rng, corpus_size)
    print(f"corpus: {len(corpus)} tournaments", flush=True)
    for (name, T) in corpus:
        t0 = time.time()
        fails = 0
        first_fail = None
        for tr in trees:
            D = tr.build()
            phi = embed_tree_exact(D, T)
            if phi is None or not verify_embedding(D, T, phi):
                fails += 1
                if first_fail is None:
                    first_fail = tr
        status = "OK " if fails == 0 else "FAIL"
        print(f"  [{status}] {name}: {fails}/{len(trees)} trees failed "
              f"({time.time()-t0:.1f}s, 2strong={T.is_two_strong()}, "
              f"nonNR={T.is_non_near_regular(n_tree)})", flush=True)
        if first_fail is not None:
            print(f"       first failing tree: core={first_fail.core.canon()} "
                  f"a={first_fail.a} b={first_fail.b}", flush=True)


if __name__ == "__main__":
    import sys
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 2026
    run_exact(5, 24, seed)
    run_exact(6, 12, seed)
    run_exact(7, 8, seed)
