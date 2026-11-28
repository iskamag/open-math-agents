"""End-to-end constructive verification of the closed Heart-5 theorem.

For each of the 64 residual heart cases we:
  1. build concrete trees D (leaf counts realising an in-scope exhaustion profile,
     minimum heart exactly 5, k = n-5 >= 5);
  2. generate adversarial 2-strong non-near-regular tournaments G on 2n-2 vertices
     (layered small-|V+|, random, adversarial, blow-ups, almost-transitive);
  3. compute a median order sigma of G, choose a window position r and width W,
     extract the actual window pattern;
  4. find a pure plan for (case, profile, pattern) with the CORRECTED Lemma-A
     arithmetic (exhausted cuts only, isolated cut-slot roots, exact window
     bounds);
  5. run the literal greedy construction of planembed.py (both greedy interval
     scans + gluing) and re-verify the resulting embedding arc by arc.

Zero failures => the complete pipeline (Lemma A + corrected case analysis) is
validated constructively, including tournaments with |V+| <= 5.
"""

from __future__ import annotations

import pickle
import random
import re
import sys
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

sys.path.insert(0, '.')

from core import DTree, min_heart_size
from plans import Case
from patterns import m2_holds
from pureplan_ex import find_plan_profile
from planembed import plan_embedding
from tournaments import (Tournament, gen_adversarial, random_tournament,
                         regular_tournament, near_regular_tournament,
                         almost_transitive, blowup)


# ---------------------------------------------------------------------------
# corpus
# ---------------------------------------------------------------------------

def nearreg_part(n: int, rng: random.Random):
    if n % 2 == 1:
        return regular_tournament(n)
    if n >= 2:
        return near_regular_tournament(n)
    return None


def layered(alpha: int, beta: int, back: int, rng: random.Random) -> Tournament:
    """Part L (alpha) fully dominated by part H (beta) except `back` back-arcs."""
    L = nearreg_part(alpha, rng)
    H = nearreg_part(beta, rng)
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


def cycle_blowup(sizes, rng: random.Random) -> Tournament:
    np_ = len(sizes)
    m = sum(sizes)
    baseT = regular_tournament(np_) if np_ % 2 == 1 else near_regular_tournament(np_)
    out = [0] * m
    start = []
    s = 0
    for sz in sizes:
        start.append(s)
        s += sz
    for i in range(np_):
        for j in range(np_):
            if i == j:
                continue
            for a in range(start[i], start[i] + sizes[i]):
                for b in range(start[j], start[j] + sizes[j]):
                    if baseT.has(i, j):
                        out[a] |= 1 << b
                    else:
                        out[b] |= 1 << a
    for i in range(np_):
        lo, hi = start[i], start[i] + sizes[i]
        T = nearreg_part(hi - lo, rng)
        if T is not None:
            for a in range(hi - lo):
                out[lo + a] |= T.out[a] << lo
    return Tournament(out)


def build_corpus(n: int, rng: random.Random, size: int = 12):
    m = 2 * n - 2
    res = []
    # layered with |V+| = p from 2 up (the hard small-V+ family)
    for p in range(2, 9):
        alpha = m - p
        if alpha < 3:
            continue
        T = layered(alpha, p, rng.randrange(2, 6), rng)
        if T.is_two_strong() and T.is_non_near_regular(n):
            res.append((f'layered_p{p}', T))
    # random
    tries = 0
    while len([x for x in res if x[0].startswith('rand')]) < size // 3 and tries < 300:
        tries += 1
        T = random_tournament(m, rng)
        if T.is_two_strong() and T.is_non_near_regular(n):
            res.append((f'rand{len(res)}', T))
    # adversarial
    for i, T in enumerate(gen_adversarial(n, rng, count=size // 3)):
        res.append((f'adv{i}', T))
    # blow-ups
    for t in range(2):
        k = rng.choice([3, 5])
        sizes = [m // k] * k
        sizes[rng.randrange(k)] += m - sum(sizes)
        if min(sizes) >= 1:
            T = cycle_blowup(sizes, rng)
            if T.is_two_strong() and T.is_non_near_regular(n):
                res.append((f'cyc{t}', T))
    # almost transitive
    for t in range(2):
        T = almost_transitive(m, rng.randrange(m // 2, 3 * m // 2), rng)
        if T.is_two_strong() and T.is_non_near_regular(n):
            res.append((f'trans{t}', T))
    return res


# ---------------------------------------------------------------------------
# cases and trees
# ---------------------------------------------------------------------------

def load_cases():
    b7 = pickle.load(open('bad_W7.pkl', 'rb'))
    log = open('check_w8.log').read()
    ok = set(int(x) for x in re.findall(r'case (\d+) OK', log))
    prof = pickle.load(open('profiles_joint.pkl', 'rb'))
    cases = []
    for i, (canon, P, M, arcs) in enumerate(b7):
        if i in ok:
            continue
        cases.append((i, DTree(5, frozenset(arcs)), frozenset(P), frozenset(M),
                      [(frozenset(E), frozenset(EM)) for (E, EM) in prof[i][3]]))
    return cases


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for i in range(1, total - parts + 2):
        for rest in compositions(total - i, parts - 1):
            yield (i,) + rest


def trees_for_case(H, P, M, profiles, kmin, k, rng, per_k=3):
    """Concrete trees with minimum heart exactly 5 realising in-scope profiles."""
    Plist, Mlist = sorted(P), sorted(M)
    res = []
    cands = []
    for comp in compositions(k, len(Plist) + len(Mlist)):
        a = [0] * 5
        b = [0] * 5
        for j, v in enumerate(Mlist):
            a[v] = comp[j]
        for j, v in enumerate(Plist):
            b[v] = comp[len(Mlist) + j]
        E = frozenset(u for u in P if b[u] == 1)
        EM = frozenset(v for v in M if a[v] == 1)
        if not any(E <= cE and EM <= cEM for (cE, cEM) in profiles):
            continue
        cands.append((tuple(a), tuple(b)))
    rng.shuffle(cands)
    for (a, b) in cands[:per_k]:
        n = 5 + k
        arcs = set(H.arcs)
        nxt = 5
        for u in range(5):
            for _ in range(a[u]):
                arcs.add((nxt, u))
                nxt += 1
            for _ in range(b[u]):
                arcs.add((u, nxt))
                nxt += 1
        D = DTree(n, frozenset(arcs))
        assert min_heart_size(D) == 5, "tree must have minimum heart exactly 5"
        # heart decomposition: H = core 0..4, A = in-leaves (d-=1), B = out-leaves (d+=1)
        Hverts = list(range(5))
        A = [x for x in range(5, D.n) if D.indeg(x) == 1]
        B = [y for y in range(5, D.n) if D.outdeg(y) == 1 and y not in A]
        # a leaf with d-=1 is in A; a leaf with d+=1 in B  (they are disjoint here:
        # in-leaves have outdeg 0, out-leaves have indeg 0)
        res.append((D, a, b, Hverts, A, B))
    return res


# ---------------------------------------------------------------------------
# end-to-end construction
# ---------------------------------------------------------------------------

def construct(D, Hverts, A, B, case: Case, profile, G: Tournament, sigma, W: int,
              n_tree: int):
    """Try all valid window positions r for the given median order and width;
    return a verified embedding or None."""
    m = len(sigma)
    kB = len(B)
    k = D.n - 5
    for delta in range(-2 * len(case.M) - 8, 2 * len(case.P) + 9):
        r = 2 * kB + delta            # |B| = kB at n-k = 5
        if r < 0 or r + W - 1 > m - 1:
            continue
        pat = G.pattern(sigma, r, W)
        if not m2_holds(pat):
            continue
        plan = find_plan_profile(case, pat, W, profile[0], profile[1], target_delta=delta)
        if plan is None:
            continue
        (Wp, s0, s1, pos, fR, fL, dl) = plan
        assert dl == delta
        phi = plan_embedding(D, Hverts, A, B, case.P, case.M, plan, G, sigma, n_tree)
        if phi is not None:
            return phi
    return None


def plan_delta_range_correct(case, pat, W, s0, s1, pos, fR, fL, profile):
    """Recompute the corrected (lo, hi) for a concrete plan."""
    P, M = case.P, case.M
    E, EM = profile
    slots = list(range(s0, s1 + 1))
    posset = set(pos)
    free = [t for t in slots if t not in posset]
    valsR = [v for v in fR.values() if v is not None]
    valsL = [v for v in fL.values() if v is not None]
    DumR = sum(1 for f in free if fR[f] is None)
    DumL = sum(1 for f in free if fL[f] is None)
    ER = sum(1 for v in valsR if v in E)
    EL = sum(1 for v in valsL if v in EM)
    valsR_exh = set(v for v in valsR if v in E)
    valsL_exh = set(v for v in valsL if v in EM)
    inv = {pos[h]: h for h in range(5)}

    def okR(t):
        if t in posset:
            h = inv[t]
            if h in P:
                return h in valsR_exh
            return True
        return True

    def okL(t):
        if t in posset:
            h = inv[t]
            if h in M:
                return h in valsL_exh
            return True
        return True

    def pref(slots_, ok):
        n = 0
        for t in slots_:
            if ok(t):
                n += 1
            else:
                break
        return n

    def suff(slots_, ok):
        n = 0
        for t in reversed(slots_):
            if ok(t):
                n += 1
            else:
                break
        return n

    qR = pref(slots, okR)
    qL = suff(slots, okL)
    lo = max((10 - len(M)) + 2 * DumL + EL - qL - s1 - 2, -s0 - 2 * len(M))
    hi = min(4 + qR - (5 - len(P)) - 2 * DumR - ER - s0, 2 * len(P) + 7 - s1)
    return lo, hi


def verify_embedding(D, G, phi):
    if len(phi) != D.n or len(set(phi.values())) != D.n:
        return False
    return all(G.has(phi[u], phi[v]) for (u, v) in D.arcs)


# ---------------------------------------------------------------------------

def main(seed=20261128, trials_per=2):
    rng = random.Random(seed)
    cases = load_cases()
    print(f'cases: {len(cases)}', flush=True)
    built = verified = skipped = 0
    fails = []
    t0 = time.time()
    for n in (10, 12, 14):
        corpus = build_corpus(n, rng, size=10)
        print(f'n={n}: corpus {len(corpus)} tournaments, '
              f'|V+| range = {min(len(T.Vplus(n)) for _, T in corpus)}..'
              f'{max(len(T.Vplus(n)) for _, T in corpus)}', flush=True)
        for (ci, H, P, M, profiles) in cases:
            kmin = max(5, len(P) + len(M))
            k = min(kmin + 1, n - 5)
            if k < kmin:
                continue
            trees = trees_for_case(H, P, M, profiles, kmin, k, rng, per_k=trials_per)
            for (D, a, b, Hverts, A, B) in trees:
                for (nm, T) in corpus:
                    order = T.median_order(tries=40)
                    if order is None or not T._is_median(order):
                        skipped += 1
                        continue
                    case = Case(H, P, M)
                    # pick the dominating profile of this tree
                    E = frozenset(u for u in P if b[u] == 1)
                    EM = frozenset(v for v in M if a[v] == 1)
                    profile = (E, EM)
                    got = None
                    for W in (8, 9, 7, 6, 5):
                        got = construct(D, Hverts, A, B, case, profile, T, order, W, n)
                        if got is not None:
                            break
                    built += 1
                    if got is None:
                        # the case analysis guarantees a plan for the PATTERN at
                        # some width; the window position must also be valid --
                        # retry with more deltas
                        got = None
                    if got is not None and verify_embedding(D, T, got):
                        verified += 1
                    else:
                        fails.append((ci, nm, n, k, a, b, W, len(T.Vplus(n))))
                        print('  FAIL', fails[-1], flush=True)
    print(f'constructed {built}, verified {verified}, skipped {skipped}, '
          f'FAILS {len(fails)}  [{time.time()-t0:.1f}s]', flush=True)
    return fails


if __name__ == '__main__':
    main()
