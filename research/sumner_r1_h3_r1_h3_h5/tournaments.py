"""Tournaments: generation, structural checks, median orders."""

from __future__ import annotations

import random
from typing import Iterable, List, Optional, Sequence, Set, Tuple

from patterns import Pattern, m2_holds


class Tournament:
    """Tournament on n vertices, stored as a list of out-bitmasks."""

    def __init__(self, out: Sequence[int]):
        self.n = len(out)
        self.out = list(out)
        self.inn = [0] * self.n
        for u in range(self.n):
            m = out[u]
            while m:
                b = m & -m
                v = b.bit_length() - 1
                self.inn[v] |= 1 << u
                m ^= b
        # sanity: exactly one direction per pair
        for u in range(self.n):
            for v in range(u + 1, self.n):
                if ((self.out[u] >> v) & 1) == ((self.out[v] >> u) & 1):
                    raise ValueError(f"not a tournament: pair ({u},{v})")

    # -- basic --------------------------------------------------------------
    def has(self, u: int, v: int) -> bool:
        return (self.out[u] >> v) & 1 == 1

    def outdeg(self, u: int) -> int:
        return bin(self.out[u]).count("1")

    def indeg(self, u: int) -> int:
        return bin(self.inn[u]).count("1")

    def Vplus(self, n: int) -> Set[int]:
        """n here is the tree order; the tournament has 2n-2 vertices."""
        return {v for v in range(self.n) if self.outdeg(v) >= n - 1}

    def Vminus(self, n: int) -> Set[int]:
        return {v for v in range(self.n) if self.indeg(v) >= n - 1}

    # -- strength -----------------------------------------------------------
    def _reach(self, start: int, forward: bool = True) -> Set[int]:
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            nbrs = self.out[u] if forward else self.inn[u]
            m = nbrs & ~sum(1 << x for x in seen)
            while m:
                b = m & -m
                v = b.bit_length() - 1
                seen.add(v)
                stack.append(v)
                m ^= b
        return seen

    def is_strong(self) -> bool:
        if self.n <= 1:
            return True
        return len(self._reach(0, True)) == self.n

    def is_two_strong(self) -> bool:
        for v in range(self.n):
            # G - v is strong
            verts = [u for u in range(self.n) if u != v]
            if not verts:
                return True
            # reachability in the induced subtournament
            start = verts[0]
            seen = {start}
            stack = [start]
            while stack:
                u = stack.pop()
                m = self.out[u]
                while m:
                    b = m & -m
                    w = b.bit_length() - 1
                    if w != v and w not in seen:
                        seen.add(w)
                        stack.append(w)
                    m ^= b
            if len(seen) != self.n - 1:
                return False
        return True

    def is_near_regular(self, n: int) -> bool:
        return all(self.outdeg(v) in (n - 2, n - 1) for v in range(self.n))

    def is_non_near_regular(self, n: int) -> bool:
        return not self.is_near_regular(n)

    # -- median order -------------------------------------------------------
    def median_order(self, tries: int = 200, seed: int = 0) -> List[int]:
        """Find an order satisfying M2R/M2L (a local median order).

        We use a simple heuristic: start from a random order and repeatedly move a
        vertex to a better position (local search on the number of forward arcs),
        then check M2.  For the sizes used here (<= 24) this is fast.
        """
        rng = random.Random(seed)
        best = None
        for _ in range(tries):
            order = list(range(self.n))
            rng.shuffle(order)
            order = self._local_search(order)
            if self._is_median(order):
                return order
            if best is None or self._forward(order) > self._forward(best):
                best = order
        return best  # may fail M2; caller should check

    def _forward(self, order: Sequence[int]) -> int:
        pos = [0] * self.n
        for i, v in enumerate(order):
            pos[v] = i
        cnt = 0
        for u in range(self.n):
            m = self.out[u]
            while m:
                b = m & -m
                v = b.bit_length() - 1
                if pos[u] < pos[v]:
                    cnt += 1
                m ^= b
        return cnt

    def _local_search(self, order: List[int]) -> List[int]:
        """Insertion-sort style improvement of the number of forward arcs."""
        cur = list(order)
        improved = True
        while improved:
            improved = False
            base = self._forward(cur)
            for i in range(self.n):
                v = cur.pop(i)
                best_pos, best_val = i, -1
                for j in range(self.n + 1):
                    cur.insert(j, v)
                    val = self._forward(cur)
                    if val > best_val:
                        best_val, best_pos = val, j
                    if j < len(cur):
                        cur.pop(j)
                    else:
                        cur.pop()
                cur.insert(best_pos, v)
                if best_val > base:
                    improved = True
                    base = best_val
            # cap
        return cur

    def _is_median(self, order: Sequence[int]) -> bool:
        out = [0] * self.n
        pos = [0] * self.n
        for i, v in enumerate(order):
            pos[v] = i
        for u in range(self.n):
            m = self.out[u]
            while m:
                b = m & -m
                v = b.bit_length() - 1
                out[pos[u]] |= 1 << pos[v]
                m ^= b
        return m2_holds(out)

    def pattern(self, order: Sequence[int], c: int, W: int) -> Pattern:
        """Window pattern [c, c+W-1] of the given order."""
        out = [0] * W
        for i in range(W):
            u = order[c + i]
            for j in range(W):
                if i != j and self.has(u, order[c + j]):
                    out[i] |= 1 << j
        return tuple(out)


# ---------------------------------------------------------------------------
# Generators
# ---------------------------------------------------------------------------

def random_tournament(n: int, rng: random.Random) -> Tournament:
    out = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < 0.5:
                out[u] |= 1 << v
            else:
                out[v] |= 1 << u
    return Tournament(out)


def rotational_tournament(n: int, shifts: Sequence[int]) -> Tournament:
    """Circulant tournament on Z_n: i -> i+s (mod n) for s in shifts."""
    out = [0] * n
    for i in range(n):
        for s in shifts:
            out[i] |= 1 << ((i + s) % n)
    return Tournament(out)


def regular_tournament(n: int) -> Tournament:
    """Regular tournament on odd n: i -> i+1..i+(n-1)/2."""
    assert n % 2 == 1
    return rotational_tournament(n, range(1, (n + 1) // 2))


def near_regular_tournament(n: int) -> Tournament:
    """Near-regular tournament on even n (all out-degrees n/2-1 or n/2)."""
    assert n % 2 == 0
    # take regular tournament on n-1 (odd) plus one vertex inserted in the middle
    base = regular_tournament(n - 1)
    out = [0] * n
    for u in range(n - 1):
        out[u] = base.out[u]
    # new vertex n-1: beat n/2-1, lose to n/2
    for v in range(n - 1):
        if v < n // 2 - 1:
            out[n - 1] |= 1 << v
        else:
            out[v] |= 1 << (n - 1)
    return Tournament(out)


def blowup(base: Tournament, sizes: Sequence[int], rng: random.Random,
           part_transitive: bool = True) -> Tournament:
    """Blow-up of a tournament: replace vertex i by a part of size sizes[i].

    Arcs between parts follow the base; inside a part we use a transitive (or random)
    tournament."""
    n = sum(sizes)
    out = [0] * n
    start = []
    s = 0
    for sz in sizes:
        start.append(s)
        s += sz
    for i in range(len(sizes)):
        for j in range(len(sizes)):
            if i == j:
                continue
            for a in range(start[i], start[i] + sizes[i]):
                for b in range(start[j], start[j] + sizes[j]):
                    if base.has(i, j):
                        out[a] |= 1 << b
                    else:
                        out[b] |= 1 << a
    for i in range(len(sizes)):
        lo, hi = start[i], start[i] + sizes[i]
        if part_transitive:
            for a in range(lo, hi):
                for b in range(a + 1, hi):
                    out[a] |= 1 << b
        else:
            for a in range(lo, hi):
                for b in range(a + 1, hi):
                    if rng.random() < 0.5:
                        out[a] |= 1 << b
                    else:
                        out[b] |= 1 << a
    return Tournament(out)


def almost_transitive(n: int, back_arcs: int, rng: random.Random) -> Tournament:
    """Transitive tournament plus a few back arcs (reversed pairs)."""
    out = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            out[u] |= 1 << v
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    rng.shuffle(pairs)
    for (u, v) in pairs[:back_arcs]:
        out[u] &= ~(1 << v)
        out[v] |= 1 << u
    return Tournament(out)


def gen_adversarial(n_tree: int, rng: random.Random, count: int = 1) -> List[Tournament]:
    """Generate a mix of tournaments on 2n-2 vertices, filtered to 2-strong
    non-near-regular (the H3 hypothesis)."""
    m = 2 * n_tree - 2
    res = []
    attempts = 0
    while len(res) < count and attempts < count * 500:
        attempts += 1
        kind = rng.randrange(6)
        if kind == 0:
            T = random_tournament(m, rng)
        elif kind == 1:
            # near-regular base + perturbation
            T = near_regular_tournament(m)
            # perturb a few pairs
            pairs = [(u, v) for u in range(m) for v in range(u + 1, m)]
            rng.shuffle(pairs)
            for (u, v) in pairs[:rng.randrange(1, max(2, m // 2))]:
                if T.has(u, v):
                    T.out[u] &= ~(1 << v); T.out[v] |= 1 << u
                    T.inn[v] &= ~(1 << u); T.inn[u] |= 1 << v
                else:
                    T.out[v] &= ~(1 << u); T.out[u] |= 1 << v
                    T.inn[u] &= ~(1 << v); T.inn[v] |= 1 << u
        elif kind == 2:
            # blowup of a small regular tournament with unequal parts
            base = regular_tournament(3)
            # random sizes summing to m
            sizes = [m // 3] * 3
            sizes[0] += m - sum(sizes)
            T = blowup(base, sizes, rng, part_transitive=(rng.random() < 0.5))
        elif kind == 3:
            base = regular_tournament(5)
            sizes = [m // 5] * 5
            sizes[rng.randrange(5)] += m - sum(sizes)
            T = blowup(base, sizes, rng, part_transitive=(rng.random() < 0.5))
        elif kind == 4:
            T = almost_transitive(m, rng.randrange(1, m), rng)
        else:
            # random with biased degrees (polarized)
            p = rng.random()
            out = [0] * m
            for u in range(m):
                for v in range(u + 1, m):
                    if rng.random() < p:
                        out[u] |= 1 << v
                    else:
                        out[v] |= 1 << u
            T = Tournament(out)
        if T.is_two_strong() and T.is_non_near_regular(n_tree):
            res.append(T)
    return res


if __name__ == "__main__":
    import time
    rng = random.Random(12345)
    t0 = time.time()
    ts = gen_adversarial(10, rng, count=5)
    print("generated", len(ts), "tournaments in %.1fs" % (time.time() - t0))
    for T in ts:
        print("  n=", T.n, "2strong=", T.is_two_strong(), "nonNR=", T.is_non_near_regular(10),
              "degrees=", sorted(T.outdeg(v) for v in range(T.n)))
