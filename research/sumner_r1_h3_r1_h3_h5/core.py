"""Core combinatorics for Sumner H3: oriented trees, hearts, masks, window patterns.

Conventions
-----------
* A digraph on vertices 0..n-1 is stored as a set of arcs ``arcs`` (pairs (u,v) meaning u->v)
  together with bitsets ``out`` and ``inn`` (out[u] = bitmask of out-neighbours).
* An *oriented tree* is a digraph whose underlying graph is a tree and every edge is
  oriented one way.  Leaves are vertices of total degree 1.
* A *heart decomposition* (H, A, B) of an oriented tree D is a partition of V(D) with
  H = the heart, A = in-arborescence part (d^-(x)=1 for x in A), B = out-arborescence
  part (d^+(y)=1 for y in B), no arcs between A and B, and T[H] connected.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, List, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# Oriented trees
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DTree:
    """An oriented tree, immutable, with bitset adjacency."""
    n: int
    arcs: FrozenSet[Tuple[int, int]]

    def __post_init__(self):
        object.__setattr__(self, "out", [0] * self.n)
        object.__setattr__(self, "inn", [0] * self.n)
        object.__setattr__(self, "und", [0] * self.n)
        out = list(self.out)
        inn = list(self.inn)
        und = list(self.und)
        for (u, v) in self.arcs:
            out[u] |= 1 << v
            inn[v] |= 1 << u
            und[u] |= 1 << v
            und[v] |= 1 << u
        object.__setattr__(self, "out", out)
        object.__setattr__(self, "inn", inn)
        object.__setattr__(self, "und", und)

    # -- basic queries ------------------------------------------------------
    def has(self, u: int, v: int) -> bool:
        return (u, v) in self.arcs

    def deg(self, u: int) -> int:
        return bin(self.und[u]).count("1")

    def outdeg(self, u: int) -> int:
        return bin(self.out[u]).count("1")

    def indeg(self, u: int) -> int:
        return bin(self.inn[u]).count("1")

    def leaves(self) -> Tuple[int, ...]:
        return tuple(u for u in range(self.n) if self.deg(u) == 1)

    def internal(self) -> Tuple[int, ...]:
        return tuple(u for u in range(self.n) if self.deg(u) >= 2)

    def is_tree(self) -> bool:
        if self.n == 0:
            return False
        if len(self.arcs) != self.n - 1:
            return False
        # connectivity on the underlying graph
        seen = 1
        frontier = [0]
        visited = {0}
        while frontier:
            u = frontier.pop()
            m = self.und[u] & ~seen
            while m:
                b = m & -m
                v = b.bit_length() - 1
                seen |= b
                visited.add(v)
                frontier.append(v)
                m ^= b
        return len(visited) == self.n

    def reversed(self) -> "DTree":
        return DTree(self.n, frozenset((v, u) for (u, v) in self.arcs))

    # -- canonical form (lexicographic adjacency bit matrix over relabellings) -
    def canon(self) -> Tuple[int, ...]:
        """Canonical form: lexicographically smallest tuple of out-bitmasks over all
        relabellings.  Only used for tiny n (n <= 8)."""
        n = self.n
        best = None
        for perm in itertools.permutations(range(n)):
            # out-mask of image vertex perm[u]
            masks = [0] * n
            for u in range(n):
                m = self.out[u]
                while m:
                    b = m & -m
                    v = b.bit_length() - 1
                    masks[perm[u]] |= 1 << perm[v]
                    m ^= b
            key = tuple(masks)
            if best is None or key < best:
                best = key
        return best

    def relabel(self, perm: Sequence[int]) -> "DTree":
        """Return the tree with vertex u renamed perm[u]."""
        return DTree(self.n, frozenset((perm[u], perm[v]) for (u, v) in self.arcs))

    def automorphisms(self) -> List[Tuple[int, ...]]:
        n = self.n
        auts = []
        for perm in itertools.permutations(range(n)):
            ok = True
            for (u, v) in self.arcs:
                if (perm[u], perm[v]) not in self.arcs:
                    ok = False
                    break
            if ok:
                auts.append(perm)
        return auts

    def is_isomorphic(self, other: "DTree") -> bool:
        return self.n == other.n and self.canon() == other.canon()


def make_tree(n: int, edges: Iterable[Tuple[int, int]]) -> DTree:
    """Build an oriented tree from a list of oriented edges (u->v)."""
    arcs = frozenset((int(u), int(v)) for (u, v) in edges)
    t = DTree(n, arcs)
    assert t.is_tree(), "not a tree"
    return t


def underlying_trees(n: int) -> List[Set[FrozenSet[int]]]:
    """All labelled trees on n vertices (as sets of undirected edges {u,v} with u<v)."""
    if n == 1:
        return [set()]
    # Prüfer sequences
    out = []
    for seq in itertools.product(range(n), repeat=n - 2):
        deg = [1] * n
        for x in seq:
            deg[x] += 1
        edges = set()
        seq = list(seq)
        for x in seq:
            # find smallest leaf
            leaf = min(i for i in range(n) if deg[i] == 1)
            edges.add(frozenset((leaf, x)))
            deg[leaf] -= 1
            deg[x] -= 1
        u, v = [i for i in range(n) if deg[i] == 1]
        edges.add(frozenset((u, v)))
        out.append(edges)
    # deduplicate (different Prüfer sequences can give the same labelled tree? no,
    # but be safe)
    uniq = []
    seen = set()
    for e in out:
        key = frozenset(e)
        if key not in seen:
            seen.add(key)
            uniq.append(e)
    return uniq


def oriented_trees(n: int) -> List[DTree]:
    """All oriented trees on n labelled vertices (all orientations of all trees)."""
    out = []
    for edges in underlying_trees(n):
        elist = sorted(tuple(sorted(e)) for e in edges)
        for bits in range(1 << len(elist)):
            arcs = []
            for i, (u, v) in enumerate(elist):
                arcs.append((u, v) if (bits >> i) & 1 else (v, u))
            out.append(DTree(n, frozenset(arcs)))
    return out


def oriented_trees_up_to_iso(n: int) -> List[DTree]:
    """One representative per isomorphism class of oriented trees on n vertices."""
    seen = {}
    for t in oriented_trees(n):
        seen.setdefault(t.canon(), t)
    return list(seen.values())


# ---------------------------------------------------------------------------
# Heart decomposition
# ---------------------------------------------------------------------------

@dataclass
class Heart:
    H: Tuple[int, ...]          # heart vertices
    A: Tuple[int, ...]          # in-arborescence part
    B: Tuple[int, ...]          # out-arborescence part

    def maskP(self, tree: DTree) -> FrozenSet[int]:
        """Heart vertices that have a child in A."""
        return frozenset(h for h in self.H if any(tree.has(h, x) for x in self.A))

    def maskM(self, tree: DTree) -> FrozenSet[int]:
        """Heart vertices that have a B-vertex pointing to them."""
        return frozenset(h for h in self.H if any(tree.has(y, h) for y in self.B))


def hearts_of_size(tree: DTree, h: int) -> List[Heart]:
    """Enumerate all heart decompositions with |H| = h.

    Brute force over subsets; only for tiny trees."""
    n = tree.n
    res = []
    for H in itertools.combinations(range(n), h):
        Hs = set(H)
        rest = [v for v in range(n) if v not in Hs]
        # H must induce a connected subtree
        if h > 1:
            seen = {H[0]}
            frontier = [H[0]]
            while frontier:
                u = frontier.pop()
                m = tree.und[u] & ~sum(1 << x for x in seen)
                while m:
                    b = m & -m
                    v = b.bit_length() - 1
                    if v in Hs:
                        seen.add(v)
                        frontier.append(v)
                    m ^= b
            if len(seen) != h:
                continue
        # A vertex outside H may be in A iff indeg = 1, in B iff outdeg = 1; a vertex
        # with both may sit on either side (the definition lets us CHOOSE the split).
        mustA = [x for x in rest if tree.indeg(x) == 1 and tree.outdeg(x) != 1]
        mustB = [y for y in rest if tree.outdeg(y) == 1 and tree.indeg(y) != 1]
        if any(tree.indeg(v) != 1 and tree.outdeg(v) != 1 for v in rest):
            continue
        free = [v for v in rest if tree.indeg(v) == 1 and tree.outdeg(v) == 1]
        found = False
        for mask in range(1 << len(free)):
            A = list(mustA) + [free[i] for i in range(len(free)) if (mask >> i) & 1]
            B = list(mustB) + [free[i] for i in range(len(free)) if not ((mask >> i) & 1)]
            ok = True
            for x in A:
                for y in B:
                    if tree.has(x, y) or tree.has(y, x):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                res.append(Heart(tuple(H), tuple(A), tuple(B)))
                found = True
                break
        if not found:
            continue
    return res


def min_heart_size(tree: DTree) -> int:
    """Smallest h admitting a heart decomposition (brute force; tiny trees only)."""
    for h in range(1, tree.n + 1):
        if hearts_of_size(tree, h):
            return h
    return tree.n + 1


# ---------------------------------------------------------------------------
# Trees with exactly 5 internal vertices (the n-k = 5 family)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class NKE5Tree:
    """A tree whose internal vertices induce a 5-vertex tree, all other vertices leaves.

    ``core`` is an oriented tree on 5 vertices (vertices 0..4 are the core);
    ``a``[i] = number of in-leaves attached to core vertex i (arc leaf->i);
    ``b``[i] = number of out-leaves attached to core vertex i (arc i->leaf).
    """
    core: DTree
    a: Tuple[int, ...]
    b: Tuple[int, ...]

    @property
    def k(self) -> int:
        return sum(self.a) + sum(self.b)

    @property
    def n(self) -> int:
        return 5 + self.k

    def build(self) -> DTree:
        """Materialise as a DTree on n vertices (core 0..4, leaves after)."""
        arcs = set(self.core.arcs)
        nxt = 5
        for i in range(5):
            for _ in range(self.a[i]):
                arcs.add((nxt, i))
                nxt += 1
            for _ in range(self.b[i]):
                arcs.add((i, nxt))
                nxt += 1
        return DTree(5 + self.k, frozenset(arcs))

    def masks(self) -> Tuple[FrozenSet[int], FrozenSet[int]]:
        """Heart masks in the h=4-note convention:
        P = vertices with A-children (arcs core -> leaf, i.e. out-leaves, counted by b),
        M = vertices with B-parents (arcs leaf -> core, i.e. in-leaves, counted by a)."""
        P = frozenset(i for i in range(5) if self.b[i] > 0)
        M = frozenset(i for i in range(5) if self.a[i] > 0)
        return P, M


def nk5_trees(k: int) -> List[NKE5Tree]:
    """All trees with 5 internal vertices and k leaves (labelled; core vertices 0..4)."""
    cores = oriented_trees_up_to_iso(5)
    res = []
    for core in cores:
        for a in _compositions(k, 5):
            for rem in _sub_compositions(a, k):
                pass
    return res


def _compositions(total: int, parts: int) -> Iterable[Tuple[int, ...]]:
    if parts == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in _compositions(total - i, parts - 1):
            yield (i,) + rest


def nk5_trees_fixed_k(k: int) -> List[NKE5Tree]:
    """All (core orientation, a, b) with a_i+b_i >= 0, sum = k, up to core isomorphism
    (a,b are attached to *labelled* core vertices; duplicates are fine for now)."""
    cores = oriented_trees_up_to_iso(5)
    res = []
    for core in cores:
        for a in _compositions(k, 5):
            for b in _compositions(k - sum(a), 5):
                res.append(NKE5Tree(core, a, b))
    return res


if __name__ == "__main__":
    print("oriented trees on 5 vertices up to iso:", len(oriented_trees_up_to_iso(5)))
    for t in oriented_trees_up_to_iso(5):
        print("  n=", t.n, "leaves=", len(t.leaves()), "arcs=", sorted(t.arcs))
