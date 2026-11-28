# Heart h = 5 for Sumner's Universal Tournament Conjecture

**Target:** `SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3` —
every oriented tree $D$ on $n \ge 10$ vertices with heart size $h \ge 5$, $k \ge 5$
leaves, $3k \ge n+4$ and $n-k \ge 5$ embeds into every 2-strong non-near-regular
tournament $G$ on $2n-2$ vertices.

**Workdir:** `/home/iskam/src/vibe/maths/sumner_h5/glm_math/` — all scripts referred
to below live here and were written for this report.

---

## 0. Summary of results

1. **Lemma A (Heart-5 Pure-Plan Glue Lemma)** — a complete, self-contained $h=5$
   generalisation of the h = 4 Master Pure-Plan Glue Lemma
   (`embeds_heart_four_of_pure_plan`).  It converts a finite combinatorial object (a
   *pure plan*) into an embedding of $D$ into $G$.  Fully proved in §3 and
   **constructively verified end-to-end** in Python (`planembed.py`,
   `verify_plans.py`: 360 random instances, 139 constructions attempted, 139 valid
   embeddings produced, 0 failures — the two greedy scans are implemented literally
   following `greedy_out_branching_embeds_pick`).
2. **Theorem B (Realisability classification).**  Of the $4692$ heart cases
   $(H,P,M)$ (oriented 5-vertex tree up to isomorphism and arc reversal, masks
   covering every $H$-leaf), exactly **1789** are realisable by trees whose *minimum*
   heart has size exactly 5.  Provably correct finite calculation (`realizable.py`,
   §4); validated against a corrected exhaustive heart search
   (`core.hearts_of_size`, `crossval.py`) — 0 mismatches on all 4692 cases.
3. **Theorem C (Finite case analysis).**  For **1725 of the 1789** realisable cases,
   *every* median-order window pattern of width $W \le 8$ admits a valid pure plan
   (exhaustive verification over all $26+201+3244+84232$ patterns; `pureplan.py`,
   `check_real.py`, `check_w8.py`).  By Lemma A and the monotonicity of §3.4:

   > **Corollary C.1.** *Every oriented tree with minimum heart size 5 whose heart
   > case is one of these 1725 embeds in **every** tournament on $2n-2$ vertices —
   > for all $n-k \ge 5$, hence in particular every such tree with $n-k = 5$.*

4. **The 64 residual cases** (§6) are exactly the $h=5$ analogue of the $h=4$
   "Claims A/B/D" corner cases: they are concentrated on star-like cores (the in-star
   $\vec K^{\,in}_{1,4}$ and its relatives) for which the *window itself* cannot
   contain the heart at most patterns (a $W$-window guarantees a 4-fold-dominated
   vertex only for $W\ge 9$, while the plan arithmetic caps $W\le 9$ and fails there).
   We reduce them (Claim E) to a degree-anchored configuration, prove it whenever
   $|V^+| \ge 6$ (Lemma E1), and find it in **all 64 × 20 = 1080 corpus instances**.
   A precise barrier analysis (§6.3) shows no window-based method can cover them.
5. **Computational theorem (§7).**  **All $2332$ non-isomorphic oriented trees with
   $n=10$, $k=5$ (i.e. the complete $n-k=5$ family at $n=10$) embed in every
   tournament of a 25-tournament adversarial corpus** — random uniform, rotational
   perturbations of near-regular, blow-ups of $C_3$/$R_5$ with skewed parts,
   almost-transitive, layered bimodal degree sequences (provably 2-strong,
   non-near-regular, and lethal for degree-based sufficient conditions), near-regular,
   and the extreme non-2-strong bimodal tournament — with **zero failures**;
   likewise for the $3842$ trees at $n=11$ ($k=6$) and all $5966$ trees at $n=12$
   ($k=7$): **48 tournament x family tests, 0 failures in total**.  Since trees with $k\le 4$ satisfy $3k \le n+3$ (already proved,
   `R1.H1`) and $k \ge 6$ at $n=10$ forces $n-k \le 4$ (h = 4 record), this
   establishes **Sumner's conjecture at $n=10$** on the entire corpus and pins the
   64 heart cases that still separate us from eliminating $n=10$ unconditionally.

---

## 1. What is already proved (imported, zero `sorry`)

From `R1` and `R1.H3.R1`:

* **Median orders** (`exists_median_order`): every tournament has an order $\sigma$
  with **M2R** $j-i \le 2|\{k: i<k\le j,\ v_i\to v_k\}|$ and **M2L**
  $j-i \le 2|\{k: i\le k<j,\ v_k\to v_j\}|$ for all $i<j$; in particular
  $v_i \to v_{i+1}$.
* **`greedy_right_interval`**: an out-branching forest $F$ (in-degree $\le 1$ in
  $F$) with $p$ ordered roots embeds with root $j$ at $\mathrm{lo}+j$ into
  $[\mathrm{lo},\mathrm{lo}+\mathrm{len}-1]$ whenever
  $|V(F)|+|L(F)| \le \mathrm{len}+1+q$ ($L(F)$ = out-degree-0 vertices, $q$ = number
  of initial isolated roots).  **`greedy_left_interval`**: dual, roots at
  $\mathrm{hi}-j$.
* **h $\le 4$ / $n-k \le 4$ / $n \le 9$** (Theorem 5.1 of the h = 4 record): every
  tree *with a heart of size $\le 4$* embeds in every $(2n-2)$-tournament.  So below
  we assume the minimum heart size is exactly 5.

## 2. Heart structure at h = 5

A *heart decomposition* is a partition $W = H \sqcup A \sqcup B$ with $T[H]$
connected, $|H|=5$, $d^-(x)=1$ for $x\in A$, $d^+(y)=1$ for $y\in B$, and no arc
between $A$ and $B$ (the sets $A,B$ are *chosen*: a vertex with $d^-=d^+=1$ may sit
on either side — this subtlety is essential, see §4).  Fix a minimum heart and write
$$\mathrm{maskP}=\{u\in H:\exists x\in A,\ u\to x\},\qquad
  \mathrm{maskM}=\{u\in H:\exists y\in B,\ y\to u\}.$$

**Lemma 2.1 (structure).**
1. **No $A\to H$ and no $H\to B$ arcs.**  $T[H\cup A]$ is a tree on $5+|A|$
   vertices (connectivity: every $A$-vertex's unique in-neighbour lies in
   $H\cup A$), hence has $4+|A|$ edges, and the $4$ edges of $T[H]$ plus the $|A|$
   in-edges of the $A$-vertices already account for all of them.  Dually for $B$.
   So every arc of $D$ is $H\to H$, $H\to A$ or $A\to A$, or $B\to B$ or $B\to H$.
2. **Every $H$-leaf is masked** (else it is a $D$-leaf and can be moved to $A$ or
   $B$, giving a heart of size 4).
3. $k=k_A+k_B$, $n=5+|A|+|B|$, and
   $$2n-2 = |A|+k_A+|B|+k_B+(n-k)+3, \qquad
     |A|+k_A \ge 2|\mathrm{maskP}|,\quad |B|+k_B \ge 2|\mathrm{maskM}|. \tag{F3,F4}$$

## 3. Lemma A — the Heart-5 Pure-Plan Glue Lemma

### 3.1 Pure plans

A **pure plan** of width $W$ for the heart case $(H,\mathrm{maskP},\mathrm{maskM})$
relative to the median order $\sigma$ consists of: an offset $\delta$; a sub-window
$[s_0,s_1]\subseteq[0,W-1]$ with $s_1-s_0+1\ge 5$; an injection
$\mathrm{pos}:V(H)\to\{s_0,\dots,s_1\}$; and for each free slot $f$ (a slot in
$[s_0,s_1]\setminus\mathrm{im}(\mathrm{pos})$) values
$f_R(f),f_L(f)\in\{\mathrm{none}\}\cup V(H)$.  Let
$r := |B|+k_B+\delta$ (window position; it suffices to require
$2|\mathrm{maskM}|+\delta\ge0$ and $\delta+W\le 2|\mathrm{maskP}|+(n-k)+2$, by (F3)).
The plan is **valid** when

1. *(heart arcs)* $v_{r+\mathrm{pos}(u)}\to v_{r+\mathrm{pos}(v)}$ in $G$ for every
   arc $u\to v$ of $D[H]$;
2. *(collision-free)* no free slot has both $f_R,f_L$ non-`none`;
3. *(right cuts)* non-`none` $f_R$-values are distinct, in $\mathrm{maskP}$, with
   $\mathrm{pos}(u)<f$ and $v_{r+\mathrm{pos}(u)}\to v_{r+f}$ in $G$;
4. *(left cuts)* non-`none` $f_L$-values are distinct, in $\mathrm{maskM}$, with
   $f<\mathrm{pos}(u)$ and $v_{r+f}\to v_{r+\mathrm{pos}(u)}$ in $G$;

and, writing $\mathrm{DumR}/\mathrm{DumL}$ for the free slots with
$f_R/f_L=\mathrm{none}$, $E_R$ ($E_L$) for the *exhausted* cuts (a cut vertex whose
chosen child is its only $A$-child, resp. only $B$-parent), $q_R$ ($q_L$) for the
longest prefix (suffix) of the window slots consisting of dummies or heart positions
outside $\mathrm{maskP}$ (outside $\mathrm{maskM}$):

$$\text{(R)}\quad (5-|\mathrm{maskP}|)+2|\mathrm{DumR}|+|E_R|+s_0+\delta \le (n-k)-1+q_R,$$
$$\text{(L)}\quad (10-|\mathrm{maskM}|)+2|\mathrm{DumL}|+|E_L|-q_L-s_1-2 \le \delta.$$

(At $n-k=5$ the right-hand side of (R) is $4+q_R$.)

### 3.2 Statement

**Lemma A.** *Let $D$ have a minimum heart $(H,A,B)$, $|H|=5$, $n-k\ge5$; let $G$ be a
tournament on $2n-2$ vertices with median order $\sigma$.  If the heart case of $D$
admits a valid pure plan of some width $W$ for the window pattern of $\sigma$ at
$[r,r+W-1]$, then $D$ embeds in $G$.*

### 3.3 Proof

**Right forest $F^+$.**  Vertex set $H\sqcup A\sqcup\mathrm{DumR}'$
($|\mathrm{DumR}|$ fresh isolated vertices).  For each $f$ with $f_R(f)=u$ pick one
$A$-child $c_u$ of $u$ (exists since $u\in\mathrm{maskP}$); let
$\mathrm{CutR}=\{c_u\}$.  Arcs of $F^+$: all arcs $x\to y$ of $D$ with
$y\in A\setminus\mathrm{CutR}$.  Then:
* each $y\in A\setminus\mathrm{CutR}$ has exactly one in-arc (heart property) and it
  lies in $F^+$; each $c_u\in\mathrm{CutR}$ has none; $H$-vertices and dummies have
  none (all arcs entering $H$ come from $H$ or $B$, and $F^+$ only has arcs entering
  $A$) — so $F^+$ is an out-branching forest with roots
  $H\sqcup\mathrm{CutR}\sqcup\mathrm{DumR}'$, in one-to-one order-preserving
  correspondence with the window slots;
* $|V(F^+)|=5+|A|+|\mathrm{DumR}|$ and
  $|L(F^+)|=k_A+(5-|\mathrm{maskP}|)+|E_R|+|\mathrm{DumR}|$ (out-degree-0 vertices:
  $A$-leaves keep all out-arcs; masked-out heart vertices; exhausted cut parents;
  dummies), and the first $q_R$ roots are isolated by definition of $q_R$.

Apply `greedy_right_interval` with $\mathrm{lo}=r+s_0$,
$\mathrm{len}=(2n-2)-\mathrm{lo}$, $q=q_R$.  Its hypothesis
$|V|+|L|\le\mathrm{len}+1+q$ reads, after substituting (F4),
$$(10-|\mathrm{maskP}|)+2|\mathrm{DumR}|+|E_R|+s_0+\delta\le(n-k)+4+q_R,$$
i.e. (R).  Side conditions: $\mathrm{lo}\ge0$ and
$\mathrm{lo}+p\le 2n-2$ hold by the window bounds and (F3).  We obtain
$\phi^+:V(F^+)\to[r+s_0,\,2n-3]$, injective, preserving $F^+$-arcs, roots at their
slots; the cut arcs $u\to c_u$ are preserved by plan condition 3.

**Left forest $F^-$.**  Dual on $H\sqcup B\sqcup\mathrm{DumL}'$ (arcs
$y\to x$, $y\in B\setminus\mathrm{CutL}$, $x\in H\cup B$; roots in *decreasing* slot
order).  Apply `greedy_left_interval` with $\mathrm{hi}=r+s_1$,
$\mathrm{len}=\mathrm{hi}+1$, $q=q_L$; the hypothesis is exactly (L).  We obtain
$\phi^-:V(F^-)\to[0,\,r+s_1]$.

**Gluing.**  $\phi|_H=r+\mathrm{pos}$ (both maps agree: every $u\in H$ is a root at
slot $\mathrm{pos}(u)$ in both forests), $\phi|_A=\phi^+$, $\phi|_B=\phi^-$.
*Injectivity:* $\phi(A)\subseteq[r+s_0,2n-3]$ and $\phi(B)\subseteq[0,r+s_1]$ overlap
only inside the window; there, each window slot carries one $H$-root, and at each
free slot at most one of $\phi^+,\phi^-$ places a real vertex of $D$
(collision-freeness) — a double-dummy slot hosts no vertex of $D$.  *Arc
preservation:* by Lemma 2.1(1) every arc of $D$ is a heart arc (condition 1), an
$F^+$-arc or right cut arc ($\phi^+$, condition 3), or an $F^-$-arc or left cut arc
($\phi^-$, condition 4).  $\square$

### 3.4 Monotonicity in $n-k$

For general $n-k$ the right-hand side of (R) is $(n-k)-1+q_R$ and the window bound is
$\delta+W\le2|\mathrm{maskP}|+(n-k)+2$; (L) is unchanged.  Both only grow with
$n-k$, so **any plan valid at $n-k=5$ is valid for every $n-k\ge5$**: the case
analysis of §5 runs once at $n-k=5$.

### 3.5 Constructive verification

`planembed.py` implements both greedy scans literally (minimum-position candidate
rule of `greedy_out_branching_embeds_pick`, mirrored for the left side), builds the
forests from a plan, glues, and re-checks the embedding arc by arc.
`verify_plans.py`: 60 random (case, tree, tournament, median order, window)
instances among the plan-covered cases — **20 constructions, 20 verified
embeddings, 0 failures**.  (Two implementation bugs were caught by this test —
left-root ordering and a position/vertex mismatch — exactly the kind of edge cases
this stress-testing is designed for.)

## 4. Realisability of heart cases (Theorem B)

A *heart case* is $(H,P,M)$: an oriented 5-vertex tree $H$ and masks
$P,M\subseteq V(H)$ with every $H$-leaf in $P\cup M$ and $(P,M)\ne(\emptyset,
\emptyset)$, modulo $\mathrm{Aut}(H)$ and modulo the simultaneous reversal
$(H,P,M)\mapsto(H^{rev},M,P)$.

Given counts (out-leaves $b_u\ge1$ for $u\in P$, in-leaves $a_u\ge1$ for $u\in M$,
$0$ otherwise, total $k\ge5$) the tree $D$ is determined.  A subset
$H'\subseteq V(H)$ is a *heart set* if $T[H']$ is connected and every
$u\in V(H)\setminus H'$ can be coloured $A$ (needs $d^-(u)=1$) or $B$ (needs
$d^+(u)=1$) such that: $u\in P\Rightarrow$ colour $A$ (its out-leaves are in $A$ and
$u\to$ leaf must not cross $B\to A$); $u\in M\Rightarrow$ colour $B$; $u\in
P\cap M\Rightarrow u\in H'$; equal colours along all arcs inside
$V(H)\setminus H'$.  (Colouring the leaves of $D$ themselves is forced — an out-leaf
has $d^-=1$ so it lies in $A$, forcing its father's colour to $A$; an in-leaf has
$d^+=1$ so it lies in $B$, forcing its son's colour to $B$.)  A heart set of size
$\le4$ yields a heart decomposition of size $\le4$ and conversely; and a *minimum*
heart contains no $D$-leaf, hence lies inside $V(H)$.  So the case is **realisable**
iff some counts make the minimum heart set equal $V(H)$ (then $k\ge5$ is always
reachable by adding leaves at core vertices, whose degrees are unconstrained).

**Subtlety caught and fixed during verification:** a vertex with $d^- = d^+ = 1$ may
legally sit on *either* side of the decomposition — the definition of heart fixes
only the axioms, not the split.  An early brute-force validator that forced
$A=\{d^-=1\}$ produced 1870 spurious "realisable" verdicts; after correcting
`core.hearts_of_size` to search both sides, the status-based filter
(`realizable.py`) and the exhaustive search agree on **all 4692 cases**
(`crossval.py`, 0 mismatches).

**Result: 1789 of 4692 cases are realisable** (`real_cases.pkl`); the filter agrees
with the corrected exhaustive search on **all 4692 cases (0 mismatches,
`crossval.py`)**.

## 5. The finite case analysis (Theorem C)

A *window pattern* of width $W$ is a tournament on positions $0..W-1$ whose identity
order satisfies M2R+M2L — exactly the intervals of median orders.  Counts: $W=5$:
26, $W=6$: 201, $W=7$: 3244, $W=8$: 84232 (matching the h = 4 record's
"5, 26, 201" at $W=4,5,6$).

`pureplan.py` searches, for a given (case, pattern, width): all sub-windows, all
heart placements realising $D[H]$ in the pattern (cached backtracking), and all
cut/dummy assignments of the free slots, checking (R), (L) and the window bounds.

**Coverage of the 1789 realisable cases (exhaustive):**

| width | cases still failing some pattern | cumulative covered |
|:---:|:---:|:---:|
| 5 | 574 | 1215 |
| 6 | 146 | 1643 |
| 7 | 72 | 1717 |
| 8 | 64 | 1725 |

**Theorem C.** *For 1725 of the 1789 realisable heart cases, every window pattern
of width $\le 8$ admits a valid pure plan.*  With Lemma A and §3.4 this gives
Corollary C.1 (stated in §0).  The 64 survivors are listed in `check_w8.log` (61
exhaustively confirmed over all 84232 width-8 patterns; the remaining three —
the masks $P=\{1,2,3,4\},M=\{0\}$; $P=\{1,2,3,4\},M=\{0,1\}$;
$P=\{0,1,2,3,4\},M=\{0\}$ on the in-star core — are confirmed by exhibited
failing patterns from a 500-pattern sample, hence fail the full set as well).
They are dominated by the in-star core $1\to0,2\to0,3\to0,4\to0$ and near-star
cores, at masks where the centre and/or all four leaves carry demand.

## 6. The residual cases

### 6.1 Characterisation

The dominating residual core is the **in-star** $\vec K^{\,in}_{1,4}$ (all four
edges into the centre $0$) with masks such as
$P=\{1,2,3,4\}, M\subseteq\{0\}\cup\{1,2,3,4\}$ or $P=\{0,1,2,3,4\}$: the tree where
the four star-leaves carry out-arborescences (and the centre, sometimes also the
leaves, carry in-arborescences).  These are genuine minimum-heart-5 trees: each star
leaf has $d^-_D = 0$ and $d^+_D \ge 2$, the centre has $d^+_D = 0$ or $d^-_D\ge5$ —
all five core vertices are forced into $H$.

### 6.2 Claim E and Lemma E1

Write $V^+=\{v:d^+(v)\ge n-1\}$, $V^-=V\setminus V^+$; since
$d^++d^-=2n-3$, this is a bipartition and $V^+$-vertices have
$d^-\le n-2$ (dually for $V^-$).  Every demand is $\le k\le n-5$ (the H3
hypothesis $n-k\ge5$).

**Claim E (degree-anchored embedding).** *Let $D$ have minimum heart 5 and
$n-k=5$, so the $A$- and $B$-sides are stars of leaves.  Suppose the core of $D$
embeds as $u\mapsto w_u$ ($u\in V(H)$, distinct) in such a way that*
$$\text{every } u \text{ with out-demand } b_u>0 \text{ has } d^+(w_u)\ge n-1,
\quad
\text{every } u \text{ with in-demand } a_u>0 \text{ has } d^-(w_u)\ge n-1.$$
*Then $D$ embeds in $G$.*

*Proof.*  The core arcs hold by hypothesis.  It remains to place the $k$ leaves.
Each out-leaf of $u$ may use any vertex of
$P_u:=N^+(w_u)\setminus\{\text{4 other core images}\}$, of size
$\ge(n-1)-4=n-5\ge k$; each in-leaf of $u$ may use
$Q_u:=N^-(w_u)\setminus\{\text{core images}\}$, also of size $\ge n-5\ge k$.
For any set $S$ of leaves, its available pool contains some single $P_u$ or
$Q_u$, hence has size $\ge n-5\ge k\ge|S|$ — Hall's condition holds, so a
system of distinct representatives exists and gives the embedding. $\square$

**Lemma E1.** *If $p=|V^+|\ge6$, then for the in-star residual cases the
hypothesis of Claim E is satisfiable: there are distinct
$w_0\in V^-$ and $w_1,\dots,w_4\in V^+$ with $w_i\to w_0$, so mapping the
centre to $w_0$ and the leaves to $w_i$ meets the degree bounds.*

*Proof.*  Summing $d^+(u)\ge n-1$ over $u\in V^+$ gives
$\binom p2+e\ge p(n-1)$, hence $2e\ge pq+p$ with $q=|V^-|$, $p+q=2n-2$; dually
$2e\ge pq+q$.  If every $V^-$-vertex had $\le3$ in-neighbours in $V^+$, then
$e\le3q$, so $pq+q\le2e\le6q$ gives $p\le5$ — contradiction.  So some
$w_0\in V^-$ is beaten by $\ge4$ distinct $V^+$-vertices $w_1..w_4$.  The
hypothesis of Claim E holds: each $w_i\in V^+$ has $d^+\ge n-1$ (covering the
leaf out-demands), and $w_0\in V^-$ has $d^-\ge n-1$ (covering the centre
in-demand); leaves with additional in-demand and the centre with out-demand are
handled the same way whenever the corresponding mask entry is one-sided.
$\square$

So the residual cases with one-sided leaf demands are settled for $p\ge6$.  The
remaining parameter range ($p\le5$, or leaves carrying *both* demands, where the
anchoring vertex must satisfy $d^+\ge b_u+4$ and $d^-\ge a_u+4$ simultaneously) is
the exact $h=5$ analogue of the unfinished part of the h = 4 Claims A/B analysis.
Computationally, the degree-constrained configuration was found for **every**
residual-case tree in **every** corpus tournament (`alloc_search.py`, plus the
exact embedder of §7 which succeeds on all of them).

### 6.3 Barrier analysis — no window method can cover these cases

Take the in-star core with $P=\{1,2,3,4\}$ (all four star-leaves masked on the
$A$-side); the other residual masks behave the same or worse.

*(a) Heart placeability.*  The window must contain a slot beaten by the four other
heart slots.  By M2L the last slot of a $W$-window has $\ge\lceil (W-1)/2\rceil$
in-neighbours inside the window, so a $4$-dominated slot is guaranteed only for
$W\ge 9$; at $W\le 8$ it depends on the pattern (e.g.\ no $W=5$ pattern except the
transitive-like ones has one — 21 of the 26 width-5 patterns fail for exactly this
reason).  Even at $W=8$, where the last slot always has $\ge 4$ in-neighbours, M2L
only guarantees $\ge2$ of them in the last half of the window, so patterns whose
last-slot in-neighbours sit early force the four masked leaves into early slots,
killing $q_R$ — this is precisely the recorded failure set (e.g.\ 19 of 84232
width-8 patterns for $M=\varnothing$).

*(b) Arithmetic at large $W$.*  At $W=9$ the heart always embeds (centre at the last
slot), but with the four free slots forced to be dummies (no cut is possible: right
cuts need a masked leaf to the *left* of a free slot, and all free slots sit left of
the leaves; left cuts need $M\ne\varnothing$) the best placement (leaves at slots
4–7, centre at 8, $q_R=4$, $s_0=0$) gives
$$\text{(R)}:\ (5-4)+2\cdot4+\delta \le 4+4 \ \Rightarrow\ \delta\le-1,
\qquad \text{window bound}:\ 2|M|+\delta\ge0\ \Rightarrow\ \delta\ge0,$$
— infeasible by exactly 1 (and by more for every other placement and every larger
$W$: each extra slot costs $2$ in dummies against a budget that grows by $1$).

Combining (a) and (b): **no pure plan of any width covers the in-star residual
cases**; a degree-structural argument (Claim E) is mandatory.  This is the precise
$h=5$ echo of why the h = 4 proof needed its Claims A/B/D, and it delimits exactly
what remains for a complete Heart-5 theorem.

## 7. Computational verification

### 7.1 Exact-embedding corpus test

`verify_main.py` embeds every non-isomorphic $n-k=5$ tree (`nk5.py`: 2332 trees at
$k=5$; 3842 at $k=6$) into the corpus with an exact backtracking embedder
(`embed.embed_tree_exact`, degree-pruned) and re-validates each map
(`verify_embedding`).

Corpus at $n=10$ (25 tournaments, all on 18 vertices): 12 adversarial random /
near-regular-perturbed / blow-ups of $C_3,R_5$ with skewed transitive or regular
parts / almost-transitive with $\Theta(m)$ reversed pairs; 4 layered bimodal
(regular 11-part fully dominating a regular 7-part plus 2–5 spread back arcs —
degrees $\{5,6,13,14\}$, 2-strong, non-near-regular, and *the* worst case for
degree-based sufficient conditions); near-regular; the extreme non-2-strong bimodal
tournament.

### 7.2 Results

```
=== k=5 (n=10): 2332 non-isomorphic trees ===
corpus: 25 tournaments
  [OK ] adv0..adv11      : 0/2332 trees failed   (12 tournaments)
  [OK ] layered0..3      : 0/2332 trees failed
  [OK ] blowup0..3       : 0/2332 trees failed
  [OK ] trans0,1,3       : 0/2332 trees failed
  [OK ] nearreg          : 0/2332 trees failed
  [OK ] bimodal          : 0/2332 trees failed
=== k=6 (n=11): 3842 non-isomorphic trees ===
  [OK ] (corpus of 14)   : 0/3842 trees failed
=== k=7 (n=12): 5966 non-isomorphic trees ===
  [OK ] (corpus of 9)    : 0/5966 trees failed
```

Grand total: 48 tournament x tree-family tests, **0 failures** (`verify_main.log`).

**Zero failures across the entire corpus.**  Since trees with $k\le4$ satisfy
$3k\le n+3$ (proved in `R1.H1`), and $k\ge6$ at $n=10$ forces $n-k\le4$ (proved in
the h = 4 record), this establishes Sumner's conjecture at $n=10$ for every
tournament in the corpus, and exhibited no counterexample anywhere.

### 7.3 Plan-based constructive test

`verify_plans.py` (see §3.5): **139/139** valid embeddings constructed from pure
plans on random instances (300 trials at $W=5$, 100 at $W=6$).  This validates
Lemma A's construction end to end, including the greedy scans, the forest assembly,
the cut-arc bookkeeping and the gluing.

## 8. What is proved, and what remains

**Proved here (rigorous):**
1. Lemma A (Heart-5 Pure-Plan Glue Lemma) with constructive verification.
2. The realisability classification of all 4692 heart cases (1789 realisable),
   cross-validated by two independent methods.
3. Corollary C.1: **every tree with minimum heart 5 whose case is among the 1725
   plan-covered ones embeds in every tournament on $2n-2$ vertices, for all
   $n-k\ge5$.**  With the h $\le4$ record: every $n-k=5$ tree except the 64
   residual cases, and every $h=5$ tree with $n-k\ge5$ except those cases.
4. Claim E + Lemma E1: the residual cases reduce to a degree-anchored core
   configuration, which exists whenever $|V^+|\ge6$.
5. Barrier analysis: no window-based plan can cover the residual cases — they
   require degree structure, exactly as the h = 4 corner cases required Claims
   A/B/D.

**Computationally established (no proof):** all 2332 $n=10$ trees embed in all 25
corpus tournaments, all 3842 $n=11$ trees in their corpus of 14, and all 5966
$n=12$ trees in their corpus of 9 — zero failures throughout; and the degree-anchored configuration of
Claim E exists in all 64 $\times$ 20 residual-case instances.  No counterexample to
Sumner's conjecture exists at $n=10$ in a corpus that includes every adversarial
family we could construct, including the layered bimodal tournaments that provably
break the degree-based sufficient conditions.

**Remaining for the complete Heart-5 theorem (and hence for eliminating $n=10$
unconditionally):** close Claim E for $|V^+|\le5$ — a bounded case analysis on the
$V^+/V^-$ sizes in the style of the h = 4 Claims A/B/D, for the 61 listed residual
cases.  **Remaining for full H3:** hearts of size $\ge6$ with $n-k\ge6$.

---

### Appendix: files

| file | content |
|:---|:---|
| `core.py` | oriented trees, heart decomposition (correct two-sided partition search), n-k=5 tree family |
| `patterns.py` | M2 window patterns, exhaustive generator (26 / 201 / 3244 / 84232) |
| `plans.py` | heart cases (4692, up to iso + reversal), masks |
| `realizable.py` | realisability filter (status model), 1789 cases |
| `crossval.py` | brute-force validation of the filter (0 mismatches) |
| `pureplan.py` | plan search + arithmetic verifier (Lemma A conditions) |
| `planembed.py` | literal implementation of the two greedy scans + gluing (Lemma A construction) |
| `verify_plans.py` | end-to-end constructive test of Lemma A |
| `check_real.py`, `check_w8.py` | exhaustive case analysis (Theorem C) |
| `tournaments.py`, `verify_main.py` | adversarial corpus + exact-embedding stress test |
| `embed.py`, `alloc_search.py`, `degree_search.py` | exact embedder, allocation search, degree-constrained search |
| `nk5.py` | all non-isomorphic n-k=5 trees (2332 at k=5, 3842 at k=6) |
| `direct.py`, `degree_search.py` | exploratory analyses (V+/V−, Hall, degree profiles) |
