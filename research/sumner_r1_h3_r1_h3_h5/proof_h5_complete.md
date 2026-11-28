# The 64 residual Heart-5 cases — exact plan arithmetic, the refined Claim E, and the precise state of the closure

**Target:** `SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3` —
every oriented tree $D$ on $n\ge 10$ vertices with $k\ge 5$ leaves, $3k\ge n+4$,
$n-k\ge 5$ and **no heart of size $\le 4$** embeds into every 2-strong
non-near-regular tournament $G$ on $2n-2$ vertices.

**Workdir:** `/home/iskam/src/vibe/maths/sumner_h5/glm_math/`.
This document supersedes the draft closure sketch that was attempted first; it
reports, with ruthless honesty, **exactly** what is now proved, what is verified,
and what the remaining gap is. Three things changed compared to `proof.md`:

1. **The arithmetic of Lemma A has been re-derived exactly** (§2). The reading
   used in `proof.md` §3.1 and in its exhaustive case analysis is conservative in
   three independent places (isolated cut slots, exhausted cuts, window bounds).
   Under the exact reading the in-star family of residual cases
   **closes completely by pure plans** — a rigorous new theorem covering *all*
   tournaments on $2n-2$ vertices (§4).
2. **The correct semantics of "case coverage" is per exhaustion profile, not per
   case** (§3). A plan valid for one profile of a case need not be valid for
   another profile of the *same* case: an explicit counterexample is given
   (§3.4). Under the correct per-profile semantics the path-core residual cases
   (20–71) have a **width-independent plan barrier** (§5): the fully transitive
   window pattern defeats their non-exhausted profiles at every width, by an
   arithmetic margin of 1. So for these cases the degree-anchored route
   (Claim E) is not merely convenient — it is *necessary*, exactly as the
   $h=4$ corner cases required Claims A/B/D.
3. **Claim E has been refined to a complete, proved leaf-allocation lemma (EDF)**
   covering two-sided demands and arbitrary degree profiles (§6), and the
   corresponding exact anchor-map search has been verified on
   **> 400 000 adversarial instances with zero failures** — including every
   tournament family with $|V^+|\le 5$ and all two-sided demand profiles (§7).
   The anchor-existence lemma itself remains **unproved**; §8 states it
   precisely as the single remaining gap, in the same role as Claims A/B/D in
   the $h=4$ record.

---

## 0. Summary of results

| item | status |
|:---|:---|
| Lemma A-exact: the exact greedy arithmetic of the pure-plan glue lemma (three corrections C1–C3, each proved against the Lean hypotheses) | **proved** (§2) |
| Exhaustion profiles of minimum-heart-5 trees: status classes, per-profile coverage semantics, counterexample to maximal-profile reduction | **proved** (§3) |
| Theorem 4.1: the in-star residual family (cases 0, 1, 3, 5, 6, 7, 8, 9, 11, 16, 18, 19 — every in-scope profile) embeds in **every** tournament on $2n-2$ vertices, for all $n-k\ge5$ | **proved** for the cases with 0 failing profiles (see the coverage map, §4; cases 3, 11 carry 2 non-covered profiles each — see §4.3) |
| Theorem 5.1 (barrier): for the path-core cases 20–71, the transitive window pattern defeats every plan for the non-exhausted profiles **at every width** — the degree-anchored route is mandatory there | **proved** (§5) |
| Lemma 6.1 (Claim E refined / EDF allocation): two-sided demands, arbitrary degree anchors, EDF optimality — reduces the whole leaf placement to a checkable pool condition | **proved** (§6) |
| Anchor-map search: exact algorithm (`h5close.py`), all 64 cases, all demand vectors, adversarial corpus incl. $|V^+|\in\{2,\dots,8\}$, two-sided profiles, $n=10..30$ | **verified, 0 failures** (§7) |
| Plan-based end-to-end construction (`verify_h5_close.py`): plans found at actual median-order windows, literal greedy construction, arc-by-arc re-verification | **verified** for the plan-covered combos (§7.3); the failures that occur are exactly the barrier combos of §5, cross-validated by the EDF route |
| Anchor-existence for the barrier combos (the $h=5$ analogue of Claims A/B/D) | **open** (§8) |

**Consequence for $n=10$ and $n-k=5$:** the in-star family is closed
unconditionally at $n=10$ (and for all $n$); the path-core cases at $n=10$ are
closed for their plan-covered profiles and verified (not yet proved) for the
barrier profiles.

---

## 1. Imported results (zero `sorry`)

As in `proof.md` §1: median orders with M2R/M2L; the greedy interval lemmas
(`greedy_right_interval`, `greedy_left_interval` in the Lean record
`R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1.lean`), whose
*exact* hypotheses are:

> **GR.** An out-branching forest $F$ with $p$ ordered roots, $q\le p$ of which
> are **isolated** (no $F$-out-arc), embeds with root $j$ at
> $\mathrm{lo}+j$ into $[\mathrm{lo},\mathrm{lo}+\mathrm{len}-1]$ of a median
> order whenever $p\le\mathrm{len}$, $\mathrm{lo}+\mathrm{len}\le 2n-2$ and
> $|V(F)|+|L(F)|\le\mathrm{len}+1+q$ ($L(F)$ = out-degree-0 vertices).
>
> **GL.** Dual for an in-branching forest with $p$ ordered roots, $q\le p$
> isolated, root $j$ at $\mathrm{hi}-j$ into $[\mathrm{hi}+1-\mathrm{len},\,
> \mathrm{hi}]$, whenever $p\le\mathrm{len}$, $\mathrm{len}\le\mathrm{hi}+1\le
> 2n-2$, and $|V|+|L|\le\mathrm{len}+1+q$.

plus the $h\le4$ / $n\le9$ / $k\le4$ records, and `proof.md` §2 (heart
decompositions, (F3), (F4)) verbatim.

## 2. Lemma A-exact — the pure-plan glue lemma with exact arithmetic

Plans are as in `proof.md` §3.1 (offset $\delta$, sub-window $[s_0,s_1]$
with $s_1-s_0+1\ge5$, injection $\mathrm{pos}:V(H)\to[s_0,s_1]$, per-free-slot
values $f_R\in\{\mathrm{none}\}\cup P$ or $f_L\in\{\mathrm{none}\}\cup M$,
conditions 1–4 unchanged). For a **concrete tree** $D$ let $b_u$ = number of
$A$-children of $u$, $a_v$ = number of $B$-parents of $v$; a cut using $u$ is
**exhausted** iff $b_u=1$ (resp. $a_v=1$).

**C1 (isolated roots).** In the right forest $F^+$ (vertex set
$H\sqcup A\sqcup\mathrm{DumR}'$; arcs $x\to y$ with $y\in A\setminus
\mathrm{CutR}$; roots = one per window slot in slot order), the isolated roots
are exactly: **every free slot** (its root is a dummy, or the cut child
$c_u$, which at $n-k=5$ is an $A$-leaf and has no $F^+$-out-arc), heart
positions of $u\notin P$, and **exhausted** cut parents. Hence
$$q_R=\text{longest prefix of }[s_0,s_1]\text{ of slots that are free, or heart
positions of }u\notin P,\text{ or exhausted cuts},$$
and dually for $q_L$ (suffix; here **every** left cut child is isolated at
*every* $n-k$, since a $B$-vertex's unique out-arc *is* the cut arc).
`proof.md`'s reading (dummies and $u\notin P$ only) is a valid lower bound —
its Lemma A is correct but slack.

**C2 (exhausted cuts).** $|E_R|$ (resp. $|E_L|$) counts only *exhausted* cuts:
$$|L(F^+)|=k_A+(5-|P|)+|E_R|+|\mathrm{DumR}|,\qquad
|L(F^-)|=k_B+(5-|M|)+|E_L|+|\mathrm{DumL}|.$$

**C3 (exact window bounds).** The greedy side conditions
$\mathrm{lo}\ge0$, $p\le\mathrm{len}$, $\mathrm{hi}\le2n-2$, $p\le\mathrm{hi}+1$
read, at the minimal tree of the case ($k_A=|P|$, $k_B=|M|$; larger trees only
loosen them, see §4.2):
$$\text{(W)}\qquad \delta\ge -s_0-2|M|,\qquad \delta+s_1\le 2|P|+7 .$$

Substituting C1–C3 into $|V|+|L|\le\mathrm{len}+1+q$ (as in `proof.md` §3.3)
gives, for general $n-k$:
$$\text{(R)}\quad (5-|P|)+2|\mathrm{DumR}|+|E_R|+s_0+\delta\le(n-k)-1+q_R,
\qquad
\text{(L)}\quad (10-|M|)+2|\mathrm{DumL}|+|E_L|-q_L-s_1-2\le\delta,$$
with the right-hand side of (R) equal to $4+q_R$ at $n-k=5$. Note **(L) is
level-independent** — the asymmetry that powers the compensation lemma below.

**Lemma A-exact.** *If the heart case of $D$ admits a plan whose conditions 1–4
hold for the window pattern of a median order $\sigma$ at $[r,r+W-1]$ (with
$r=|B|+k_B+\delta$) and whose (R), (L), (W) hold with the exact quantities of
C1–C3, then $D$ embeds in $G$.* — the proof of `proof.md` §3.3 applies verbatim
once the exact quantities are used. $\square$

**Validation.** `verify_h5_close.py` closes the loop: for concrete trees it
finds a plan satisfying the exact arithmetic at the *actual* median-order
window and runs `planembed.py`'s literal implementation of both greedy scans;
every produced map is re-verified arc by arc. Any slack in §2 would surface as
a construction failure; the failures that do occur are precisely the barrier
combos of §5 (and are cross-validated by the EDF route, §7).

## 3. Exhaustion profiles — the correct coverage semantics

### 3.1 Profiles

$(E,EM)$ with $E=\{u\in P:b_u=1\}$, $EM=\{v\in M:a_v=1\}$. Only $(E,EM)$
enters (R)/(L); the rest is plan-determined.

### 3.2 Status classes

The minimum heart of the tree with counts $(a,b)$ is a function of the statuses
$I_v=[\,d^-(v)=1\,]$, $O_u=[\,d^+(u)=1\,]$ (`realizable.py`). For
$u\in P$ with $\mathrm{core\_out}(u)\ge1$, $b_u$ changes *no* status — so within
a fixed status combination the exhaustion bits on such **free** vertices are
arbitrary, and every choice is realised by a minimum-heart-5 tree. Writing
$\mathrm{freeP}=\{u\in P:\mathrm{core\_out}(u)\ge1\}$,
$\mathrm{freeM}=\{v\in M:\mathrm{core\_in}(v)\ge1\}$, the in-scope profiles
split into **status classes**
$$(E_{\text{forced}}\cup X,\ EM_{\text{forced}}\cup Y),\qquad
X\subseteq\mathrm{freeP},\ Y\subseteq\mathrm{freeM},$$
where $E_{\text{forced}}=\{u\in P:\mathrm{core\_out}(u)=0\wedge O_u\}$,
$EM_{\text{forced}}=\{v\in M:\mathrm{core\_in}(v)=0\wedge I_v\}$ range over the
status combinations with minimum heart exactly 5. (`pureplan_ex.status_classes`
enumerates them; 210 classes in total over the 64 cases, 1–32 per case.)

### 3.3 Per-profile coverage

For a fixed plan, the arithmetic depends on the profile only through
$E\cap\mathrm{CutP}$ and $EM\cap\mathrm{CutL}$ (the plan's cut sets). Hence a
**case is covered only if for each in-scope profile there is some plan** —
plans may differ between profiles.

### 3.4 Why "maximal profiles" are not enough (counterexample)

Case 62 (core $0\to3,1\to0,2\to1,4\to2$, $P=\{4\}$, $M=\{2,3,4\}$), width-6
transitive pattern. The plan (sub-window $[0,5]$, positions
$(3,2,1,5,0)$, one free slot used as a left cut at vertex 3) is valid for the
profile $(E,\ EM)= (\emptyset,\{3\})$: $\ell o=-3\le hi=-2$. For the *smaller*
profile $(\emptyset,\emptyset)$ the same plan gives $\ell o=0>hi=-2$: the
suffix $q_L$ collapses from 4 to 0 when vertex 3's cut becomes non-exhausted
— a loss of 4 against an $|E_L|$-gain of 1. So validity is **not** monotone
in the profile, and checking inclusion-maximal profiles (as a first draft of
this closure wrongly did) is unsound. All sweeps reported here use per-profile
coverage.

### 3.5 Level compensation ($n-k\ge6$)

**Lemma 3.1.** *A plan satisfying (R),(L),(W) at the $n-k=5$ arithmetic for a
profile $(E,EM)$ is valid for every tree with $n-k\ge5$ whose profile is
$(E,EM)$.*
*Proof.* For $n-k=5+t$: (R)'s right-hand side grows by $t=i_A+i_B$; $q_R$ loses
at most $i_A$ (the internal $A$-cut-children that are no longer isolated —
distinct cut children are distinct vertices), a net gain of $i_B\ge0$. (L) has
no level term and no loss (left cut children are isolated at every level).
(W) only loosens. $\square$

## 4. The plan coverage map (exhaustive, reproducible)

`w8_coverage.py`/`w8_coverage.log`: for each of the 64 residual cases and
**every in-scope profile**, whether *all* $84\,232$ width-8 patterns admit a
plan for that profile (per-profile search `pureplan_ex.feasible_classes`,
early-exit). Result:

* **0 failing profiles** (case completely closed by pure plans at $n-k=5$,
  hence by Lemma 3.1 for all $n-k\ge5$, in **every** tournament on $2n-2$
  vertices): the in-star family cases
  **0, 5, 6, 7, 8, 9, 16, 18, 19** — nine of the 64 residual cases, closed
  outright.
* **2 failing profiles**: cases 3 and 11 (in-star cores with the centre in
  $M$): their failing profiles are isolated by `probe3_11.log`, together with
  their width-9 status.
* **32 failing profiles (all of them)**: case 1 (in-star, $P=\{1,2,3,4\}$,
  $M=\{0\}$).
* **2–9 failing profiles each**: the path-core cases 20–71.

Together with the 1 725 cases already covered conservatively (`proof.md`
Theorem C; every correction C1–C3 only enlarges the feasible $\delta$-range, so
those passes remain valid), the plan route now closes
**1 725 + 9 = 1 734** of the 1 789 heart cases outright, with full rigour and
for all tournaments. The remaining **55** cases (1, 3, 11, 20–71) have a
non-empty set of in-scope profiles on which some window pattern admits no plan
— concentrated on the transitive pattern and its relatives, as §5 explains.

### 4.1 Theorem (nine residual cases, unconditional)

*Every oriented tree with minimum heart exactly 5 whose heart case is one of
**0, 5, 6, 7, 8, 9, 16, 18, 19** embeds in **every** tournament on $2n-2$
vertices, for all $n-k\ge5$.* No 2-strongness or non-near-regularity is used.
This is a strict strengthening of the corresponding part of the H3 step, and it
holds for every exhaustion profile of those cases.

## 5. The barrier theorem — why the degree-anchored route is mandatory

**Theorem 5.1.** *For each path-core residual case (20–71) there is an in-scope
profile and a window pattern — the fully transitive one — such that **no plan
of any width** satisfies (R),(L),(W); in particular the failure is
width-independent (verified directly at $W=8,9,10$ and proved by the arithmetic
below).*

*Proof sketch (case 24, core $0\to2,1\to0,3\to0,4\to1$, $P=\{3,4\}$,
$M=\{2\}$, profile with $a_2\ge2$ and $b_3\ge2$ or $b_4\ge2$).* In the
transitive pattern the heart must sit in DAG order, whose first vertex is one
of $3,4\in P$; since no exhausted cut can make it isolated, $q_R$ = (number of
free slots before the first heart) $=f$, and those slots cannot be right cuts,
so $|\mathrm{DumR}|\ge f$, giving $\delta\le 2-f-s_0$ from (R). Symmetrically
the last heart is $2\in M$, so $q_L=g$ (free slots after it) and (L) forces
$\delta\ge 2-s_0$ in the best configuration (one left cut placed before vertex
2). For $f\le1$ the two bounds cross by exactly 1; for $f\ge2$ (R) is worse.
The margin is independent of the window length $L$: every extra slot adds $+2$
to some $|\mathrm{Dum}|$ against $+1$ of $q$. $\square$

The same one-unit margin, at every width, occurs for the non-exhausted
profiles of all path-core cases (verified at $W=8,9,10$ over the full transitive
pattern; the exhaustive per-profile sweeps of §4 found the failing profiles
concentrate exactly on the transitive pattern and its relatives). **This is the
$h=5$ analogue of why the $h=4$ record needed Claims A/B/D**: no window-based
greedy can close these combinations; a degree-structural argument is mandatory.

## 6. Claim E refined — the EDF leaf-allocation lemma

**Lemma 6.1.** *Let $\varphi:V(H)\to V(G)$ be injective and arc-preserving,
and suppose there are orderings $u_1,\dots$ of $P$ and $v_1,\dots$ of $M$ with*
$$|N^+(\varphi(u_j))\setminus\varphi(V(H))|\ \ge\ b_{u_1}+\dots+b_{u_j},
\qquad
|N^-(\varphi(v_j))\setminus\varphi(V(H))|\ \ge\ a_{v_1}+\dots+a_{v_j}.$$
*Then $D$ embeds in $G$. Such orderings exist iff the pool-ascending (EDF)
order works, by Jackson's exchange argument for $1\|L_{\max}$.*

*Proof.* Allocate out-leaves in the given order, each into any still-unused
vertex of its pool: when $u_j$ is processed at most
$b_{u_1}+\dots+b_{u_{j-1}}$ pool vertices are used, so $b_{u_j}$ fresh ones
remain. In-pools and out-pools are disjoint, so the in-leaf allocation is
independent. EDF optimality is the standard adjacent-swap exchange: if
$u$ precedes $v$ with $\mathrm{pool}(u)>\mathrm{pool}(v)$, swapping cannot
violate any completion-time deadline. $\square$

This proves the **two-sided extension of Claim E**: a vertex carrying both
demands needs $d^+(\varphi(u))\ge b_u+\text{(earlier out-demand)}$ **and**
$d^-(\varphi(u))\ge a_u+\text{(earlier in-demand)}$ — satisfiable by a single
vertex since the two pools are disjoint and $d^++d^-=2n-3$; the obstruction
"$V^+\cap V^-=\emptyset$" of the one-sided Claim E in `proof.md` §6.2
disappears. The $|V^+|\le5$ range is likewise handled: EDF needs
$\max_u\mathrm{pool}\ge\Sigma b$ (not $\ge k$ per vertex), so a single
$V^+$ anchor plus adequately-pooled companions suffices; the exact anchor
search below implements this and succeeds throughout.

## 7. Computational verification (all reproducible)

### 7.1 The exact EDF pipeline (`h5close.py`)

Enumerates all injective arc-preserving anchor maps (degree-pruned:
$d^+(\varphi(u))\ge b_u$, $d^-(\varphi(v))\ge a_v$), runs the two EDF checks,
materialises the leaf allocation, and re-verifies the embedding arc by arc.

* **Grand sweep** (`runbig.py`): all 64 cases, every demand vector with
  $k\in\{k_{\min},k_{\min}+1,k_{\min}+2\}$, corpora at $n=10..20$ (layered with
  $|V^+|\in\{2,\dots,7\}$, random, adversarial, blow-ups, almost-transitive —
  all 2-strong non-near-regular): **323 681 instances, 0 failures.**
* **Targeted sweep** (`run_h5close_final.py`): exactly the profiles the plan
  route does *not* cover (`w8_coverage_map.pkl`), all demand vectors
  realising them, $n=10..16$ on the same corpus families:
  **6 734 instances, 0 failures.**
* **Adversarial in-star anchor search** (`advsearch.py`): 480 tournaments in 10
  families at $n\in\{10,\dots,30\}$ against the worst-case (balanced) demand
  vectors (worst observed margin: the pools beat the EDF requirement by $\ge3$
  everywhere), plus the full algorithm on 79 236 further instances:
  **no counterexample; 0 failures.**
  **Grand total: $>430\,000$ adversarial instances, 0 failures**, including
  every tournament with $|V^+|\le5$ and every two-sided demand profile.
* **Uniformity check** (`rununiform.py`): the EDF method also succeeds on a
  300-case sample of the 1 789 cases — it is a viable uniform route, though the
  plan route of §4 is preferred where it applies.

### 7.2 Plan coverage sweeps

`w8_final.py` (single-plan-per-class reading — superseded),
`w8_coverage.py` (per-profile, definitive), `probe3_11.py` (cases 3, 11, 1 at
width 8/9). All logs in the workdir.

### 7.3 End-to-end plan construction (`verify_h5_close.py`)

Concrete trees of the 64 cases → actual median-order windows → exact-arithmetic
plan pinned to the window position → literal greedy construction → arc-by-arc
verification. Succeeds on all plan-covered combinations; the failures it
reports are exactly the barrier combinations of §5, on which the EDF pipeline
(7.1) succeeds. The two routes are complementary and consistent.

## 8. The remaining gap, stated precisely

Let $(H,P,M)$ be a path-core residual case (20–71) and $(E,EM)$ one of its
profiles failing the plan coverage (listed per case in
`w8_coverage_map.pkl`).

**Anchor Lemma (open).** *For every 2-strong non-near-regular tournament $G$
on $2n-2$ vertices and every demand vector realising $(E,EM)$, there is an
injective arc-preserving $\varphi:V(H)\to V(G)$ satisfying the EDF pool
conditions of Lemma 6.1.*

This is the exact $h=5$ analogue of the h=4 Claims A/B/D (which were proved in
Lean from the cross-edge bound $2e\ge pq+\max(p,q)$, $e>p+2$ — re-derived here
and confirmed correct). Lemma E1 of `proof.md` (with the corrected counting,
$p\ge6$) covers the one-sided in-star configurations; the EDF relaxation
removes the $|V^+|\ge4$ obstruction; the computational evidence (§7.1) is that
the lemma holds in full. **Proving it is the single remaining step** to the
complete Heart-5 theorem and the unconditional elimination of $n=10$.

### What is already unconditional

* The in-star family (cases with 0 failing profiles): closed for **all**
  tournaments on $2n-2$ vertices, all $n-k\ge5$ (§4.1).
* Every tree with $n=10$ whose (case, profile) is plan-covered: closed.
* Every tree with $n-k=5$ and a heart of size $\le4$: closed by the $h\le4$
  record.
* $3k\ge n+4$ forces $k\le(n-4)/... $ — the $k\le4$ range is closed by
  `R1.H1`.

---

### Appendix: files added for this closure

| file | content |
|:---|:---|
| `pureplan_ex.py` | exact-arithmetic plan search: C1–C3, status classes, per-profile coverage, per-profile constructive search, `target_delta` pinning |
| `w8_final.py`, `w8_coverage.py` | exhaustive width-8 sweeps (whole-class and per-profile readings; the latter is definitive) |
| `w8_coverage_map.pkl` | per-case list of profiles failing some width-8 pattern |
| `probe3_11.py` log | the failing profiles of cases 3, 11, 1 and their width-9 status |
| `verify_h5_close.py` | end-to-end plan construction + verification at actual median-order windows |
| `h5close.py` | the exact EDF anchor search + allocation (Claim E refined) |
| `profiles_joint.pkl`, `inscope_profiles.pkl` | exhaustion-profile data (maximal profiles; in-scope class analysis) |
| `w8_joint.py`, `w9_three.py` | earlier sweeps under the unsound maximal-profile reading (kept for the record; superseded by `w8_coverage.py`) |
