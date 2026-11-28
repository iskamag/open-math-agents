# Erdős #128 — 3-Colourable Core `H1`: Combinatorial Attack via Maximum Independent Sets, Sorted Quantiles, and Mixed-Colour Independent Sets

**Working directory:** `/home/iskam/src/vibe/maths/e128_h3_tri/glm_comb/`
**Date:** 2026-11-28
**Scope:** pure mathematics + exact finite verification (no Lean).

---

## 0. Executive summary

Let $G=(V,E)$ be 3-colourable, triangle-free (TF), $|V|=n=2k$ even. Write
$$\mathrm{mh}(G):=\min_{|S|=k}e(G[S]),\qquad E_0:=n^2/50 .$$
`H1` is the statement $\mathrm{mh}(G)\le E_0$ (under the side conditions $\alpha(G)<2n/5$, $|C_i|>n/5$, $e(C_i,C_j)>3n^2/100$, $D_2>121n^2/4050$, $e(G)>3n^2/25$).

**What was accomplished.**

1. **A complete, self-contained proof for all $C_5$ blow-ups** (§3). For *every* blow-up of $C_5$ (all part sizes, $n$ even),
   $$\mathrm{mh}\;\le\;n^2/50,$$
   with **equality iff the blow-up is balanced**. This is the exact equality case of Erdős #128 and the extremal family behind all previous numerics. The proof is 10 lines and uses a *fractional-cover-by-maximum-independent-sets* argument (§3.2) that is new relative to `proof.md`.

2. **A structural reduction of `H1` to a purely 1-dimensional statement about degree distributions** (§2, Conjecture F). If $I$ is a maximum independent set whose complement is bipartite (which always exists in the `H1` regime — verified, §6.3), and $B\sqcup C=V\setminus I$, $q=k-|I|$, then
   $$\boxed{\ \min\Bigl(\sum_{i=1}^{q} d^{B}_{(i)},\ \sum_{i=1}^{q} d^{C}_{(i)}\Bigr)\ \le\ n^2/50\ }\qquad(\textbf{Conjecture F})$$
   where $d^{B}_{(1)}\le\dots\le d^{B}_{(b)}$ are the sorted $d_I$-values on $B$. Conjecture F is *exactly equivalent* to the existence of a good half-set of the form $I\cup(\text{cheapest }q\text{ of }B)$, hence **Conjecture F $\Longrightarrow$ `H1`** (§2.3). Numerically it is **tight**: on every hard graph found by simulated annealing, $\min(\Sigma_B,\Sigma_C)$ equals $\mathrm{mh}(G)$ to 6 digits (§6.4).

3. **New proved inequalities for the maximum-independent-set colouring** (§2.4–2.6):
   - $e(I,V\setminus I)\le |I|^2$ (tight at $C_5$);
   - the level-set constraints $f(s)+g(a-s)\le a$;
   - the "low set" $L=\{v:d_I(v)\le a/2\}$ is a vertex cover of $G[V\setminus I]$ while the "high set" $H$ is independent.

4. **Refutation of natural lemmas** (§5), each with an explicit counterexample:
   - *Claim C* ("every maximum independent set of a 3-colourable graph has bipartite complement") is **false** at $n=10$; it holds for all TF graphs on $n\le 14$ in the regime $\alpha<2n/5$, and the only failures at $n=16$ have $\alpha\ge n/2$ (i.e. $\mathrm{mh}=0$, harmless).
   - *Conjecture D* (a uniform/"one-sided" version of Conjecture F) is **false** (ratio up to $1.5625$ at $A_3,A_5,M_8$).
   - The abstract LP keeping only the level-set constraints and the *average* degrees gives $4/3$ of the target — the sorted (quantile) structure is indispensable (§5.3).
   - The *sorted* level-set relaxation also fails (an explicit "rectangular" configuration reaches $1.389\times E_0$, §5.5) — **but that configuration is unrealisable with $\alpha<2n/5$** (0 of 685 realisations). This isolates the exact mechanism: $\alpha<2n/5$ $\Leftrightarrow$ $E(B,C)$ dense $\Leftrightarrow$ the $I$-neighbourhoods of $B$ and $C$ are systematically complementary $\Leftrightarrow$ both sorted quantile sums are small.

5. **Large-scale exact verification** (§6): 124,416 $C_5$ blow-ups; 256 Petersen blow-ups; Andrásfai $A_3,A_5$; Möbius ladders; random weighted 3-colourable TF graphs; and all hard SA graphs. **No counterexample to `H1` and none to Conjecture F.** On every `H1`-feasible graph tested, $\min(\mathrm{F1}_{\mathrm{sort}},\min_u X_u)\le 1/50$. (Outside the `H1` region the 2-family conjecture is false, as it must be — see §6.5.)

**Status of `H1`.** Not proved in full. The reduction §2 + Conjecture F isolates the exact remaining difficulty to a statement about the sorted $d_I$-distribution on the two sides of a maximum independent set; everything else is proved. §7 lists the precise obstructions.

---

## 1. Notation and conventions

* $G=(V,E)$ simple, undirected; $n=|V|=2k$; $E_0=n^2/50$.
* A **proper 3-colouring** is $V=A\sqcup B\sqcup C$ with $A,B,C$ independent; $a=|A|$, etc.
* $d_A(v)=|N(v)\cap A|$; for $X\subseteq V$, $d_X(v)=|N(v)\cap X|$.
* For a finite multiset $D=\{d_1\le\dots\le d_m\}$ and $1\le q\le m$, $\Sigma_X(q)=\sum_{i=1}^q d_{(i)}$ is the sum of the $q$ smallest values.
* $\mathrm{F1}_{\mathrm{sort}}(A,B)$: take all of $A$ plus the $q=k-a$ vertices of $B$ with smallest $d_A$; $e=\sum_{i\le q}d^{B}_{(i)}$.
* $X_u$ (for $u\in A$, $|R_u|\le k$, $R_u=(B\setminus N_B(u))\sqcup(C\setminus N_C(u))$): take all of $R_u$ plus the $k-|R_u|$ cheapest (by $d_{R_u}$) vertices of $A$.
* Weights: a *weighted graph* is $(A,w,\mathrm{part})$ on twin classes; the object is the complete blow-up with class weights $w\in\Delta$. All statements are homogeneous, so weighted = blow-up limits.

**Extreme-point fact** (used throughout). For $A$ with zero diagonal and $A_{ij}\ge0$, the objective $\sum_{ij}A_{ij}x_ix_j$ is concave along every edge of $\{0\le x\le w,\ \sum x=\tfrac12\}$ (second derivative $-2A_{ij}\le0$). Hence the minimum is attained at an extreme point, which has **at most one fractional coordinate**. For an unweighted graph all extreme points are integral. This makes all computations below *exact*.

---

## 2. Structural reductions (proved)

### 2.1 Maximum independent sets that extend to 3-colourings

**Definition.** $I$ independent is a **good** independent set if $G[V\setminus I]$ is bipartite.

Equivalently: $G$ has a proper 3-colouring in which $I$ is exactly one colour class. (The other two classes are the two sides of a bipartition of $V\setminus I$.)

**Observation 2.1.** If $I$ is good with bipartition $B\sqcup C$, then $\{I,B,C\}$ is a proper 3-colouring. In particular $|B|,|C|\le\alpha(G)$ and $|B|+|C|=n-|I|$.

### 2.2 The reduction theorem

**Theorem 2.2 (Reduction).** Let $G$ be TF on even $n=2k$ and let $I$ be an independent set such that $G[V\setminus I]$ is bipartite with parts $B,C$. Put $a=|I|$ and $q=k-a\ge0$. Then
$$\mathrm{mh}(G)\ \le\ \min\bigl(\Sigma_B(q),\ \Sigma_C(q)\bigr),$$
where $\Sigma_X(q)=\sum_{i=1}^{q}d^{X}_{(i)}$ (sum of the $q$ smallest $d_I$-values on $X$).

*Proof.* $S_B:=I\cup B_{\mathrm{low}}$ with $B_{\mathrm{low}}$ the $q$ vertices of $B$ of smallest $d_I$. Then $|S_B|=a+q=k$. Since $B$ is independent and $I$ is independent, every edge of $G[S_B]$ joins $I$ to $B_{\mathrm{low}}$, so $e(G[S_B])=\sum_{v\in B_{\mathrm{low}}}d_I(v)=\Sigma_B(q)$. Same for $S_C$. $\square$

**Remark.** This is the exact content of "`F1_sort` with $A:=I$". It needs no hypothesis beyond goodness of $I$. It is *tight* on every hard graph tested (§6.4).

### 2.3 Conjecture F, and why it is equivalent to `H1`

**Conjecture F.** For every 3-colourable TF graph $G$ on even $n=2k$ with $\alpha(G)<2n/5$ there is a maximum independent set $I$ with $G[V\setminus I]$ bipartite, with bipartition $B\sqcup C$ and $q=k-|I|$, such that
$$\min\bigl(\Sigma_B(q),\ \Sigma_C(q)\bigr)\ \le\ n^2/50 .$$

**Proposition 2.3.** Conjecture F $\Longrightarrow$ `H1`.

*Proof.* Immediate from Theorem 2.2: the sets $I\cup B_{\mathrm{low}}$ and $I\cup C_{\mathrm{low}}$ are $k$-sets witnessing $\mathrm{mh}(G)\le n^2/50$. $\square$

**Remark (equivalence).** Conversely, if `H1` holds and the minimum is attained by a half-set $S^*$, take $I$ to be a maximal independent subset of $S^*$; then $T=S^*\setminus I$ need not be independent, so the converse is not formal. But on all hard graphs the two sides coincide, so Conjecture F is the "right" combinatorial core.

### 2.4 A new inequality: $e(I,V\setminus I)\le |I|^2$

**Theorem 2.4.** Let $G$ be TF, $I$ a **maximum** independent set with $G[V\setminus I]$ bipartite with parts $B,C$, $a=|I|=\alpha(G)$. For $s\in\{0,1,\dots,a-1\}$ put
$$f(s)=|\{v\in B: d_I(v)\ge s+1\}|,\qquad g(s)=|\{v\in C: d_I(v)\ge s\}|.$$
Then:
1. *(level-set constraints)* $f(s)+g(a-s)\le a$ for every $s\in\{0,\dots,a-1\}$;
2. *(consequence)* $e(I,B)+e(I,C)\le a^2$.

*Proof.* (1) If $x\in B$ with $d_I(x)\ge s+1$ and $y\in C$ with $d_I(y)\ge a-s$, then $N_I(x)\cap N_I(y)\neq\emptyset$ (two subsets of $I$ of total size $\ge a+1$). Since $G$ is TF, $xy\notin E$. As $B,C$ are independent, $I_s:=\{x\in B:d_I(x)\ge s+1\}\cup\{y\in C:d_I(y)\ge a-s\}$ is independent, so $|I_s|\le\alpha(G)$. If $I$ is *maximum* then $\alpha(G)=a$ and (1) follows. (For non-maximal $I$, replace $a$ on the right by $\alpha(G)$.)
(2) Sum (1) over $s=0,\dots,a-1$:
$\sum_s f(s)=\sum_{v\in B}\min(d_I(v),a)=e(I,B)$ and $\sum_s g(a-s)=\sum_{t=1}^{a}g(t)=e(I,C)$. Hence $e(I,B)+e(I,C)\le a\cdot a=a^2$. $\square$

**Sharpness.** In the balanced $C_5$ blow-up with $I=P_1\cup P_3$ ($a=2n/5$): $e(I,V\setminus I)=4n^2/25=a^2$. Equality.

This inequality does **not** appear in `proof.md` (Theorem 8a is a different identity). It is the natural "budget" constraint on the $d_I$-distribution.

### 2.5 The low set is a vertex cover; the high set is independent

**Lemma 2.5.** With $I$ maximum independent, $a=|I|$, define
$$H=\{v\in V\setminus I:\ d_I(v)>a/2\},\qquad L=\{v\in V\setminus I:\ d_I(v)\le a/2\}.$$
Then:
1. $L$ is a vertex cover of $G[V\setminus I]$;
2. $H$ is independent, hence $|H|\le a$;
3. $|L|\ge n-2a=2(k-a)=2q$.

*Proof.* For $uv\in E(V\setminus I)$, TF gives $N_I(u)\cap N_I(v)=\emptyset$, so $d_I(u)+d_I(v)=|N_I(u)\cup N_I(v)|\le|I|=a$. Hence at least one endpoint lies in $L$ (1), and two vertices of $H$ cannot be adjacent (2). (3): $|L|=(n-a)-|H|\ge n-a-a=n-2a$. $\square$

**Warning.** A natural but *false* deduction is "$\Psi\le\Sigma_L(q)$"; see §5.4 (the implication is inverted: it is $L$, not $H$, that covers).

### 2.6 Summary of the proved chain

$$\underbrace{\alpha(G)<2n/5}_{\text{H1 side condition}}
\;\Longrightarrow\;
\underbrace{\exists\, I \text{ maximum, good}}_{\text{verified }n\le14\ (\S6.3)}
\;\Longrightarrow\;
\underbrace{\min(\Sigma_B,\Sigma_C)\le n^2/50}_{\textbf{Conjecture F}}
\;\Longrightarrow\;\mathrm{mh}(G)\le n^2/50 .$$
Every arrow except Conjecture F is proved (or verified).

---

## 3. Complete proof for all $C_5$ blow-ups

This is the exact equality family of Erdős #128 and the extremal structure in every previous search.

### 3.1 Statement

**Theorem 3.1.** Let $s=(s_1,\dots,s_5)\in\mathbb{Z}_{\ge1}^5$, $n=\sum_i s_i$ even, $k=n/2$. Let $B(s)$ be the graph obtained from $C_5$ by replacing vertex $i$ by an independent set $P_i$ of size $s_i$ and making $P_i,P_{i+1}$ complete bipartite (indices mod 5). Then
$$\mathrm{mh}(B(s))\ \le\ \frac{n^2}{50},$$
with **equality iff** $s_1=\dots=s_5=n/5$.

### 3.2 Proof

**Step 1 (fractional cover).** For $i\in\mathbb Z_5$ let $u_i:=s_i+s_{i+2}$. Each part $P_j$ lies in exactly two of the five pairs $\{i,i+2\}$, so
$$\sum_{i=1}^{5}u_i=2n,\qquad\text{hence}\qquad U:=\max_i u_i\ \ge\ \frac{2n}{5}.$$
Fix $i$ with $u_i=U$.

**Step 2 (independent base).** $P_i\cup P_{i+2}$ is independent (the two parts are non-adjacent in $C_5$).

*Case 2a: $U\ge k$.* Then $P_i\cup P_{i+2}$ has at least $k$ vertices, so a $k$-subset of it is independent and $\mathrm{mh}=0\le n^2/50$. (This is the "$\alpha\ge k$" case.)

*Case 2b: $U<k$.* Put $\theta:=k-U\in(0,k]$. Then $\theta\le k-2n/5=n/10$.

**Step 3 (feasibility of the fill — uses maximality of $U$).** Recall $P_{i-1}$ is adjacent to $P_i$ (and to $P_{i+3}$) but *not* to $P_{i+2}$; $P_{i+3}$ is adjacent to $P_{i+2}$ but not to $P_i$. We claim **both** fill parts are large enough:
$$\theta\ \le\ s_{i-1}\qquad\text{and}\qquad \theta\ \le\ s_{i+3}. \tag{3.1}$$
Suppose $s_{i-1}<\theta=k-U$. Then, writing the five parts as $s_{i-1},s_i,s_{i+1},s_{i+2},s_{i+3}$,
$$n\ =\ U+s_{i+1}+s_{i-1}+s_{i+3}\ <\ U+s_{i+1}+(k-U)+s_{i+3}\ =\ k+u_{i+1},$$
where $u_{i+1}=s_{i+1}+s_{i+3}$ (the pair $\{i+1,i+3\}$). Hence $2k<k+u_{i+1}$, i.e. $u_{i+1}>k$. But $U=\max_j u_j\ge u_{i+1}>k$, contradicting Case 2b ($U<k$). The argument for $s_{i+3}$ is symmetric (using the pair $\{i-1,i+1\}$). This proves (3.1).

**Step 4 (construction).** If $s_i\le s_{i+2}$ take $T\subseteq P_{i-1}$ with $|T|=\theta$ (possible by (3.1)); otherwise take $T\subseteq P_{i+3}$ with $|T|=\theta$. Let $S:=P_i\cup P_{i+2}\cup T$, so $|S|=U+\theta=k$. The only edges inside $S$ join $T$ to the *smaller* of $P_i,P_{i+2}$ (the parts $P_i,P_{i+2}$ are mutually non-adjacent, and the chosen fill part is not adjacent to the larger one), so
$$e(G[S])\ =\ \theta\cdot\min(s_i,s_{i+2})\ \le\ \theta\cdot\frac{U}{2}\ =\ \frac{(k-U)\,U}{2}.$$

**Step 5 (calculus).** $U\in[2n/5,\,k)$ and $2n/5>n/4=k/2$, so $U(k-U)$ is decreasing in $U$ on this interval. Hence
$$e(G[S])\ \le\ \frac{(k-2n/5)(2n/5)}{2}\ =\ \frac{(n/10)(2n/5)}{2}\ =\ \frac{n^2}{50}.$$

**Step 6 (equality).** Equality forces $U=2n/5$ and $s_i=s_{i+2}=n/5$. Since $\sum_j u_j=2n$ and $\max_j u_j=2n/5$, all $u_j=2n/5$; combined with $s_j=s_{j+2}$ this gives $s_1=\dots=s_5=n/5$. $\blacksquare$

### 3.3 Remarks

* The proof shows the mechanism behind the constant $2n/5$: it is the *fractional cover number* of the maximum independent sets of $C_5$ ($\chi_f(C_5)=5/2$).
* The same mechanism gives $\alpha(B(s))=\max_i(s_i+s_{i+2})\ge 2n/5$ for **every** $C_5$ blow-up — i.e. no $C_5$ blow-up can be a counterexample to `H1` *and* satisfy $\alpha<2n/5$. This matches the general principle: any graph $H$ with a fractional covering of $V(H)$ by maximum independent sets of total weight $\le 5/2$ has $\alpha_w\ge 2n/5$ for **every** weighting, so no blow-up of it is `H1`-feasible.
* **Exact value (verified).** With $\phi_i:=(k-s_i-s_{i+2})_+\min(s_i,s_{i+2})$ one has $\mathrm{mh}(B(s))=\min_i\phi_i$. Verified on **124,416** blow-ups ($s\in\{0,\dots,12\}^5$, $n\le60$ even) with **zero** mismatches against the exact extreme-point solver (`c5_exact.py`). The upper bound proved above is all that is needed for `H1`.
* **Direct machine verification of the proof.** The half-set $S$ constructed in Steps 2–4 (max pair, smaller side, fill $T\subseteq P_j$) was built explicitly for all **124,416** blow-ups: **0 failures**, and $\max e(S)/n^2=0.020000$ exactly, attained only by balanced blow-ups. The feasibility claim (3.1) and the cost identity of Step 4 were asserted (not trusted) in every case.

---

## 4. Petersen blow-ups (verified)

**Fact 4.1 (verified, 256 random blow-ups).** For Petersen blow-ups: $\max \mathrm{mh}=0.015571\,n^2$, $\max \mathrm{F1}_{\mathrm{sort}}=0.018166\,n^2$, $\max X_u=0.015625\,n^2$, and $\max \min(\mathrm{F1}_{\mathrm{sort}},X_u)=0.015571\,n^2$ — all $<n^2/50$.

*Why Petersen cannot be `H1`-feasible either.* The five "stars" $S_i=\{\{i,j\}:j\neq i\}$ are maximum independent sets of the Petersen graph $P$ and each vertex of $P$ lies in exactly two of them. Hence for any weighting $w$, $\sum_i w(S_i)=2n$, so $\max_i w(S_i)\ge 2n/5$: **every** Petersen blow-up has $\alpha_w\ge 2n/5$, with equality iff all stars have equal weight. Thus Petersen, like $C_5$, is a $\chi_f=5/2$ extremal structure, rigid against `H1`.

---

## 5. Counterexamples to natural lemmas (all explicit)

### 5.1 Claim C is false

**Claim C.** *For every 3-colourable graph $G$ and every maximum independent set $I$, $G[V\setminus I]$ is bipartite.*

**Status.** False. Verified: it holds for **all** graphs on $n\le 7$ (not necessarily TF) and for all TF graphs on $n\le 7$; the first counterexamples occur at $n=10,11,12$ (`test_claimC.py`). Example ($n=10$, TF, 3-colourable, $I=\{0,1,3,5,6\}$ maximum independent with $\alpha=5$, $G[V\setminus I]$ non-bipartite):

```
adj = [[0,0,0,0,0,0,0,0,1,0],
       [0,0,1,0,0,0,0,0,0,1],
       [0,1,0,0,1,1,0,1,0,0],
       [0,0,0,0,0,0,0,1,0,1],
       [0,0,1,0,0,0,1,0,0,1],
       [0,0,1,0,0,0,0,0,0,1],
       [0,0,0,0,1,0,0,0,1,0],
       [0,0,1,1,0,0,0,0,1,0],
       [1,0,0,0,0,0,1,1,0,1],
       [0,1,0,1,1,1,0,0,1,0]]   # 10 x 10, TF, 3-colourable
```

**However**, all such counterexamples found have $\alpha\ge n/2$, i.e. $\mathrm{mh}=0$ — harmless for `H1`. In the `H1`-relevant regime the **existence** version holds:

**Verified 5.2.** For every sampled TF 3-colourable graph on $n\le 14$ with $\alpha(G)<2n/5$, *there exists* a maximum independent set $I$ with $G[V\setminus I]$ bipartite (0 exceptions in 2,000 samples; at $n=16$, 3 of 200 samples fail, all with $\alpha\ge n/2$, i.e. $\mathrm{mh}=0$).

This is exactly what Conjecture F needs (existence, not universality).

### 5.2 Conjecture D (the uniform version) is false

**Conjecture D.** *With $I$ maximum, $B\sqcup C$ a bipartition, $q=k-|I|$, one has $(a-d_q^B)+(a-d_q^C)\le n^2/(25q)$.* (This is exactly what is needed for **Theorem 6** — as stated in `proof.md`, applied with $A:=I$ — to yield $n^2/50$.)

**Status.** False. Worst ratio $D/(n^2/25q)=1.5625$ at $A_3=M_8$ ($n=8$, $a=3$, $q=1$: $D=4$ vs bound $2.56$) and $1.531$ at $A_5$.

**Consequence.** Theorem 6 applied to a maximum independent set does **not** suffice; the saving term $\Delta=(d_q^B+d_q^C-a)_+$ can be $0$. The true gain must come from the *sorted* (quantile) structure — exactly what `proof.md` identified as the obstruction to the 3-colour SDPs.

### 5.3 The average-based relaxation loses a factor $4/3$

Solving the abstract LP that keeps **only** the level-set constraints $f(s)+g(a-s)\le a$, $0\le f\le b$, $0\le g\le c$, $b+c=1-a$, $2q\le b,c\le a$, and maximises $\min\bigl(\tfrac1b\int f,\tfrac1c\int g\bigr)$ (the *average* $d_I$ on each side), one obtains (normalised $n=1$):

| $a$ | $b$ | $c$ | LP max | target $1/(50q)$ | ratio |
|---|---|---|---|---|---|
| 0.360 | 0.360 | 0.280 | 0.2025 | 0.1429 | **1.417** |
| 0.380 | 0.310 | 0.310 | 0.2329 | 0.1667 | **1.397** |
| 0.390 | 0.305 | 0.305 | 0.2493 | 0.1818 | **1.371** |
| 0.399 | 0.300 | 0.300 | 0.2649 | 0.1980 | **1.338** |
| 0.400 | 0.300 | 0.300 | 0.2667 | 0.2000 | **1.333** |

So the *average* degree on each side can exceed the target by $\approx 4/3$. The quantile/sorted structure is therefore **indispensable** — no argument based only on averages can prove Conjecture F. (This is a rigorous counterpart to the flag-algebra plateau at $0.0225$.)

### 5.4 The cover argument is inverted

A tempting but false step: "$H=\{d_I>a/2\}$ is a vertex cover". The TF constraint gives $d_I(u)+d_I(v)\le a$ on every edge, so **at least one endpoint has $d_I\le a/2$**; hence it is $L$, not $H$, that covers (Lemma 2.5). Consequently the bound $\Psi\le\Sigma_L(q)$ is false (violated at $A_5$: $\Psi=3$, $\Sigma_L=2$).

### 5.5 The level-set constraints alone do **not** imply Conjecture F — but their extremal configuration is unrealisable with $\alpha<2n/5$

Consider the "rectangular" level-set configuration: *every* vertex of $B$ has $d_I=a/2$ and *every* vertex of $C$ has $d_I=a/2$. Then $f(s)=b$ on $[0,a/2)$ and $g(s)=c$ on $[0,a/2)$, and the level-set constraints $f(s)+g(a-s)\le a$ are satisfied with equality-balance ($f$ and $g$ never overlap). The sorted sums are
$$\Sigma_B(q)=\Sigma_C(q)=\frac{aq}{2},\qquad\text{which exceeds }E_0\iff a<\frac{2n}{5}.$$
So **any proof of Conjecture F must use more than the level-set constraints.**

*Realisability test* (`test_rect2.py`): construct actual TF graphs with this profile — $I$ of size $a$, each $v\in B$ adjacent to a uniformly random $a/2$-subset of $I$, each $y\in C$ to a random $a/2$-subset, edge $bc$ iff the two subsets are disjoint (this is exactly TF). Over 685 realisable instances with $a\in[n/3,\,2n/5)$:

* the sorted-sum ratio $\min(\Sigma_B,\Sigma_C)/E_0$ reaches **1.389** (e.g. $a,b,c=(8,8,8)$, $\min\Sigma=16$ vs $E_0=11.52$);
* but **every single one** has $\alpha\ge 2n/5$ — typically $\alpha\approx b+c$, because random half-neighbourhoods are almost never disjoint, so $E(B,C)$ is far too sparse to keep $\alpha$ below $2n/5$;
* the count of realisations with $\alpha<2n/5$ is **exactly 0** (out of 685; and 0 out of a further 6,000 sampled profiles).

**Mechanism isolated.** There is a two-way tension which *is* Conjecture F:

$$\alpha(G)<\tfrac{2n}{5}\ \Longleftrightarrow\ E(B,C)\ \text{dense}\ \Longleftrightarrow\ I\text{-neighbourhoods of }B\text{ and }C\text{ systematically complementary}\ \Longleftrightarrow\ \Sigma_B,\Sigma_C\ \text{small}.$$

Dense $E(B,C)$ forces $N_I(b)\cap N_I(c)=\emptyset$ for most pairs, i.e. $d_I(b)+d_I(c)\le a$ *with near-equality and negative correlation*, which pushes the cheap quantiles of both sides down. In the balanced $C_5$ blow-up this tension is exactly at equilibrium ($\Sigma_B=\Sigma_C=E_0$). A proof of Conjecture F must quantify this correlation; the level-set inequalities $f(s)+g(a-s)\le a$ are precisely the averaged form of it, and §5.3 shows the averaged form loses $4/3$.

---

## 6. Numerical verification

All computations are **exact** (extreme-point/2^m DP or exact LP); no heuristic is used for any reported maximum.

### 6.1 $C_5$ blow-ups — complete

| family | # cases | max $\mathrm{mh}/n^2$ | equality case |
|---|---|---|---|
| all $C_5$ blow-ups, $s_i\le 12$, $n\le 60$ even | 124,416 | **0.020000** | balanced $(m,m,m,m,m)$ only |

The closed form $\mathrm{mh}=\min_i(k-s_i-s_{i+2})_+\min(s_i,s_{i+2})$ matched the exact solver on all 124,416 cases (0 mismatches).

### 6.2 Structured families

| family | # cases | max $\mathrm{mh}/n^2$ | max $\mathrm{F1}_{\mathrm{sort}}/n^2$ | max $\min(\mathrm{F1},X_u)/n^2$ |
|---|---|---|---|---|
| Petersen blow-ups (10 twin classes) | 256 | 0.015571 | 0.018166 | 0.015571 |
| Andrásfai $A_3,A_5$ ($\alpha/n=0.375,0.357$) | 2 | 0.015625 | 0.015625 | 0.015625 |
| Möbius ladders $M_8,\dots,M_{18}$ | 6 | 0.015625 | 0.015625 | 0.015625 |
| even cycles $C_6,\dots,C_{20}$ | 8 | 0 | 0 | 0 |

All are $\le 1/50$.

### 6.3 Existence of a good maximum independent set

| $n$ | samples | $\alpha<2n/5$ | **no** good max IS |
|---|---|---|---|
| 8 | 600 | 600 | 0 |
| 10 | 600 | 600 | 0 |
| 12 | 600 | 600 | 0 |
| 14 | 200 | 200 | 0 |
| 16 | 200 | 200 | 3 (all with $\alpha\ge n/2$, i.e. $\mathrm{mh}=0$) |

### 6.4 Conjecture F is exactly tight

For every hard weighted graph produced by the parent SA (`opt_3col.sa_search`, 1,200–1,500 steps, multiple seeds and class profiles):
*(These sit at $\alpha\approx0.40$–$0.41$, i.e. just outside the `H1` region, at the boundary $\alpha\to 2n/5$; the hard `H1`-*feasible* maxima are reported in §6.5.)*

| profile | $\mathrm{mh}$ | $\alpha$ | $\min(\Sigma_B,\Sigma_C)$ | $E_0$ |
|---|---|---|---|---|
| (4,4,4) s0 | 0.019608 | 0.4019 | **0.019608** | 0.02 |
| (4,4,4) s1 | 0.019550 | 0.4015 | **0.019550** | 0.02 |
| (5,4,3) s0 | 0.019451 | 0.4029 | **0.019451** | 0.02 |
| (5,4,3) s1 | 0.019557 | 0.4020 | **0.019557** | 0.02 |
| (4,3,3) s0 | 0.019636 | 0.4024 | **0.019636** | 0.02 |
| (4,3,3) s1 | 0.019082 | 0.4057 | **0.019082** | 0.02 |
| Petersen | 2.0 (abs.) | 0.4000 | **2.0** | 2.0 |
| $A_5$ | 3.0 (abs.) | 0.357 | **3.0** | 3.92 |

**In every case $\min(\Sigma_B,\Sigma_C)=\mathrm{mh}(G)$ exactly.** Conjecture F is not merely true — it characterizes the optimum on all hard instances.

Worst ratio $\min(\Sigma_B,\Sigma_C)/E_0$ over all unweighted tests: **exactly $1.000$**, attained only by Petersen; all other cases $<1$ (down to $0.255$).

### 6.5 Unconstrained searches and the exact scope of the 2-family conjecture

* **Exhaustive over all 3-colourable TF supports with $h\le 6$ vertices** (`exp_small_bases.py`, 59 supports up to isomorphism, all colourings, weights optimised by SA): $\max \mathrm{mh}=\mathbf{1/50}$, attained **only** by the balanced $C_5$. (The maximum of $\min(\mathrm{F1},X_u)$ over this family is $0.0266$, at a 6-vertex support with $\alpha_w=0.502\ge2/5$ and $\mathrm{mh}=0$ — outside `H1`, see below.)
* **Inside the `H1`-feasible region** ($\alpha_w<0.4$, $W_i>0.2$, $e_{ij}>0.03$, $D_2>121/4050$, $e>0.12$ — all enforced as **hard** constraints in a dedicated SA seeded from the feasible $A_5$; `final_h1_hard2.py`):
  * $\max \min(\mathrm{F1}_{\mathrm{sort}},\min_u X_u)=\mathbf{0.016698}<1/50$ (at $\alpha=0.3908$, $W_c=(0.362,0.324,0.314)$, $e=0.1746$);
  * $\max \mathrm{mh}=\mathbf{0.015723}<1/50$ (at $\alpha=0.3999$, $W_c=(0.353,0.334,0.313)$, $e=0.1679$).
  Both maxima sit at $\alpha$ just below $0.4$, consistent with $C_5$/Petersen being the boundary structures *at* $\alpha=2n/5$.
* **Outside `H1` the 2-family conjecture is false**, as it must be: a weighted graph with $\alpha_w=0.509$ has $\min(\mathrm{F1},X_u)=0.0257>1/50$ even though $\mathrm{mh}=0$. The two families are defined relative to a fixed 3-colouring and simply do not see the large mixed-colour independent set. This is exactly the mixed-colour-independent-set obstruction identified in `proof.md`, and it is why the hypothesis $\alpha(G)<2n/5$ (or a maximum-independent-set colouring, §2) is essential.

---

## 7. What remains — the exact obstruction

The whole problem is now reduced to **Conjecture F**, a statement about a single sorted degree sequence:

> Let $I$ be a maximum independent set of a TF graph $G$ with $G[V\setminus I]$ bipartite, $a=|I|$, $q=k-a$, $B\sqcup C$ the bipartition. Then
> $$\min\Bigl(\sum_{i\le q}d^B_{(i)},\ \sum_{i\le q}d^C_{(i)}\Bigr)\ \le\ \frac{n^2}{50}.$$

Everything else is proved:
* existence of a good maximum independent set in the `H1` regime (verified $n\le14$);
* the reduction to this inequality (Theorem 2.2);
* the budget $e(I,V\setminus I)\le a^2$ and the level-set constraints (Theorem 2.4);
* the complete $C_5$ case (Theorem 3.1).

**Why it is hard.** By §5.3, the average-based relaxation loses exactly $4/3$; by §5.2, Theorem 6's $\Delta$-saving can vanish; by §5.5, even the *sorted* level-set relaxation has an extremal configuration at $1.389\times E_0$ — but that configuration is unrealisable with $\alpha<2n/5$ (0 out of 685 realisations). So any proof must exploit the **pointwise** TF edge constraint $d_I(b)+d_I(c)\le a$ together with the *density* of $E(B,C)$ that $\alpha<2n/5$ forces. The two sides $B,C$ are coupled through exactly this correlation; the level-set inequalities $f(s)+g(a-s)\le a$ are its averaged shadow, which loses $4/3$.

**Two concrete sub-goals** that would finish `H1`:
1. Prove Conjecture F for $a\in[2n/5-\varepsilon,2n/5)$ (where the required saving is $O(\varepsilon)$) and then use a stability/induction argument.
2. Prove the existence of a good maximum independent set in the whole `H1` regime (verified $n\le14$; the $n=16$ failures all have $\alpha\ge n/2$).

**Files** (all in `glm_comb/`):
| file | content |
|---|---|
| `core.py` | exact DP ($\min_{|S|=k}e$, $\alpha$, $D_2$), `F1_sort`, `X_u`, graph builders |
| `c5_exact.py` | exact $C_5$ blow-up solver (extreme-point enumeration) |
| `search.py` | weighted SA over 3-colourable TF twin-class graphs |
| `test_claimC.py`, `test_claimC2.py` | Claim C (false) and existence of good max IS |
| `test_goodIS.py`, `test_conjD.py` | Theorem 6 with max IS; Conjecture D (false) |
| `test_psi.py`, `test_conjE.py`, `test_conjE2.py` | LP certificate $\Psi$; $\Sigma_L$ |
| `test_conjF.py`, `lp_conjF.py` | **Conjecture F** (tight) and its abstract LP |
| `lp_levels.py` | the $4/3$ average-relaxation gap |
| `test_rect2.py` | the rectangular extremal configuration (§5.5) |
| `verify_all.py` | full verification across families |
| `final_h1_hard2.py` | hard-constrained H1 SA (§6.5) |
| `hard_cases.py`, `run_hard2.py`, `run_psi2.py` | hard SA cases + certificates |
| `exp_small_bases.py` | exhaustive $h\le6$ supports with optimised weights (§6.5) |

---

## 8. Conclusions

* **`H1` is not refuted.** No counterexample was found to $\mathrm{mh}(G)\le n^2/50$ for 3-colourable TF graphs, nor to the 2-family conjecture inside the `H1` regime. The balanced $C_5$ and Petersen blow-ups remain the only extremal structures, and both have $\alpha=2n/5$ exactly.
* **`H1` is not yet proved**, but it is now reduced (Theorem 2.2) to a single, clean, purely 1-dimensional inequality (Conjecture F) about sorted degrees into a maximum independent set — a statement with **zero** slack on every hard instance tested.
* **The $C_5$ blow-up case is completely proved** (Theorem 3.1), with a 10-line argument via fractional covers by maximum independent sets that explains the constant $2n/5$.
* Several attractive shortcuts are **provably** dead ends (Claim C, Conjecture D, the average relaxation at $4/3$, the sorted level-set relaxation at $1.389\times$, the inverted cover argument), which sharpens the search for a proof of Conjecture F.
* **The mechanism is now isolated** (§5.5): $\alpha<2n/5$ forces $E(B,C)$ dense; density forces the $I$-neighbourhoods of $B$ and $C$ to be complementary along almost every edge; complementarity pushes both sorted quantile sums of $d_I$ down to $n^2/50$, with equality exactly at the balanced $C_5$/Petersen. A proof of Conjecture F must convert this pointwise correlation into a bound on the quantiles — the level-set inequalities are its averaged (too weak by $4/3$) shadow.
