# Mathematical Analysis, Sharp Elementary Finite-$n$ Reductions & Obstruction Landscape for `Erdos128.erdos_128.R2.H3.R1.H2` ($\chi(G) \ge 4, \delta(G) \le n/3$ Core)

**Target:** `OMA.R_Erdos128_erdos_128_R2_H3_R1.H2` in [`Erdos128.erdos_128.R2.H3.R1.lean`](file:///home/iskam/src/vibe/maths/open-math-agents/reductions/Erdos128.erdos_128.R2.H3.R1.lean) — triangle-free simple graphs $G = (V, E)$ on $n = |V| \ge 12$ vertices with $\chi(G) \ge 4$ (`¬ G.Colorable 3`), $\delta(G) \le n/3$, $58 n^2 < 625 e(G)$, $500000 e(G) < 99999 n^2$, $5 \alpha(G) < 2n$, $37 n^2 < 1250 D_2(G)$, containing $C_4, C_5$, induced $2K_2$, and satisfying the Erdős #128 sparse-half hypothesis:
$$\forall V' \subseteq V, \quad 2|V'| + 1 \ge n \implies 50\, e(G[V']) > n^2. \tag{$\star$}$$

Throughout, set $k := \lfloor n/2 \rfloor$, $r_0 := n - 2k \in \{0, 1\}$, and $E_0 := n^2 / 50$. Notice $2|V'| + 1 \ge n \iff |V'| \ge k$, and $5 \alpha(G) < 2n \implies 5 \Delta(G) < 2n \implies \Delta(G) < k$ for all $n \ge 12$.

All elementary theorems (Theorems 1–4) are **100% all-finite-$n$** (zero asymptotics, zero regularity, zero flag algebras) and independently verified in [`verify_all_h2_theorems.py`](file:///home/iskam/src/vibe/maths/e128_h3_chi4/verify_all_h2_theorems.py) and [`verify_final_proofs.py`](file:///home/iskam/src/vibe/maths/e128_h3_chi4/verify_final_proofs.py). Theorem 5 provides a verified, strictly positive-definite $N = 6$ uncolored Flag Algebra Farkas certificate saved in [`dual_cert_n6_0268.npz`](file:///home/iskam/src/vibe/maths/e128_h3_chi4/dual_cert_n6_0268.npz).

---

## Executive Summary

1. **Fundamental Structural Obstructions for `H2` (Theorem 4):**
   - **Chvátal-Append Obstruction:** Attaching a 12-vertex Chvátal graph to *any* 3-colorable triangle-free graph $H$ (even via a bridge edge, keeping $G$ connected and triangle-free) yields a $\chi(G) = 4$ graph with $\tau_3(G) = 1$, $\delta(G) \le 4 \le n/3$, and identical asymptotic densities ($e/n^2, D_2/n^2, \alpha/n, \beta(G)$) to $H$. Consequently, **any asymptotic proof of `H2` without decomposing by $\tau_3(G)$ automatically resolves asymptotic `H1` ($\chi = 3$)**.
   - **High-$\delta$ Petersen–Grötzsch Obstruction ($\delta = \frac{3}{10} n$ Barrier):** Via an explicit verified homomorphism from Grötzsch (11) into the disjointness graph of independent sets of size $\ge 3$ in Petersen, attaching a tiny Grötzsch gadget to $P[m]$ yields connected 4-chromatic triangle-free graphs with $\delta(G) = \frac{3}{10} n - O(1)$, $\alpha(G) = \frac{2}{5} n - O(1)$, $D_2(G) = \frac{3}{100} n^2 - O(n)$, and $\beta(G) = \frac{1}{50} - O(1/n)$. Hence $\delta = \frac{3}{10} n$ is a hard asymptotic barrier for `H2`.
   - **Sharp $C_5$-Attachment Rigidity:** Conversely, no $\chi \ge 4$ gadget can be triangle-freely attached to a balanced $C_5[2m]$ blowup with $\delta > \frac{3}{10} n$.
2. **Four New All-Finite-$n$ Elementary Theorems Sharpening & Decomposing `H2` (Ready for `H2.R1` Lean Reduction):**
   - **Theorem 1 (Asymmetric Edge-Neighborhood Half & Sharp $C_4$ / Degree-Gap Cap):** For *every* edge $u \sim w \in E(G)$,
     $$e(G) - e\big(N(u), N(w)\big) > \frac{(n - d_u - d_w)(2k - d_u - d_w)}{(k - d_u)(k - d_w)} \cdot \frac{n^2}{50} \ge \frac{2}{25} n^2 + \frac{(d_u - d_w)^2}{(k - d_u)(k - d_w)} \cdot \frac{n^2}{50},$$
     achieving **exact equality on every edge of $C_5[2m]$**, bounding every edge's 4-cycle count $c_4(u, w) + d_u + d_w - 1 < e(G) - \frac{2}{25} n^2$, and yielding a 5-line regular-graph bound $\beta \le 0.02797$.
   - **Theorem 2 (Sharp Bipartition-Neighborhood Coupling & Edge-Dependent $D_2(G)$ Bound):** For *every* bipartition $V = A \sqcup B$ with $|A| \ge k, |B| \ge 1$,
     $$50\big(k|B| - e(A, B)\big)\, e(G[A]) > \big(|A||B| - e(A, B)\big)\, n^2$$
     (**exact equality at BOTH $C_5[2m]$ and Petersen$[m]$!**). Combined with `R2.H3.R1` Theorem 2 via a 3-line SOS proof, whenever $20 e(G) \ge 3 n^2$,
     $$200\, D_2(G) > 3 n^2 + 20 e(G) \qquad \Big(\text{hence } 100\, D_2(G) > 3 n^2 \text{ and } D_2(G) > 0.035 n^2 \text{ as } e \to n^2/5\Big),$$
     strictly beating `37/1250 = 0.0296` and reaching Petersen's exact `3/100` threshold for all finite $n \ge 12$.
   - **Theorem 3 (Direct Standalone $\tau_3$-Dichotomy `H2a` $\lor$ `H2b_direct` + Conditional Minimality `H2b`):** Splitting `H2` directly on $\tau_3(G) = 1$ vs $\tau_3(G) \ge 2$ (100% standalone inside `R2.H3.R1.H2`, zero extra imports):
     - **`H2a` ($\exists v_0,\; (G - v_0).\mathrm{Colorable}\;3$, 100% standalone!):** $G$ is 4-colorable with a singleton color class $\{v_0\} \sqcup C_0 \sqcup C_1 \sqcup C_2$, $d_{C_i}(v_0) \ge 1$ ($d(v_0) \ge 3$), $5|C_i| \ge n - 3$, and
       $$25(n + 2)\, e(G) > 3(n - 1) n^2 + 75(n + 2) \implies 9\, e(G) > n^2 \;\; \forall n \ge 12$$
       (pushing `H2`'s edge bound from $0.0928 n^2$ to $> 0.1111 n^2$, asymptotically $0.12 n^2 = 3/25$!).
     - **`H2b_direct` ($\forall v,\; \neg(G - v).\mathrm{Colorable}\;3$, 100% standalone!):** Inherits Theorems 1, 2A, 2B and $\tau_3(G) \ge 2$.
     - **Conditional Minimality Strengthening (under `R2.H1 ∧ R2.H2`, i.e., knowing `∃ w, 3*d_H(w) ≤ |H|` for all triangle-free counterexamples to $(\star)$):** Choosing a minimum-order counterexample $G_0$ yields: (i) odd-$n_0$ 4-vertex-criticality in `H2a`; (ii) in `H2b`, **`Even n₀`**, **`25 * d(v) ≥ n₀`**, non-adjacent pair degree sum when $\neg(G_0 - \{u, v\}).\mathrm{Colorable}\;3$, **zero pairs of $\chi \ge 4$ components** (exact 1-line kill at $(11, 11)$), and tight component-size bounds for any $\chi(G_1) \ge 4, \chi(G_2) \le 3$ separation ($250 n_1 \ge 29 n_0$ by Jin 1995; $43 n_1 < 7 n_0$ for even $(n_1, n_2)$ and $36 n_1 n_2 < 7 n_2^2 + 450(n_1 - 1)$ for odd $(n_1, n_2)$).
3. **Theorem 5 (Uncolored $N = 6$ Flag Algebra Benchmark):** Incorporating the 2-parameter $(p_u, p_v)$ asymmetric edge-half family (valid unconditionally for all $0.75 \le p_u + p_v \le 1.25$ when $\Delta \le 2n/5$) into the 38-graph uncolored $N = 6$ triangle-free SDP proves **unconditional $\beta(G) \le 0.026692$** (strictly beating Krivelevich's $1/36 = 0.027778$, within $0.00032$ of Razborov's $27/1024 = 0.026367$), backed by an independently verified, strictly positive-definite Farkas dual certificate at $c = \frac{67}{2500} = 0.02680$ using only 3 active linear inequalities (`min_eig(Q_b) = +0.001`, `max_g cert_g = -1.000` across all 38 graphs).

---

## Theorem 1: Asymmetric Edge-Neighborhood Half & Sharp $C_4$ / Degree-Gap Cap

**Theorem 1.** *Let $G = (V, E)$ be a triangle-free graph on $n \ge 12$ vertices satisfying $(\star)$ and $5 \alpha(G) < 2n$. For every edge $u \sim w \in E(G)$ with degrees $d_u := d(u)$ and $d_w := d(w)$:*
$$e(G) - e\big(N(u), N(w)\big) > \frac{(n - d_u - d_w)(2k - d_u - d_w)}{(k - d_u)(k - d_w)} \cdot \frac{n^2}{50}. \tag{1.1}$$
*In particular, for every edge $u \sim w \in E(G)$:*
1. $50\big(e(G) - e(N(u), N(w))\big) > 4 n^2 + \dfrac{(d_u - d_w)^2}{(k - d_u)(k - d_w)} n^2 \ge 4 n^2$, so **$25\, e(N(u), N(w)) < 25\, e(G) - 2 n^2$**;
2. Writing $c_4(u, w)$ for the number of 4-cycles containing $uw$, $c_4(u, w) + d_u + d_w - 1 < e(G) - \frac{2}{25} n^2$;
3. Summing over all $e(G)$ edges gives the global $C_4$ + degree-variance cap:
   $$4\,\#C_4(G) + \sum_{v \in V} d(v)^2 - e(G) + \frac{n^2}{50} \sum_{u \sim w} \frac{(d_u - d_w)^2}{(k - d_u)(k - d_w)} < e(G)\left(e(G) - \frac{2}{25} n^2\right).$$

*Proof (6 lines, all finite $n \ge 12$).*
Set $N_u := N(u)$, $N_w := N(w)$, and $R := V \setminus (N_u \cup N_w)$. Because $G$ is triangle-free, $N_u$ and $N_w$ are **disjoint independent sets** of sizes $d_u, d_w$, so $r := |R| = n - d_u - d_w$. Since $5 d_u < 2n$ and $5 d_w < 2n$ with $n \ge 12$, we have $d_u < k$, $d_w < k$, $r > n/5 > 2$ (hence $r \ge 3$), and
$$1 \le k - d_u, \quad 1 \le k - d_w, \quad (k - d_u) + (k - d_w) = 2k - d_u - d_w \le n - d_u - d_w = r.$$
Averaging $e(G[N_u \cup S]) > E_0$ over all $\binom{r}{k - d_u}$ subsets $S \subseteq R$ of size $k - d_u$ (using $e(G[N_u]) = 0$) yields
$$E_0 < \frac{k - d_u}{r} e(N_u, R) + \frac{(k - d_u)(k - d_u - 1)}{r(r - 1)} e(G[R]).$$
Symmetrically, averaging $e(G[N_w \cup T]) > E_0$ over all $(k - d_w)$-subsets $T \subseteq R$ yields
$$E_0 < \frac{k - d_w}{r} e(N_w, R) + \frac{(k - d_w)(k - d_w - 1)}{r(r - 1)} e(G[R]).$$
Dividing the first inequality by $\frac{k - d_u}{r} > 0$, the second by $\frac{k - d_w}{r} > 0$, and adding:
$$\left(\frac{r}{k - d_u} + \frac{r}{k - d_w}\right) E_0 < e(N_u, R) + e(N_w, R) + \frac{2k - d_u - d_w - 2}{r - 1}\, e(G[R]).$$
Since $2k - d_u - d_w \le r$, we have $\frac{2k - d_u - d_w - 2}{r - 1} \le \frac{r - 2}{r - 1} < 1$. Because $V = N_u \sqcup N_w \sqcup R$ with $N_u, N_w$ independent, every edge of $G$ lies in exactly one of $E(N_u, N_w)$, $E(N_u, R)$, $E(N_w, R)$, or $E(R)$, so $e(N_u, R) + e(N_w, R) + e(G[R]) = e(G) - e(N_u, N_w)$. Combining gives (1.1).

For (1): since $r \ge 2k - d_u - d_w$ and $(2k - d_u - d_w)^2 = 4(k - d_u)(k - d_w) + (d_u - d_w)^2$,
$$\frac{r(2k - d_u - d_w)}{(k - d_u)(k - d_w)} \ge \frac{(2k - d_u - d_w)^2}{(k - d_u)(k - d_w)} = 4 + \frac{(d_u - d_w)^2}{(k - d_u)(k - d_w)}.$$
For (2)–(3): note $w \in N_u$ and $u \in N_w$; an edge $xy \in E(N_u, N_w)$ is either $uw$ ($1$), incident to $w$ with $y \in N_w \setminus \{u\}$ ($d_w - 1$), incident to $u$ with $x \in N_u \setminus \{w\}$ ($d_u - 1$), or satisfies $x \in N_u \setminus \{w\}, y \in N_w \setminus \{u\}$, which is in bijection with 4-cycles $(u, w, y, x)$ containing $uw$. Hence $e(N_u, N_w) = c_4(u, w) + d_u + d_w - 1$; summing over all edges counts every 4-cycle 4 times and gives $\sum_{u \sim w} (d_u + d_w - 1) = \sum_v d(v)^2 - e(G)$. $\blacksquare$

*Sharpness:* On balanced $C_5[2m]$ ($n = 10m$, $e = 20m^2$, $d_u = d_w = 4m$, $r = 2m$), every edge has $e(N_u, N_w) = 12 m^2$ and $e - e(N_u, N_w) = 8m^2 = \frac{2}{25} n^2$: **exact equality on every edge**!

---

## Theorem 2: Sharp Bipartition-Neighborhood Coupling & Edge-Dependent $D_2(G)$ Bound

### Theorem 2A (Master Bipartition-Neighborhood Coupling — 5-Line Proof, Exact on Both $C_5$ & Petersen)

**Theorem 2A.** *Let $G = (V, E)$ be a triangle-free graph on $n \ge 12$ vertices satisfying $(\star)$ and $5\alpha(G) < 2n$. For every bipartition $V = A \sqcup B$ with $a := |A| \ge k$ and $b := |B| = n - a \ge 1$:*
1. $5\, e(A, B) < 2 n b$ (and symmetrically $5\, e(A, B) < 2 n \min(|A|, |B|)$),
2. $50\big(k b - e(A, B)\big)\, e(G[A]) > \big(a b - e(A, B)\big)\, n^2$. \tag{2.1}

*Proof.* Choose $v \in B$ maximizing $d_A(v) := |N(v) \cap A|$. By averaging over $B$, $b\, d_A(v) \ge e(A, B)$. Set $I := N(v) \cap A$ and $d := |I| = d_A(v)$. Since $G$ is triangle-free, $I$ is an independent set, so $5 d < 2n$ (giving (1): $5 e(A, B) \le 5 b d < 2 n b$). Because $n \ge 12$, $d < k \le a$, so $a - d \ge k - d \ge 1$.

Averaging $e(G[I \cup S]) > E_0$ over all $\binom{a - d}{k - d}$ subsets $S \subseteq A \setminus I$ of size $k - d$ (using $e(G[I]) = 0$):
- If $a - d = 1$: then $k - d = 1$, $S = A \setminus I$, and $e(G[A]) = e(I, A \setminus I) > E_0 = \frac{a - d}{k - d} E_0$.
- If $a - d \ge 2$:
  $$E_0 < \frac{k - d}{a - d} e(I, A \setminus I) + \frac{(k - d)(k - d - 1)}{(a - d)(a - d - 1)} e(G[A \setminus I]) \le \frac{k - d}{a - d} \big(e(I, A \setminus I) + e(G[A \setminus I])\big) = \frac{k - d}{a - d} e(G[A]),$$
  since $k - d \le a - d \implies \frac{k - d - 1}{a - d - 1} \le \frac{k - d}{a - d}$.

In both cases, $50(k - d) e(G[A]) > (a - d) n^2$, i.e. $50 k e(G[A]) - a n^2 > d\big(50 e(G[A]) - n^2\big)$. Because $|A| \ge k$, $(\star)$ gives $50 e(G[A]) - n^2 > 0$. Multiplying by $b \ge 1$ and using $b d \ge e(A, B)$:
$$b\big(50 k e(G[A]) - a n^2\big) > b d \big(50 e(G[A]) - n^2\big) \ge e(A, B)\big(50 e(G[A]) - n^2\big).$$
Rearranging gives $50(k b - e(A, B)) e(G[A]) > (a b - e(A, B)) n^2$. $\blacksquare$

*Sharpness:* Exact equality holds on **both** extremal families:
- $C_5[2m]$ ($a = \frac{3}{5}n, b = \frac{2}{5}n, e(A,B) = \frac{4}{25}n^2, e(A) = \frac{1}{25}n^2$): $50(0.20 - 0.16)(0.04) = 0.08 = 0.24 - 0.16$.
- Petersen$[m]$ ($a = \frac{3}{5}n, b = \frac{2}{5}n, e(A,B) = \frac{3}{25}n^2, e(A) = \frac{3}{100}n^2$): $50(0.20 - 0.12)(0.03) = 0.12 = 0.24 - 0.12$.

---

### Theorem 2B (Sharp Edge-Dependent Bipartite Deletion Bound — Beating `37/1250` & Reaching `3/100`+)

**Theorem 2B.** *Let $G = (V, E)$ be a triangle-free graph on $n \ge 12$ vertices satisfying $(\star)$ and $5\alpha(G) < 2n$ (hence $5 e(G) < n^2$). If $20\, e(G) \ge 3 n^2$, then for every bipartition $V = A \sqcup B$:*
$$200\big(e(G[A]) + e(G[B])\big) > 3 n^2 + 20\, e(G). \tag{2.2}$$
*In particular, $100\, D_2(G) > 3 n^2$ whenever $20\, e(G) \ge 3 n^2$, rising linearly to $D_2(G) > \frac{7}{200} n^2 = 0.035 n^2$ as $e(G) \to \frac{1}{5} n^2$.*

*Proof (Complete Elementary All-Finite-$n$ Proof, Exact SOS).*
Suppose for contradiction that $V = A \sqcup B$ (WLOG $a := |A| \ge |B| =: b$, so $a \ge k$, $b \le n - k$) satisfies $200 D \le 3 n^2 + 20 e$, where $D := e(G[A]) + e(G[B])$, $e := e(G)$, and $e_{AB} := e(A, B) = e - D$.
First rule out $b = 0$: if $b = 0$, then $A = V$, $D = e$, and $20 e \ge 3 n^2$ gives $200 D - 3 n^2 - 20 e = 180 e - 3 n^2 \ge 24 n^2 > 0$, contradicting $200 D \le 3 n^2 + 20 e$. Thus $b \ge 1$, so Theorem 2A applies.
Set $x := b/n \in (0, \frac{1}{2}]$ (so $a/n = 1 - x$), $y := D/n^2$, and $m := e_{AB}/n^2$. Since $5e < n^2$,
$$y \le \frac{3}{200} + \frac{e}{10 n^2} < \frac{3}{200} + \frac{1}{50} = \frac{7}{200} = 0.035.$$
From $20 e \ge 3 n^2$ and $20 e \ge 200 D - 3 n^2$ we obtain two lower bounds on $m = e/n^2 - y$:
$$m \ge \frac{3}{20} - y \quad (\text{always}), \qquad m \ge 9y - \frac{3}{20} \quad (\text{always}). \tag{2.3}$$
Note $5 e_{AB} < 2 n b$ (Theorem 2A(1)) gives $m < \frac{2}{5} x$, hence $\frac{1}{2} x - m > \frac{1}{10} x > 0$. Also $k \le \frac{n}{2}$ implies $0 < k b - e_{AB} \le (\frac{1}{2} x - m) n^2$, so Theorem 2A(2) yields
$$\frac{e(G[A])}{n^2} > \frac{(1 - x) x - m}{50(\frac{1}{2} x - m)}. \tag{2.4}$$
Since $t \mapsto \frac{(1-x)x - t}{\frac{1}{2}x - t} = 1 + \frac{(\frac{1}{2} - x)x}{\frac{1}{2}x - t}$ is **non-decreasing** in $t < \frac{1}{2} x$ (as $x \le \frac{1}{2}$), (2.4) holds with $m$ replaced by any lower bound $m_0 \le m$.

**Case 1: $5 b \le 2 n$ (i.e. $x \le \frac{2}{5}$).**
We show $e(G[A]) > D$ directly from (2.4), i.e. $f(x) := (1 - x)x - m_0 - 50 y(\frac{1}{2} x - m_0) \ge 0$ for all $x \in (\frac{5}{2} m_0, \frac{2}{5}]$. Note $f''(x) = -2 < 0$, so $f$ is concave on $[\frac{5}{2} m_0, \frac{2}{5}]$; it suffices to check $f \ge 0$ at both endpoints!
- At the left endpoint $x_L := \frac{5}{2} m_0 \le \frac{2}{5}$ (where $m_0 = \frac{2}{5} x_L$):
  $$f(x_L) = x_L(1 - x_L) - \frac{2}{5} x_L - 50 y \cdot \frac{1}{10} x_L = x_L\left(\frac{3}{5} - x_L - 5 y\right) > x_L\left(\frac{3}{5} - \frac{2}{5} - \frac{7}{40}\right) = \frac{1}{40} x_L > 0.$$
- At the right endpoint $x_R := \frac{2}{5}$:
  - If $y \le \frac{3}{100}$: choose $m_0 := \frac{3}{20} - y \le m$. Then
    $$f\!\left(\frac{2}{5}\right) = \frac{6}{25} - \left(\frac{3}{20} - y\right) - 50 y\left(\frac{1}{20} + y\right) = \frac{9}{100} - \frac{3}{2} y - 50 y^2 = \left(\frac{3}{100} - y\right)(3 + 50 y) \ge 0.$$
  - If $y \ge \frac{3}{100}$: choose $m_0 := 9y - \frac{3}{20} \le m$. Then
    $$f\!\left(\frac{2}{5}\right) = \frac{6}{25} - \left(9y - \frac{3}{20}\right) - 50 y\left(\frac{7}{20} - 9y\right) = 450 y^2 - \frac{53}{2} y + \frac{39}{100} = 450\left(y - \frac{3}{100}\right)\left(y - \frac{13}{450}\right) \ge 0.$$
Thus $f(x) \ge 0$ on $(\frac{5}{2} m_0, \frac{2}{5}]$, so $D \ge e(G[A]) > D$, contradiction!

**Case 2: $5 b > 2 n$ (i.e. $\frac{2}{5} < x \le \frac{1}{2}$).**
Set $r := k - b \ge 0$ and $u' := \frac{n}{2} - b = (\frac{1}{2} - x) n \in [0, \frac{n}{10})$. Note $0 \le r \le u' < \frac{n}{10}$.
- If $r = 0$, then $|A| \ge k$ and $|B| = k$, so $(\star)$ gives $D = e(G[A]) + e(G[B]) > \frac{n^2}{25} = 0.04 n^2 > 0.035 n^2 > D$, contradiction.
- Assume $r \ge 1$. Partition $A = A_1 \sqcup A_0$ by $A_1 := \{w \in A : 2 d_B(w) > b\}$ (independent by triangle-freeness, so $5 a_1 < 2n$, $r_1 := k - a_1 \ge 1$, $a_0 := |A_0| = a - a_1 \ge r + 2$) and let $\beta := \alpha(G[A_0]) \ge 1$.
  - **Subcase 2A ($\beta \ge r$):** Picking an independent $r$-subset $S \subseteq A_0$ gives $|B \cup S| = k$, so $(\star)$ yields
    $$e(G[B]) > \frac{n^2}{50} - \frac{r b}{2} \ge \frac{n^2}{50} - \frac{u' b}{2} = \left(\frac{1}{50} - \frac{1}{2}\left(\frac{1}{2} - x\right) x\right) n^2. \tag{2.5}$$
  - **Subcase 2B ($\beta < r$, hence $r \ge 2$):** Averaging $e(G[A_1 \cup S'])$ over $r_1$-subsets $S' \subseteq A_0$ gives $e(G[A]) > \frac{a_0}{r_1} \frac{n^2}{50}$.
    - If $4 a_0 \ge 7 r_1$: then $D \ge e(G[A]) > \frac{7}{200} n^2 > D$, contradiction!
    - If $4 a_0 < 7 r_1$: since $a_0 = (a - k) + r_1 \ge r + r_1$, we have $4 r \le 4(a_0 - r_1) < 3 r_1$, hence $3 a_0 \ge 3 r_1 + 3 r > 7 r$ and $3(a_0 - 1) > 7 r - 3 > 7(r - 1)$. Using $d_{A_0}(v) \le \beta \le r - 1$ for all $v \in V$ and averaging $e(G[B \cup S])$ over $r$-subsets $S \subseteq A_0$ (exactly as in `R2.H3.R1` Theorem 2 Subcase 2b):
      $$2 e(G[B]) > \frac{n^2}{25} - \frac{2 r(r - 1)}{a_0} b - \frac{r(r - 1)^2}{a_0 - 1} > \frac{n^2}{25} - \frac{3}{7} r(2b + r).$$
      Since $r \le u'$ and $2b + r = b + k \le b + \frac{n}{2} = n - u'$, we get $r(2b + r) \le u'(n - u')$. Because $10 u' < n$ implies $8 u' < n$,
      $$\frac{1}{2} u' b - \frac{3}{14} u'(n - u') = \frac{1}{4} u'(n - 2u') - \frac{3}{14} u'(n - u') = \frac{u'(n - 8 u')}{28} > 0,$$
      so $e(G[B]) > \frac{n^2}{50} - \frac{3}{14} u'(n - u') > \frac{n^2}{50} - \frac{u' b}{2}$: **(2.5) holds in Subcase 2B as well!**

Combining (2.4) (with $m_0 \le m$) and (2.5) gives $y = \frac{e(G[A]) + e(G[B])}{n^2} > \frac{(1 - x)x - m_0}{50(\frac{1}{2}x - m_0)} + \frac{1}{50} - \frac{1}{2}(\frac{1}{2} - x)x$. It therefore suffices to verify that for $x = \frac{2}{5} + t$ ($t \in (0, \frac{1}{10}]$):
$$Q(t, y, m_0) := \big((1 - x)x - m_0\big) + \Big(1 - 25\left(\frac{1}{2} - x\right) x - 50 y\Big)\left(\frac{1}{2} x - m_0\right) \ge 0.$$
- **If $y \le \frac{3}{100}$:** choose $m_0 := \frac{3}{25} \le \frac{3}{20} - y \le m$. Since $y \le \frac{3}{100}$ and $\frac{1}{2} x - m_0 > 0$, replacing $y$ by $\frac{3}{100}$ can only decrease $Q$:
  $$Q\left(t, y, \frac{3}{25}\right) \ge Q\left(t, \frac{3}{100}, \frac{3}{25}\right) = \frac{1}{20} t + \frac{19}{4} t^2 + \frac{25}{2} t^3 > 0.$$
- **If $y \in (\frac{3}{100}, \frac{7}{200})$:** write $y = \frac{3}{100} + s$ with $s \in (0, \frac{1}{200})$ and choose $m_0 := 9y - \frac{3}{20} = \frac{3}{25} + 9s \le m$. Exact expansion yields
  $$Q\left(t, \frac{3}{100} + s, \frac{3}{25} + 9s\right) = \frac{1}{2} s + 450 s^2 + \frac{1}{20} t - \frac{185}{2} t s + \frac{19}{4} t^2 - 225 t^2 s + \frac{25}{2} t^3.$$
  Using $10 t \le 1$ and $200 s \le 1$: $\frac{1}{2} s = \frac{1}{4} s + \frac{1}{4} s \ge \frac{5}{2} t s + 50 s^2$, $\frac{1}{20} t \ge \frac{1}{2} t^2$, $-225 t^2 s \ge -\frac{9}{8} t^2$, and $\frac{25}{2} t^3 \ge 0$. Substituting yields the exact positive-definite SOS certificate:
  $$Q \ge 500 s^2 - 90 t s + \frac{33}{8} t^2 = 500\left(s - \frac{9}{100} t\right)^2 + \frac{3}{40} t^2 > 0.$$
This yields $D > D$, contradiction! $\blacksquare$

---

## Theorem 3: Direct Standalone $\tau_3$-Dichotomy & Conditional Minimal-Order Core (`H2a` $\lor$ `H2b`)

Let $\tau_3(G) := \min \{ |S| : (G - S).\mathrm{Colorable}\;3 \}$ be the 3-colorability vertex-deletion number of $G$.

> **Standalone vs. Conditional Scope (Important for `open-math-agents` Lean Reductions):**
> - **100% Standalone inside `R2.H3.R1.H2`:** Theorems 1, 2A, 2B, and **Theorem 3A Parts 1–3** require **no minimality** and **no external imports** beyond `R2.H3.R1.H2`. A standalone Lean reduction `R2.H3.R1.H2.R1` can directly split `G` into `H2a` ($\exists v_0,\; (G - v_0).\mathrm{Colorable}\;3$, adding Theorem 3A(1–3) + Theorems 1, 2A, 2B) and `H2b_direct` ($\forall v,\; \neg(G - v).\mathrm{Colorable}\;3$, adding Theorems 1, 2A, 2B).
> - **Conditional on `R2.H1 ∧ R2.H2` (already proved in PRs `#10307`/`#10325`, not imported by `R2.H3.R1.H2`):** Theorem 3A Part 4 and Theorem 3B take a minimum-order counterexample $G_0$ to `H2`; passing to a proper non-3-colorable induced subgraph $H$ uses **both** `R2.H1` ($\frac{5}{14} < \delta/n \le \frac{4}{11}$) and `R2.H2` ($\frac{1}{3} < \delta/n \le \frac{5}{14}$) together with `R2` ($\delta/n > \frac{4}{11}$) to supply `∃ w, 3 * d_H(w) ≤ |H|` for $H$, since deleting a vertex can raise $\delta(H)/|H|$ above $1/3$.

### Theorem 3A (Branch `H2a`: $\tau_3(G) = 1$ — Near-3-Colorable 4-Chromatic Core)
Let $G$ be **any** graph satisfying `H2` (no minimality needed for Parts 1–3!) such that $\exists v_0 \in V(G)$ with $(G - v_0).\mathrm{Colorable}\;3$, and let $V(G) \setminus \{v_0\} = C_0 \sqcup C_1 \sqcup C_2$ be any proper 3-coloring of $G - v_0$. Then:
1. **$G$ is 4-colorable with a singleton color class $\{v_0\}$**, and $d_{C_i}(v_0) \ge 1$ for every $i \in \{0, 1, 2\}$ (so $d(v_0) \ge 3$; otherwise placing $v_0$ in $C_i$ 3-colors $G$).
2. **Color-class lower bound:** For every $i \in \{0, 1, 2\}$, $5 |C_i| \ge n - 3$ (since $|C_j|, |C_\ell| \le \frac{2n - 1}{5} \implies 5|C_i| = 5(n - 1) - 5|C_j| - 5|C_\ell| \ge n - 3$).
3. **Sharp Global Edge Lower Bound (beating `58/625 = 0.0928` by $+20\%$):**
   $$25(n + 2)\, e(G) > 3(n - 1) n^2 + 75(n + 2) \qquad \text{and} \qquad 9\, e(G) > n^2 \qquad \forall n \ge 12. \tag{3.1}$$
4. **Odd-$n_0$ 4-Vertex-Criticality (conditional on `R2.H1 ∧ R2.H2`, for a minimum-order counterexample $G_0$):** If $n_0$ is odd, then for *every* $v \in V(G_0)$, $G_0 - v$ satisfies $(\star)$ on $n_0 - 1$ vertices (as $\lfloor (n_0 - 1)/2 \rfloor = \lfloor n_0/2 \rfloor$ and $(n_0 - 1)^2 < n_0^2$), so by minimality $(G_0 - v).\mathrm{Colorable}\;3$ for **all** $v \in V(G_0)$: **$G_0$ is 4-vertex-critical** (hence 2-connected with no cut-vertex).

*Proof of (3.1).* Relabel so $a := |C_0| \ge b := |C_1| \ge c := |C_2|$ with $a + b + c = n - 1$. Since $5a \le 2n - 1$ and $n \ge 12$, we have $a < k$, $b + c = n - 1 - a \ge \frac{3n - 4}{5} \ge \frac{n}{2} \ge k$, and $5c \ge n - 3 \ge 9 \implies c \ge 2$.
Applying bipartite independent-extension averaging (Lemma 0) to $(C_0, C_1)$, $(C_0, C_2)$, and $(C_1, C_2)$:
$$\frac{50\, e(G - v_0)}{n^2} > \frac{b + c}{k - a} + \frac{c}{k - b}.$$
Since $b \ge c$ and $b + c \ge k$,
$$\frac{c}{k - b} - \frac{b + c}{2k - (b + c)} = \frac{(b - c)(b + c - k)}{(k - b)(2k - b - c)} \ge 0.$$
Using $k \le n / 2$ (so $k - a \le \frac{n}{2} - a$ and $2k - (b + c) \le n - (n - 1 - a) = a + 1$):
$$\frac{50\, e(G - v_0)}{n^2} > \frac{n - 1 - a}{\frac{n}{2} - a} + \frac{n - 1 - a}{a + 1} = \frac{(n - 1 - a)(n + 2)}{(n - 2a)(a + 1)}.$$
Setting $\delta := a - \frac{n - 1}{3} \ge 0$ (since $3a \ge a + b + c = n - 1$), direct polynomial expansion gives the exact identity
$$(n + 2)^2 (n - 1 - a) - 6(n - 1)(n - 2a)(a + 1) = (n + 2)(n - 4)\delta + 12(n - 1)\delta^2 \ge 0 \quad (\forall n \ge 4).$$
Dividing by $(n + 2)(n - 2a)(a + 1) > 0$ yields $25(n + 2) e(G - v_0) > 3(n - 1) n^2$. Adding $d(v_0) \ge 3$ gives the first inequality of (3.1). For $9 e(G) > n^2$, multiply by $9$:
$$9\big(3(n - 1) n^2 + 75(n + 2)\big) - 25(n + 2) n^2 = 2 n^3 - 77 n^2 + 675 n + 1350 = 2 n(n - 20)^2 + \frac{(6 n - 125)^2 + 575}{12} > 0$$
for every $n \ge 0$. Hence $25(n + 2) \cdot 9 e(G) > 25(n + 2) n^2 \implies 9 e(G) > n^2$. $\blacksquare$

### Theorem 3B (Branch `H2b`: $\tau_3(G_0) \ge 2$ — Conditional Minimal-Order Robust Core, Assuming `R2.H1 ∧ R2.H2`)
Assuming `R2.H1 ∧ R2.H2` (so every proper non-3-colorable induced subgraph $H$ of a minimum-order counterexample $G_0$ to `H2` has a sparse half $W$ of size $\lfloor |H|/2 \rfloor$ with $50 e(H[W]) \le |H|^2$), suppose $\forall v \in V(G_0),\; \neg(G_0 - v).\mathrm{Colorable}\;3$. Then:
1. **$n_0$ is even (`Even n₀`):** If $n_0 = 2m + 1$ were odd, deleting any $v$ gives a non-3-colorable triangle-free graph $G_0 - v$ on $2m < n_0$ vertices; by minimality it has a subset $W$ of size $m$ with $50 e(W) \le (2m)^2 < n_0^2$, contradicting $(\star)$ for $G_0$.
2. **Minimum-degree floor ($25\, \delta(G_0) \ge n_0$):** Write $n_0 = 2m$. Deleting any $v \in V(G_0)$ leaves a non-3-colorable graph on $2m - 1$ vertices, which by minimality has $W \subseteq V(G_0) \setminus \{v\}$ of size $m - 1$ with $50 e(W) \le (n_0 - 1)^2$. Then $|W \cup \{v\}| = m$ gives $n_0^2 < 50 e(W \cup \{v\}) \le (n_0 - 1)^2 + 50 d(v)$, so $2 n_0 - 1 < 50 d(v) \implies n_0 \le 25 d(v)$.
3. **Non-adjacent pair degree sum:** For any distinct $u, v \in V(G_0)$ with $\neg(G_0 - \{u, v\}).\mathrm{Colorable}\;3$, deleting $\{u, v\}$ leaves $2m - 2$ vertices with a sparse $(m - 1)$-set $W$ ($50 e(W) \le (n_0 - 2)^2$), and applying $(\star)$ to $W \cup \{u\}$ and $W \cup \{v\}$ yields $4 n_0 \le 25(d(u) + d(v)) + 3$.
4. **Component-Separation Structure:** Suppose $G_0 = G_1 \sqcup G_2$ is disconnected with no edges between $G_1$ ($n_1$ vertices) and $G_2$ ($n_2$ vertices), $n_1 + n_2 = n_0 = 2m$, and $\chi(G_1) \ge 4$. Then:
   - **$\chi(G_2) \ge 4$ is IMPOSSIBLE:** Indeed, both $G_1, G_2$ satisfy minimality (and $n_1, n_2 \ge 11$, as Grötzsch on $11$ vertices is the smallest $\chi \ge 4$ triangle-free graph).
     - If $n_1, n_2$ are both even: taking $W_i$ of size $n_i/2$ with $50 e(W_i) \le n_i^2$ gives $|W_1 \cup W_2| = m$ and $50 e(W_1 \cup W_2) \le n_1^2 + n_2^2 < n_0^2$, contradiction.
     - If $n_1, n_2$ are both odd (WLOG $11 \le n_1 \le n_2$): taking $W_i$ of size $(n_i - 1)/2$ with $50 e(W_i) \le n_i^2$ and adding any $v \in V(G_1) \setminus W_1$ gives $|W_1 \cup \{v\} \cup W_2| = m$ and $e(W_1 \cup \{v\} \cup W_2) \le e(W_1) + |W_1| + e(W_2)$, forcing
       $$n_1^2 + n_2^2 + 25(n_1 - 1) > (n_1 + n_2)^2 \implies 2 n_1 n_2 < 25(n_1 - 1) \implies n_2 \le 12.$$
       The sole odd pair with $11 \le n_1 \le n_2 \le 12$ is $(11, 11)$. For $n_1 = n_2 = 11$, $50 e(W_i) \le 121 \implies e(W_i) \le 2$ and $|W_1| = 5$, so $50 e(W_1 \cup \{v\} \cup W_2) \le 50(2 + 5 + 2) = 450 < 484 = 22^2$, immediate contradiction!
   - **If $\chi(G_2) \le 3$:**
     - *Lower bound on $n_1$:* We have $\delta(G_1) \ge \delta(G_0) \ge \frac{n_0}{25}$. Since $G_1$ is triangle-free and non-3-colorable, Jin's theorem (Jin 1995: $29 \delta(H) > 10 |H| \implies H.\mathrm{Colorable}\;3$, proved in `e128_proof/ThmK_GrotzschAndJin.lean` / `R2.H1`) forces $10 n_1 \ge 29 \delta(G_1) \ge \frac{29}{25} n_0$, i.e. **$250 n_1 \ge 29 n_0$** ($n_1 \ge 0.116 n_0$).
     - *Upper bound on $n_1$ (via `H1` Theorem 6, $e_{\min}(H) \le \lfloor |H|^2 / 36 \rfloor$ for every even 3-colorable TF graph, and minimality on $G_1$):*
       - **Both $n_1, n_2$ even:** $\frac{n_1^2}{50} + \frac{n_2^2}{36} > \frac{(n_1 + n_2)^2}{50} \implies 36 n_1 < 7 n_2 \implies \mathbf{43 n_1 < 7 n_0}$ ($n_1 < 0.1628 n_0$, and with $n_1 \ge 12$ forces $n_0 \ge 74$).
       - **Both $n_1, n_2$ odd:** Deleting one arbitrary vertex from $G_2$ yields an even 3-colorable TF graph on $n_2 - 1$ vertices, so `H1` Theorem 6 gives $W_2 \subseteq V(G_2)$ of size $\frac{n_2 - 1}{2}$ with $36 e(W_2) \le (n_2 - 1)^2 < n_2^2$. Combining with $W_1 \subseteq V(G_1)$ of size $\frac{n_1 - 1}{2}$ ($50 e(W_1) \le n_1^2$) plus any $v \in V(G_1) \setminus W_1$ ($d_{W_1}(v) \le \frac{n_1 - 1}{2}$) gives $|W_1 \cup \{v\} \cup W_2| = m$ and
         $$(n_1 + n_2)^2 < n_1^2 + 25(n_1 - 1) + \frac{25}{18}(n_2 - 1)^2 \implies \mathbf{36 n_1 n_2 < 7 n_2^2 + 450(n_1 - 1)}$$
         (which asymptotically forces $n_1 / n_0 \le \frac{7}{43} + O(1/n_0)$). $\blacksquare$

---

## Theorem 4: Sharp Structural Obstructions & $\delta = \frac{3}{10} n$ Phase Boundary

1. **Chvátal-Append Obstruction ($\tau_3 = 1$):** For any connected 3-colorable triangle-free graph $H$ on $m$ vertices with $\alpha(H) < \frac{2}{5}m$, $D_2(H) > 0.0297 m^2$, and $\beta(H) \ge \frac{1}{50} + \varepsilon$, attaching a Chvátal graph $C_{12}$ ($\chi = 4, \alpha = 4, e = 24$) via a single bridge edge produces a connected, triangle-free, 4-chromatic graph $G$ on $n = m + 12$ vertices with $\delta(G) = 4 \le n/3$ satisfying every hypothesis of `H2` (including $\beta(G) \ge \frac{1}{50} + \varepsilon - O(1/m) > \frac{1}{50}$) for large $m$. Thus `H2` (without factoring out $\tau_3$) embeds all of asymptotic `H1`.
2. **Petersen–Grötzsch High-$\delta$ Obstruction ($\delta \to \frac{3}{10} n$):** Let $P$ be the Petersen graph ($0,\dots,4$ outer 5-cycle, $5,\dots,9$ inner 5-star with $i \sim 5+i$) and let $\mathrm{Gr}$ be the Grötzsch graph ($0,\dots,4$ base $C_5$, $5,\dots,9$ shadows, $10$ apex). Mapping each $v_i \in V(\mathrm{Gr})$ to the following 3-element independent set $I(v_i) \subseteq V(P)$:
   $$v_0 \mapsto \{0,2,6\},\; v_1 \mapsto \{1,3,5\},\; v_2 \mapsto \{0,2,6\},\; v_3 \mapsto \{1,4,7\},\; v_4 \mapsto \{3,5,9\},$$
   $$v_5 \mapsto \{0,7,8\},\; v_6 \mapsto \{1,3,5\},\; v_7 \mapsto \{0,8,9\},\; v_8 \mapsto \{1,7,8\},\; v_9 \mapsto \{3,5,9\},\; v_{10} \mapsto \{2,4,6\},$$
   sends every edge $v_i v_j \in E(\mathrm{Gr})$ to **disjoint** independent sets $I(v_i) \cap I(v_j) = \emptyset$ (verified in `verify_all_h2_theorems.py`). Connecting each $v_i \in \mathrm{Gr}$ to all vertices of the blown-up parts $I(v_i)$ inside $P[m]$ produces a connected, triangle-free, 4-chromatic graph on $n = 10m + 11$ vertices. Counting incidences across the 11 sets (part $4 \in V(P)$ has minimum multiplicity $2$, every $v_i \in \mathrm{Gr}$ has $\ge 3$ neighbors in $\mathrm{Gr}$ and $3m$ in $P[m]$) gives exact minimum degree and asymptotic parameters:
   $$\delta(G) = 3m + 2 = \frac{3}{10} n - \frac{13}{10}, \qquad 4m \le \alpha(G) \le 4m + 5, \qquad D_2(G) = 3m^2 + O(m), \qquad \beta(G) = \frac{1}{50} - O(1/m).$$
   Thus $\delta = \frac{3}{10} n$ is a hard asymptotic barrier for $\chi \ge 4$ triangle-free graphs.
3. **Sharp $C_5$-Attachment Rigidity ($\delta > \frac{3}{10} n$):** Let $B = C_5[2m]$ be a balanced $C_5$ blowup with parts $V_0, \dots, V_4$ ($|V_i| = 2m$) and let $K$ be any graph attached to $B$ so that $G = B \cup K$ is triangle-free and every $x \in K$ has $d_B(x) > 3m$. For each $x \in K$, $N_B(x)$ is independent in $B$, so $N_B(x) \subseteq V_{i(x)} \cup V_{i(x)+2}$ for a unique index $i(x) \in \mathbb{Z}_5$; moreover, since $|V_r| = 2m$, $|N_B(x) \cap V_{i(x)}| > m$ and $|N_B(x) \cap V_{i(x)+2}| > m$. For any edge $xy \in E(K)$, triangle-freeness gives $N_B(x) \cap N_B(y) = \emptyset$, so $\{i(x), i(x)+2\} \cap \{i(y), i(y)+2\} = \emptyset$ (as two subsets of size $> m$ in a $2m$-set must intersect). Hence $(i(x), i(y)) \in E(C_5)$. Setting $\varphi(v) := r$ for $v \in V_r$ and $\varphi(x) := i(x) + 1 \pmod 5$ for $x \in K$ maps $N_B(x) \subseteq V_{i(x)} \cup V_{i(x)+2}$ to $\{i(x), i(x)+2\} = N_{C_5}(\varphi(x))$ and maps edges $xy \in E(K)$ to edges $(i(x)+1, i(y)+1) \in E(C_5)$. Therefore $\varphi : G \to C_5$ is a graph homomorphism, hence $\chi(G) \le 3$ unconditionally! $\blacksquare$

---

## Theorem 5: Uncolored $N = 6$ Flag Algebra Benchmark & Verified Farkas Dual Certificate

Generalizing Theorem 1's asymmetric edge-neighborhood half to arbitrary weights $(p_u, p_v) \in [0, 1]^2$ on $N(u)$ and $N(v)$ with uniform filler weight $q = \frac{1/2 - p_u d_u - p_v d_v}{1 - d_u - d_v}$ on $R = V \setminus (N(u) \cup N(v))$: whenever $\Delta(G) \le \frac{2}{5} n$ and **$0.75 \le p_u + p_v \le 1.25$**, we have $q \in [0, 1]$ identically for every edge $u \sim w$ (zero case splits!), yielding the exact 6-vertex flag-algebra inequality:
$$(1 - s)^2 \big(p_u^2 \cdot 0 + p_u p_v\, e(N_u, N_v)\big) + (1 - s)(0.5 - p_u d_u - p_v d_v)\big(p_u e(N_u, R) + p_v e(N_v, R)\big) + (0.5 - p_u d_u - p_v d_v)^2 e(R) \ge \beta (1 - s)^2$$
(where $s = d_u + d_v$).

Running the **38-graph uncolored $N = 6$ triangle-free Flag Algebra SDP** (10 PSD blocks: `t0` dim 3, `E2` dim 15, `K2` dim 10, seven `T4` blocks dims 7–16) with $\Delta \le 0.40$, 1-neighborhood complement/full-$I$, and the $(p_u, p_v)$ edge-half family (`test_asymmetric_edge_and_all.py`, `verify_final_proofs.py`):
- **Global unconditional bound:** $\beta_{\text{tf}} \le \mathbf{0.026692}$ (strictly beating Krivelevich's $1/36 = 0.027778$, within $0.00032$ of Razborov's $27/1024 = 0.026367$!).
- **Independently verified strict Farkas dual certificate at $c = \frac{67}{2500} = 0.02680$** (saved in [`dual_cert_n6_0268.npz`](file:///home/iskam/src/vibe/maths/e128_h3_chi4/dual_cert_n6_0268.npz)):
  - All 10 PSD matrices $Q_b$ satisfy $\lambda_{\min}(Q_b) = +0.001000 > 0$ (strictly positive definite, trivially rational-roundable!),
  - Only **3 of 143** linear inequality rows carry positive weight ($w \ge 0$),
  - Across all 38 uncolored $N = 6$ triangle-free graphs, $\max_g \text{cert}_g = -1.000000 \le -1.0$.
- **Named $\chi \ge 4$ weighted blowup benchmarks (`analyze_h2_landscape.py`):** Chvátal ($0.01389$), Clebsch ($0.015625$), $C_{13}(1,5)$ ($0.01775$), $C_{19}(1,3,7)$ ($0.01524$), $C_{20}(1,5,8)$ ($0.01500$) — none approaches $0.02$ even under arbitrary vertex weightings.
