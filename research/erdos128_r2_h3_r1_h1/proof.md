# Mathematical Analysis & Sharp Elementary Reductions for `Erdos128.erdos_128.R2.H3.R1.H1` (3-Colorable Core)

**Target:** `OMA.R_Erdos128_erdos_128_R2_H3_R1.H1` — 3-colorable, triangle-free, connected graphs $G = (V, E)$ on even $n = |V| \ge 12$ vertices satisfying the Erdős #128 sparse-half hypothesis:
$$\forall V' \subseteq V, \quad 2|V'| + 1 \ge n \implies 50 \, e(G[V']) > n^2, \tag{$\star$}$$
along with $\alpha(G) < 2n/5$ (i.e., $5|I| < 2n$ for every independent set $I$), $3n^2 < 25 e(G)$, $500000 e(G) < 99999 n^2$, $37 n^2 < 1250 D_2(G)$, and $37 n < 250 |C_i|$ for every 3-coloring $c$ and color $i$.

Throughout, set $k := n/2 \in \mathbb{N}$ (so $n = 2k \ge 12$, $k \ge 6$) and $E_0 := n^2 / 50 \in \mathbb{Q}$. Every proof below is **100% elementary, all-finite-$n$** (zero asymptotics, zero flag algebras, zero regularity), verified numerically across all even $n \in [12, 400]$ and stress-tested against $C_5$ blowups, Petersen blowups, $C_6$ blowups, Andrásfai graphs $A_3, A_4, A_5$, and imbalanced tripartite graphs in [`stress_test_final.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/stress_test_final.py).

---

## Executive Summary of Outcomes

1. **Nine All-Finite-$n$ Elementary Theorems Sharpening `H1` (Independently Verified with 0 Errors across [`stress_test_final.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/stress_test_final.py), [`verify_thm6.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/verify_thm6.py), and [`verify_thm7_8_9.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/verify_thm7_8_9.py)):**
   - **Theorem 1 (Sharp Color-Class Lower Bound):** $5 |C_i| > n$ ($|C_i| > 0.20 n$, sharp at $C_5$, 2 lines).
   - **Theorem 2 (Exact 3-Colorable Subgraph Edge Potential $F_3(N)$):** Exact two-branch bound on $e(H)$ for all $|H| = k + u$ with explicit positive Bernstein certificates.
   - **Theorem 3 (Sharp 3-Colorable Bipartite-Deletion Bound):** $4050 D_2(G) > 121 n^2$ ($D_2 > 0.0298765 n^2$, closing 69% of the gap to Petersen's $3/100$; homogeneous form $D_2 \ge \frac{121}{81} E_0$).
   - **Theorem 4 & Corollaries 4.1–4.3 (Neighborhood-Complement Bound & Petersen Elimination):** $50(k - t) e(B, C) > (n - |A| - t) n^2$, $100 e(C_i, C_j) > 3 n^2$ for every color pair, and no graph with $\alpha < 2n/5$ maps homomorphically to Petersen.
   - **Theorem 5 (Exact Fractional Rounding Lemma & $A \cup N_B(w)$ Coupling):** Exact concavity rounding plus triangle-free degree coupling killing $A_3, A_4, \dots$.
   - **Theorem 6 & Corollaries 6.1–6.3 (15-Line Finite Quantile-Pairing Identity):** $e(A \cup B_{\mathrm{low}}) + e(A \cup C_{\mathrm{low}}) \le a(k - a) - (d_q^{(B)} + d_q^{(C)} - a)_+ (k - \alpha(G)) \le a(k - a)$, giving universal $\min_{|S|=k} e(G[S]) \le \lfloor a(k-a)_+/2 \rfloor \le \lfloor n^2/36 \rfloor$ for *every* 3-colorable TF graph (zero extra hypotheses), automatic $n/10 < |C_i| < 2n/5$ from $(\star)$ alone, and tight quantile-degree caps.
   - **Theorem 7 (Exact Finite Quantile-Variance Bound & Unconditional Harmonic Form):** 5-line proof of $Q \le \max\bigl(\frac{p(M\mu - s_2)}{M-\mu},\, \mu - \frac{(1-p)s_2}{\mu}\bigr) = p\mu - \min\bigl(\frac{p}{M-\mu}, \frac{1-p}{\mu}\bigr)\sigma^2$ and unconditional zero-case-split $Q(p\mu + (1-p)(M-\mu)) \le p^2\mu^2 + p(1-p)(M\mu - s_2)$, yielding exact **degree-5** flag polynomials `F1_var` and `Xu_var` (100% exact on $C_5$, Petersen, and $C_6$ with zero sorting).
   - **Theorem 8 (Non-Separability Double-Cover & Saturated $e(R_u) = 0$ Component Rigidity):** Exact identity $\sum_{u \in A} e(R_u) = \sum_{xy \in E(B,C)}(a - d_A(x) - d_A(y)) \ge 0$, 5-line 5-set double-cover ruling out any $S$-separable $G[B, C]$ when $\alpha < 2n/5$, and full $e(R_u) = 0$ component rigidity ($m = 0, 1 \implies \alpha \ge 2n/5$ for arbitrary $B_0, C_0$; $m = 2, B_0 = C_0 = \emptyset \implies \alpha \ge 2n/5$; sharp $\alpha \ge 4n/11$ covers for $m = 2$ with $B_0, C_0 \ne \emptyset$ and $m = 3$).
   - **Theorem 9 (Exact Finite Multilinear Fractional-Cut Lemma):** For every $x \in [0, 1]^V$, $e(x) + e(\mathbf{1} - x) \ge \max\bigl(D_2(G), \frac{4|x|-n}{n}E_0, \frac{3n-4|x|}{n}E_0\bigr)$, giving exact degree-5 `S_codeg(u)` cuts.
2. **Sharp Closure Conjecture (Door 1) & Complete Flag-Algebra SDP Diagnosis (Door 2):**
   - **Door 1:** Across all adversarial weighted/unweighted SA, 5,600 TF Cayley graphs ($n \le 48$), Kneser-3-colorable graphs ($n \le 120$), and saturated $e(R_u) = 0$ models, the minimal 2-family sorted bound **$\min(\mathrm{F1}_{\mathrm{sort}}, X_u) \le n^2/50$** held universally with 0 exceptions (and zero-sorting `min(F1_var, Xu_var, 2v)` dropped to `0.019920 < 0.02000` at `cap = 0.39`).
   - **Door 2 (Clarabel Interior-Point Flag-Algebra SDPs, $N = 4, 5, 6$):**
     - **100% Unconditional 3-colored $N = 6$ SDP (`1647` non-$S_3$ vars, `106` PSD blocks, `2231` verified rows):** proves **`c* ∈ [0.02720, 0.02750]`**, strictly beating the universal $1/36 = 0.02778$ barrier via an **independently verified, strictly positive-definite Farkas dual certificate** at `c = 0.02750` (`min_eig(Q_b) = +6.19`, `max_g cert_g = -29.51` across all 1,647 graphs; rational rounding trivial!).
     - **6-colored $N = 5$ SDP (`1526` mod-$S_3$ vars, `43` PSD blocks, killing $(C_6, \{0,3,1\})$):** exact `clarabel` optimum `primal = dual = 0.028152`.
     - **Diagnostic 3-colored $N = 5$ & $N = 6$ with Theorem 7 `Xu_var`/`Yu_var`/`F1_var` + `v2t_sd` + `s1_t`:** $N = 5$ `ALL4` gives exact `c* = 0.022761` (beating Razborov's $27/1024 = 0.02637$); $N = 6$ `ALL4` gives `c* ∈ [0.02240, 0.02280]`, and even full rooted-2-flag `DIAG_FULL` remains feasible at `c = 0.0220` (`cap = 0.40`) and `c = 0.0210` (`cap = 0.39`).
     - **Exact Structural Barrier Identified:** The surviving $N = 6$ primal flag vector is a nearly balanced pseudo-graph with `|C_i| ≈ [0.346, 0.334, 0.319]`, `e(G) ≈ 0.161`, average degree `d ≈ 0.322`, and `E[e(R_u)] ≈ 0.011` — completely insensitive to `|C_i|, d(u) <= 0.39` (huge `+0.05` slack!). Closing the final `0.022 -> 0.020` gap therefore cannot be achieved by 3-colored degree-6 averaged relaxations alone: it requires *either* **exact sorted-quantile proofs** ($\min(\mathrm{F1}_{\mathrm{sort}}, X_u) \le n^2/50$) *or* encoding **mixed-color independent sets** $\alpha(G) < 2n/5$ / exact optimal sparse halves $S^*$ at 6-colored $N \ge 6$.

---

## Preliminaries (Standard Averaging Lemma)

**Lemma 0 (Bipartite/Independent-Extension Averaging).** Let $G = (V, E)$ satisfy $(\star)$ on even $n = 2k$ vertices. Let $X, Y \subseteq V$ be disjoint, with $Y$ an independent set, $|X| < k$, and $|X| + |Y| \ge k$. Set $r := k - |X| \in [1, |Y|]$. Then
$$|Y| \, e(X) + r \, e(X, Y) > |Y| \, E_0 = |Y| \frac{n^2}{50}.$$
In particular, if $X$ is also an independent set ($e(X) = 0$), then $50 (k - |X|) e(X, Y) > |Y| n^2$.

*Proof.* For every $S \in \binom{Y}{r}$, $|X \cup S| = k$, so $(\star)$ gives $e(X \cup S) > E_0$. Since $Y$ is independent, $e(X \cup S) = e(X) + e(X, S)$. Summing over all $\binom{|Y|}{r}$ subsets $S \in \binom{Y}{r}$ and dividing by $\binom{|Y|}{r}$ (each $y \in Y$ appears in $\binom{|Y|-1}{r-1} = \frac{r}{|Y|}\binom{|Y|}{r}$ subsets) yields $e(X) + \frac{r}{|Y|} e(X, Y) > E_0$. $\square$

---

## Theorem 1 (Sharp Color-Class Lower Bound)

**Theorem 1.** Let $G = (V, E)$ be a graph on $n$ vertices with $\alpha(G) < 2n/5$. For every proper 3-coloring $V = C_0 \sqcup C_1 \sqcup C_2$ and every $i \in \{0, 1, 2\}$,
$$5 |C_i| > n \qquad (|C_i| > 0.20 n).$$

*Proof.* Let $\{j, \ell\} = \{0, 1, 2\} \setminus \{i\}$. Since $C_j$ and $C_\ell$ are independent sets, $5 |C_j| < 2n$ and $5 |C_\ell| < 2n$. Because $|C_i| + |C_j| + |C_\ell| = n$,
$$5 |C_i| = 5n - 5|C_j| - 5|C_\ell| > 5n - 2n - 2n = n. \qquad \square$$

*Sharpness.* Exact at the balanced $C_5$ blowup, whose 3-coloring has class sizes $(2n/5, 2n/5, n/5)$.

---

## Theorem 2 (Exact 3-Colorable Subgraph Edge Potential $F_3(N)$)

**Theorem 2.** Let $G = (V, E)$ be a 3-colorable graph on even $n = 2k \ge 12$ vertices satisfying $(\star)$ and $\alpha(G) < 2n/5$. Let $H = G[W]$ be any induced subgraph on $N = |W| = k + u$ vertices with $1 \le u \le k$. Then:
1. If $4N < 3n$ (in fact whenever $u < k$ and $2(n + u)^2 \le 3(n - u)(n + 2u)$, i.e., $N \le \frac{7 + \sqrt{33}}{16} n \approx 0.7965 n$):
   $$50 (n - u)^2 e(H) > (n + u)^2 n^2 \qquad \Longleftrightarrow \qquad e(H) > \frac{n^2}{50}\left(\frac{n + u}{n - u}\right)^{\!2} = \frac{n^2}{50}\left(\frac{2N + n}{3n - 2N}\right)^{\!2}.$$
2. In full generality for all $1 \le u \le k$:
   $$e(H) > \begin{cases} \dfrac{n^2}{50}\left(\dfrac{n + u}{n - u}\right)^{\!2} & \text{if } 4N < 3n, \\[8pt] \min\!\left(\dfrac{n^2}{50}\left(\dfrac{n + u}{n - u}\right)^{\!2},\; \dfrac{3 N n^2}{25(3n - 2N)}\right) & \text{if } 4N \ge 3n \text{ and } u < k, \\[8pt] \dfrac{3 n^2}{25} & \text{if } u = k \text{ (i.e. } N = n\text{)}. \end{cases}$$

*(Note: Theorem 2 does not even require triangle-freeness beyond $\alpha(G) < 2n/5$!)*

*Proof.* Restrict a 3-coloring of $G$ to $W = A \sqcup B \sqcup C$ and relabel so that $a := |A| \ge b := |B| \ge c := |C| \ge 0$, with $a + b + c = N = k + u$. Because $A$ is an independent set of $G$, $5a < 2n = 4k$, hence $a < k$ and $k - a \ge 1$. Write $x := e(B, C)$, $y := e(A, C)$, $z := e(A, B)$, so $e(H) = x + y + z$, and $E_0 = n^2/50$. Note that if $u = k$ ($N = n$), then $b + c = 2k - a > k$, so only Case A occurs. In Cases B, C, D below, $b + c < k$, which implies $a = k + u - (b + c) > u$, hence $u < a < k$, $k - u \ge 1$, and $n - u = 2k - u > k > 0$.

We split into four exhaustive cases according to which of the pairwise sums $b + c \le a + c \le a + b$ are at least $k$:

**Case A: $b + c \ge k$.**
Since $a \ge b \ge c$, we have $2a \ge b + c \ge k$, so $2N = 2a + 2(b + c) \ge 3k$ (hence $4N \ge 3n$ always in Case A). Also $c \ge 1$ (if $c = 0$ then $b = b + c \ge k$, contradicting $b \le a < k$) and $3k - N \ge k > 0$. Since $a + b \ge a + c \ge b + c \ge k$ and $b \le a < k$, Lemma 0 applied to $(A, B)$, $(A, C)$, and $(B, C)$ gives:
$$z > \frac{b}{k - a} E_0, \qquad y > \frac{c}{k - a} E_0, \qquad x > \frac{c}{k - b} E_0.$$
Hence $y + z > \frac{N - a}{k - a} E_0$. For $x$, since $b \ge \frac{N - a}{2}$ and $c = N - a - b$, we have the identity
$$\frac{N - a - b}{k - b} - \frac{N - a}{2k - N + a} = \frac{(2b - (N - a))(N - a - k)}{(k - b)(2k - N + a)} = \frac{(b - c)(b + c - k)}{(k - b)(2k - N + a)} \ge 0.$$
Thus
$$\frac{e(H)}{E_0} > \frac{N - a}{k - a} + \frac{N - a}{2k - N + a}.$$
Setting $L := 3k - N > 0$ and $\delta := a - N/3 \ge 0$ (since $3a \ge a + b + c = N$), direct expansion gives the exact polynomial identity
$$(3k - N)\bigl[(N - a)(2k - N + a) + (N - a)(k - a)\bigr] - 3N(k - a)(2k - N + a) = (3k - N)(2N - 3k)\delta + 3N\delta^2 \ge 0,$$
where we used $2N - 3k \ge 0$ and $\delta \ge 0$. Dividing by $(3k - N)(k - a)(2k - N + a) > 0$ gives
$$e(H) > \frac{3N}{3k - N} E_0 = \frac{3 N n^2}{25(3n - 2N)}.$$

**Case B: $b + c < k \le a + c$.**
Here $a + b \ge a + c \ge k > b + c$. Note $c \ge 1$ (if $c = 0$ then $a = a + c \ge k$, impossible) and $b = N - (a + c) \le N - k = u$. Since $c \le b \le u$, we obtain $a = k + u - b - c \ge k - u$, so $t := k - a$ satisfies $1 \le t \le u < k$.
Applying Lemma 0 to $(A, B)$, $(A, C)$, and $(B \cup C, A)$ (with $k - (b + c) = a - u \in [1, a - 1]$ since $b + c < k$ and $u \ge 1$) gives:
$$z > \frac{b}{k - a} E_0, \qquad y > \frac{c}{k - a} E_0, \qquad a x + (a - u)(y + z) > a E_0.$$
Dividing the third inequality by $a$ and adding $\frac{u}{a}(y + z)$:
$$e(H) = x + y + z > E_0 + \frac{u}{a}(y + z) > \left(1 + \frac{u(b + c)}{a(k - a)}\right) E_0 = \left(1 + \frac{u(u + t)}{t(k - t)}\right) E_0,$$
where we used $b + c = N - a = u + t$. Write $r := u/k \in (0, 1)$.

- *Subcase B1: $r \le 3/5$ (i.e. $5u \le 3k$, which covers all $4N < 3n$ since $4N < 3n \iff u < k/2 < 3k/5$).*
  We claim $1 + \frac{u(u + t)}{t(k - t)} \ge \left(\frac{2k + u}{2k - u}\right)^2 = 1 + \frac{8ku}{(2k - u)^2}$. Clearing positive denominators $t(k - t)(2k - u)^2$ and cancelling $u > 0$, this is equivalent to
  $$Q_1(t) := 8 k t^2 - (4k^2 + 4ku - u^2) t + u(2k - u)^2 \ge 0 \qquad \forall t \in (0, u].$$
  - If $r \le 3/10$: the vertex $t_0 = \frac{4k^2 + 4ku - u^2}{16k}$ satisfies $16k(t_0 - u) = k^2(4 - 12r - r^2) \ge k^2(4 - 3.6 - 0.09) = 0.31 k^2 > 0$, so $Q_1$ is strictly decreasing on $(0, u]$ and $Q_1(t) \ge Q_1(u) = 2u^3 > 0$.
  - If $3/10 \le r \le 3/5$: write $r = \frac{3}{10}(1 - s) + \frac{3}{5} s$ with $s \in [0, 1]$. The negated discriminant of $Q_1$ expands in the Bernstein basis on $s \in [0, 1]$ as
    $$-\frac{\Delta_{Q_1}}{k^4} = \frac{32r(2 - r)^2 - (4 + 4r - r^2)^2}{1} = \frac{16319}{10000}(1-s)^4 + \frac{70276}{5000}s(1-s)^3 + \frac{58314}{2500}s^2(1-s)^2 + \frac{15076}{1250}s^3(1-s) + \frac{719}{625}s^4 > 0,$$
    every Bernstein coefficient being strictly positive. Thus $\Delta_{Q_1} < 0$ and $Q_1(t) > 0$ for all $t \in \mathbb{R}$.

  Hence $e(H) > \left(\frac{2k + u}{2k - u}\right)^2 E_0 = \frac{n^2}{50}\left(\frac{n + u}{n - u}\right)^2$.

- *Subcase B2: $3/5 \le r < 1$ (note here $N = k + u \ge \frac{8}{5}k = \frac{4}{5}n > \frac{3}{4}n$).*
  We claim $1 + \frac{u(u + t)}{t(k - t)} \ge \frac{3N}{3k - N} = \frac{3(k + u)}{2k - u} = 1 + \frac{k + 4u}{2k - u}$. Clearing positive denominators $t(k - t)(2k - u)$, this is equivalent to
  $$Q_2(t) := (k + 4u) t^2 - (k + u)^2 t + u^2(2k - u) \ge 0.$$
  Writing $r = \frac{3}{5}(1 - s) + s$ with $s \in [0, 1]$, the negated discriminant of $Q_2$ has strictly positive Bernstein expansion:
  $$-\frac{\Delta_{Q_2}}{k^4} = 4r^2(1 + 4r)(2 - r) - (1 + r)^4 = \frac{188}{625}(1-s)^4 + \frac{632}{125}s(1-s)^3 + \frac{1104}{75}s^2(1-s)^2 + \frac{72}{5}s^3(1-s) + 4 s^4 > 0.$$
  Hence $\Delta_{Q_2} < 0$, so $Q_2(t) > 0$ for all $t \in \mathbb{R}$, giving $e(H) > \frac{3N n^2}{25(3n - 2N)}$.

**Case C: $a + c < k \le a + b$.**
Here $b \ge k - a \ge 1$, $t := a + b$ satisfies $k \le t \le 2a < 2k$, and $k - (a + c) = b - u \in [1, b - 1]$ and $k - (b + c) = a - u \in [1, a - 1]$ (valid even if $c = 0$). Applying Lemma 0 to $(A, B)$, $(A \cup C, B)$, and $(B \cup C, A)$ gives:
1. $z > \frac{b}{k - a} E_0$,
2. $b y + (b - u)(x + z) > b E_0$,
3. $a x + (a - u)(y + z) > a E_0$.

Adding (2) and (3) directly makes the coefficients of $x$ and $y$ identically equal to $t - u \ge k - u \ge 1$:
$$(t - u)(x + y) + (t - 2u) z > t E_0 \implies x + y + z > \frac{t}{t - u} E_0 + \frac{u}{t - u} z.$$
For (1), since $a \ge b$ and $t = a + b \ge k$,
$$\frac{b}{k - a} - \frac{t}{2k - t} = \frac{2b k - b t - t k + a t}{(k - a)(2k - t)} = \frac{(a - b)(t - k)}{(k - a)(2k - t)} \ge 0 \implies z > \frac{t}{2k - t} E_0.$$
Substituting into the previous inequality and setting $S(t) := t(2k + u - t)$:
$$\frac{e(H)}{E_0} > \frac{t}{t - u} + \frac{u t}{(t - u)(2k - t)} = \frac{t(2k + u - t)}{(t - u)(2k - t)} = \frac{S(t)}{S(t) - 2ku} = 1 + \frac{2ku}{S(t) - 2ku}.$$
Since $(t - u)(2k - t) > 0$, we have $S(t) - 2ku > 0$. By AM-GM (i.e., $4 S(t) = (2k + u)^2 - (2t - 2k - u)^2 \le (2k + u)^2$),
$$0 < S(t) - 2ku \le \frac{(2k + u)^2}{4} - 2ku = \frac{(2k - u)^2}{4},$$
and therefore
$$\frac{e(H)}{E_0} > 1 + \frac{8ku}{(2k - u)^2} = \left(\frac{2k + u}{2k - u}\right)^{\!2} = \left(\frac{n + u}{n - u}\right)^{\!2}.$$

**Case D: $a + b < k$.**
Here $b + c \le a + c \le a + b < k$, so $c = k + u - (a + b) \ge u + 1 \ge 2$, and $a - u, b - u, c - u \ge 1$. Applying Lemma 0 to $(A \cup B, C)$, $(A \cup C, B)$, and $(B \cup C, A)$ gives:
$$c z + (c - u)(x + y) > c E_0, \qquad b y + (b - u)(x + z) > b E_0, \qquad a x + (a - u)(y + z) > a E_0.$$
Adding all three inequalities gives $(a + b + c - 2u)(x + y + z) > (a + b + c) E_0$, i.e. $(k - u) e(H) > (k + u) E_0$. Since
$$\frac{k + u}{k - u} - \left(\frac{2k + u}{2k - u}\right)^{\!2} = \frac{2u^3}{(k - u)(2k - u)^2} > 0,$$
we obtain $e(H) > \left(\frac{n + u}{n - u}\right)^2 E_0$. This completes all four cases. $\square$

---

## Theorem 3 (Sharp 3-Colorable Bipartite-Deletion Bound: $4050 \, D_2(G) > 121 \, n^2$)

**Theorem 3.** Let $G = (V, E)$ be a 3-colorable, triangle-free graph on even $n = 2k \ge 12$ vertices satisfying $(\star)$ and $\alpha(G) < 2n/5$. Then for every subset $A \subseteq V$,
$$4050 \cdot \bigl(e(G[A]) + e(G[A^c])\bigr) > 121 \, n^2 \qquad \left(D_2(G) > \frac{121}{4050} n^2 \approx 0.02987654 \, n^2\right).$$

*Proof.* Set $B := A^c$. By symmetry assume $|A| \ge |B|$, so $|A| = k + r$ and $|B| = k - r$ for some integer $r \in [0, k]$.

- **Case 0: $r = 0$.** Then $|A| = |B| = k$, so $(\star)$ gives $e(G[A]) + e(G[B]) > \frac{n^2}{50} + \frac{n^2}{50} = \frac{n^2}{25} > \frac{121}{4050} n^2$.
- **Case 1: $10 r \ge n$ (i.e., $r \ge n/10$, $|A| \ge 3n/5$).**
  Apply Theorem 2 to $H = G[A]$ ($N = k + r$, $u = r$):
  - If $u = k$: $e(G[A]) > \frac{3}{25} n^2 = \frac{486}{4050} n^2 > \frac{121}{4050} n^2$.
  - If $u < k$: since $r \ge n/10$, $\frac{n + r}{n - r} = -1 + \frac{2n}{n - r} \ge \frac{11}{9}$, so $\frac{n^2}{50}\left(\frac{n + r}{n - r}\right)^2 \ge \frac{121}{4050} n^2$. And if $4N \ge 3n$, then $\frac{3N}{25(3n - 2N)} \ge \frac{3(3n/4)}{25(3n/2)} = \frac{3}{50} = \frac{243}{4050} > \frac{121}{4050}$.
  Thus $4050 \, e(G[A]) > 121 n^2$.
- **Case 2: $1 \le r$ and $10 r < n$.**
  Define $A_1 := \{v \in A : 2 d_B(v) > |B|\}$ and $A_0 := A \setminus A_1 = \{v \in A : 2 d_B(v) \le |B|\}$.
  Because $G$ is triangle-free, $A_1$ is an **independent set** (if $v, w \in A_1$ were adjacent, $N_B(v) \cap N_B(w) = \emptyset$, contradicting $d_B(v) + d_B(w) > |B|$). Hence $|A_1| \le \alpha(G) < 2n/5 < k$, so $r_1 := k - |A_1| \ge 1$ and $a_0 := |A_0| = |A| - |A_1| = r + r_1 \ge 2$.
  - *Subcase 2a: $\alpha(G[A_0]) \ge r$.* Pick an independent set $S \subseteq A_0$ of size $r$. Then $|B \cup S| = k$, $e(S) = 0$, and $2 e(B, S) = \sum_{v \in S} 2 d_B(v) \le r |B| = r(k - r)$, so $(\star)$ yields
    $$e(G[B]) > \frac{n^2}{50} - \frac{r(n - 2r)}{4}.$$
    Also $4|A| = 2n + 4r < 3n$ (since $10r < n$), so Theorem 2 on $G[A]$ gives $e(G[A]) > \frac{n^2}{50}\left(\frac{n + r}{n - r}\right)^2$. Setting $x := r/n \in (0, 1/10)$, direct expansion gives the exact polynomial identity
    $$8100 (1 - x)^2 \left[\frac{1}{50}\left(\frac{1 + x}{1 - x}\right)^{\!2} + \frac{1}{50} - \frac{x(1 - 2x)}{4} - \frac{121}{4050}\right] = (1 - 10x)\bigl((82 - 721 x) + x^2(972 - 405 x)\bigr).$$
    For $x \in (0, 1/10)$ we have $1 - 10x > 0$, $82 - 721x > 9.9 > 0$, and $972 - 405x > 931 > 0$, so the RHS is strictly positive. Hence $4050 (e(G[A]) + e(G[B])) > 121 n^2$.
  - *Subcase 2b: $\alpha(G[A_0]) < r$.* Since $a_0 \ge 2$, $A_0$ is nonempty, so $1 \le \alpha(G[A_0]) < r$ (hence $r \ge 2$ and $\alpha(G[A_0]) \le r - 1$). Because $G[A_0]$ is 3-colorable, $A_0$ is covered by 3 independent sets each of size at most $\alpha(G[A_0]) \le r - 1$, so $a_0 \le 3(r - 1) < 3r$. Since $a_0 = r + r_1$, this gives $r_1 = a_0 - r < 2r$, hence $2 a_0 = 2r + 2 r_1 > 3 r_1$.
    Now average $e(G[A_1 \cup S])$ over all $S \in \binom{A_0}{r_1}$ (note $1 \le r_1 < a_0$): since $A_1$ is independent,
    $$\frac{n^2}{50} < \frac{r_1}{a_0} e(A_1, A_0) + \begin{cases} 0 & (r_1 = 1) \\ \frac{r_1(r_1 - 1)}{a_0(a_0 - 1)} e(G[A_0]) & (r_1 \ge 2) \end{cases} \;\le\; \frac{r_1}{a_0}\bigl(e(A_1, A_0) + e(G[A_0])\bigr) = \frac{r_1}{a_0} e(G[A]).$$
    Multiplying by $100 a_0$: $100 r_1 e(G[A]) > 2 a_0 n^2 > 3 r_1 n^2$, so $100 e(G[A]) > 3 n^2$, hence $4050 e(G[A]) > 121.5 n^2 > 121 n^2$. $\square$

---

## Theorem 4 (4-Case Neighborhood-Complement Bound & Exact Petersen-Threshold Elimination)

**Theorem 4.** Let $G = (V, E)$ be a 3-colorable graph on even $n = 2k \ge 12$ vertices satisfying $(\star)$ and $\alpha(G) < 2n/5$. Let $V = A \sqcup B \sqcup C$ be any proper 3-coloring ($|A| = a, |B| = b, |C| = c$), and let $I \subseteq B \cup C$ be **any** independent set of size $t := |I|$. Then $t < k$ and
$$50 (k - t) \, e(B, C) > (n - a - t) n^2 \qquad \Longleftrightarrow \qquad e(B, C) > \left(1 + \frac{k - a}{k - t}\right)\frac{n^2}{50}.$$
In particular, if $G$ is triangle-free, this holds with $I = N(u)$ ($t = d(u)$) for every $u \in A$.

*Proof.* Since $A$ and $I$ are independent sets, $a < 2n/5 < k$ and $t < 2n/5 < k$, so $k - a \ge 1$ and $k - t \ge 1$. Partition $I = B_1 \sqcup C_1$ where $B_1 := I \cap B$, $C_1 := I \cap C$, and set $B_0 := B \setminus B_1$, $C_0 := C \setminus C_1$. Because $I$ is independent, $e(B_1, C_1) = 0$. Also $|B_0| + |C_0| = b + c - t = n - a - t > 0$ (since $b + c = n - a > k > t$).

We check the four cases for $b + |C_1|$ and $c + |B_1|$ relative to $k$:

1. **$b + |C_1| \ge k$ and $c + |B_1| \ge k$.**
   Here $|I| + |B_0| = b + |C_1| \ge k$ and $|I| + |C_0| = c + |B_1| \ge k$. Since $I$ and $B_0 \subseteq B$ are disjoint independent sets, and $e(I, B_0) = e(C_1, B_0)$ (as $B_1 \cup B_0 \subseteq B$ is independent), Lemma 0 gives $50(k - t) e(B_0, C_1) > |B_0| n^2$. Symmetrically on $(I, C_0)$, $50(k - t) e(B_1, C_0) > |C_0| n^2$. Since $e(B, C) \ge e(B_0, C_1) + e(B_1, C_0)$, adding gives
   $$50(k - t) e(B, C) > (|B_0| + |C_0|) n^2 = (n - a - t) n^2.$$

2. **$b + |C_1| \ge k$ and $c + |B_1| < k$.**
   From $(I, B_0)$ as in Case 1, $|B_0| \ge k - t \ge 1$ and $50(k - t) e(B_0, C_1) > |B_0| n^2$.
   Next apply Lemma 0 to $X := B_1 \cup C$ and $Y := B_0$ (disjoint, $B_0$ independent, $|X| = c + |B_1| < k$, $|X| + |Y| = b + c = n - a > k$, $r_2 := k - |X| \in [1, |B_0| - 1]$): since $e(X) = e(B_1, C) = e(B, C) - e(B_0, C)$ and $e(X, B_0) = e(C, B_0) = e(B_0, C)$, we get
   $$|B_0|\bigl(e(B, C) - e(B_0, C)\bigr) + r_2 \, e(B_0, C) > |B_0| \frac{n^2}{50}.$$
   Since $|B_0| - r_2 = (b - |B_1|) - (k - c - |B_1|) = b + c - k = k - a \ge 1$, this rearranges to
   $$50(k - a) e(B_0, C) < |B_0|\bigl(50 e(B, C) - n^2\bigr).$$
   Because $e(B_0, C_1) \le e(B_0, C)$, multiplying the first inequality by $(k - a) > 0$ and the second by $(k - t) > 0$ gives
   $$|B_0|(k - a) n^2 < 50(k - t)(k - a) e(B_0, C_1) \le 50(k - t)(k - a) e(B_0, C) < |B_0|(k - t)\bigl(50 e(B, C) - n^2\bigr).$$
   Cancelling $|B_0| > 0$ gives $(k - a) n^2 < (k - t)(50 e(B, C) - n^2)$, i.e. $50(k - t) e(B, C) > (2k - a - t) n^2 = (n - a - t) n^2$.

3. **$b + |C_1| < k$ and $c + |B_1| \ge k$.** Identical to Case 2 upon swapping $B$ and $C$.

4. **$b + |C_1| < k$ and $c + |B_1| < k$.**
   Then $|B_0| = b + c - (c + |B_1|) > k - a \ge 1$ and $|C_0| > k - a \ge 1$. Applying the exact same step from Case 2 to $(B_1 \cup C, B_0)$ and $(B \cup C_1, C_0)$ yields
   $$50(k - a) e(B_0, C) < |B_0|(50 e(B, C) - n^2), \qquad 50(k - a) e(B, C_0) < |C_0|(50 e(B, C) - n^2).$$
   Because $e(B_1, C_1) = 0$, we have $e(B, C) = e(B_0, C_1) + e(B_1, C_0) + e(B_0, C_0) \le e(B_0, C) + e(B, C_0)$. Adding the two inequalities gives
   $$50(k - a) e(B, C) < (|B_0| + |C_0|)(50 e(B, C) - n^2) = (n - a - t)(50 e(B, C) - n^2),$$
   which rearranges to $(n - a - t) n^2 < 50\bigl((n - a - t) - (k - a)\bigr) e(B, C) = 50(k - t) e(B, C)$. $\square$

### Corollary 4.1 (Exact Degree Ceiling per Color Class)
Under the hypotheses of Theorem 4 with $G$ triangle-free, since $e(B, C) > n^2/50$, every $u \in A$ satisfies
$$d(u) < k - \frac{(k - a) n^2}{50 e(B, C) - n^2}.$$
*Sharpness:* Exact equality on both Petersen ($a = 0.4n, e(B, C) = 0.03n^2 \implies d(u) \le 0.30n$) and $C_5$ ($a = 0.4n, e(B, C) = 0.04n^2 \implies d(u) \le 0.40n$).

### Corollary 4.2 (Exact Petersen-Threshold Beaten for Every Color Pair)
**Corollary 4.2.** Under the hypotheses of `H1` (in fact for every 3-colorable, triangle-free graph on even $n \ge 12$ vertices satisfying $(\star)$ and $\alpha(G) < 2n/5$), every proper 3-coloring $V = A \sqcup B \sqcup C$ satisfies
$$100 \, e(A, B) > 3 n^2, \qquad 100 \, e(A, C) > 3 n^2, \qquad 100 \, e(B, C) > 3 n^2.$$

*Proof.* By symmetry it suffices to prove $100 \, e(B, C) > 3 n^2$. Suppose for contradiction that $100 \, e(B, C) \le 3 n^2$. For every vertex $u \in A$, Theorem 4 with $I = N(u)$ ($t = d(u) < k$) gives
$$2(n - a - d(u)) n^2 < 100 (k - d(u)) e(B, C) \le 3 (k - d(u)) n^2.$$
Dividing by $n^2 > 0$ and using $2k = n$:
$$4n - 4a - 4 d(u) < 3n - 6 d(u) \implies 2 d(u) < 4a - n \qquad (\forall u \in A).$$
If $4a \le n$, then (since $a = |A| \ge 1$ by Theorem 1) picking any $u \in A$ gives $2 d(u) < 0$, contradiction. Hence $4a > n$. Summing $2 d(u) < 4a - n$ over all $a$ vertices $u \in A$ yields
$$2\bigl(e(A, B) + e(A, C)\bigr) < a (4a - n).$$
On the other hand, since $a + b = n - c > n - 2n/5 > k$ and $a + c = n - b > k$, Lemma 0 on $(A, B)$ and $(A, C)$ gives $50(k - a) e(A, B) > b n^2$ and $50(k - a) e(A, C) > c n^2$. Adding these gives $25(n - 2a)\bigl(e(A, B) + e(A, C)\bigr) > (n - a) n^2$, so
$$2(n - a) n^2 < 25(n - 2a) \cdot 2\bigl(e(A, B) + e(A, C)\bigr) < 25(n - 2a) a(4a - n).$$
However, we have the exact polynomial identity
$$2(n - a) n^2 - 25(n - 2a) a(4a - n) = (2n - 5a)\bigl(8a(2n - 5a) + n(n - 2a)\bigr).$$
Since $0 < 5a < 2n$, we have $2n - 5a > 0$ and $n - 2a > 0$, so the RHS is strictly positive — contradiction! $\square$

### Corollary 4.3 (Exact Petersen-Homomorphism Elimination)
**Corollary 4.3.** No graph $G$ on $n \ge 1$ vertices with $\alpha(G) < 2n/5$ admits a graph homomorphism $\varphi : G \to P$ into the Petersen graph $P = \mathrm{KG}(5, 2)$.

*Proof.* For each $i \in \{1, 2, 3, 4, 5\}$, the star $S_i = \{\{i, j\} : j \ne i\}$ is an independent set in $P$, so $\varphi^{-1}(S_i)$ is an independent set in $G$, hence $5 |\varphi^{-1}(S_i)| < 2n$. Since every vertex $\{i, j\} \in V(P)$ belongs to exactly two stars ($S_i$ and $S_j$), summing over $i = 1, \dots, 5$ gives
$$10 n = 5 \sum_{i=1}^5 |\varphi^{-1}(S_i)| < 5 \cdot 2n = 10 n,$$
a contradiction. $\square$

---

## Theorem 5 (Exact Fractional Rounding Lemma & Triangle-Free $A \cup N_B(w)$ Coupling)

**Theorem 5a (Exact Fractional Rounding).** For any simple graph $G = (V, E)$ on even $n = 2k$ vertices,
$$\min_{\substack{S \subseteq V \\ |S| = k}} e(G[S]) = \min_{\substack{x \in [0, 1]^V \\ \sum_{v \in V} x_v = k}} \sum_{uv \in E} x_u x_v.$$

*Proof.* The $\ge$ direction is immediate by taking $x = \mathbf{1}_S$. For $\le$, pick an optimal $x \in [0, 1]^V$ minimizing the number of fractional coordinates $v$ with $0 < x_v < 1$. If there are two distinct fractional coordinates $u, v$, consider $x(t)$ replacing $(x_u, x_v)$ by $(x_u + t, x_v - t)$ on the interval $[-\min(x_u, 1 - x_v),\, \min(1 - x_u, x_v)]$. The objective $f(t) = \sum_{ij \in E} x(t)_i x(t)_j$ is quadratic in $t$ with leading coefficient $-\mathbf{1}[uv \in E] \le 0$ (concave), so its minimum is attained at an endpoint where one of $x_u, x_v$ enters $\{0, 1\}$, strictly reducing the number of fractional coordinates. Since $\sum_v x_v = k \in \mathbb{Z}$, at most one fractional coordinate forces zero fractional coordinates, so $x = \mathbf{1}_S$ with $|S| = k$. $\square$

**Theorem 5b (Triangle-Free $A \cup N_B(w)$ Degree Coupling).** In a 3-colorable triangle-free graph $G = (A, B, C)$ on even $n = 2k$ vertices satisfying $(\star)$ and $\alpha(G) < 2n/5$, for every vertex $w \in C$:
- If $d_B(w) \ge k - a$, then
  $$d_A(w) < a - \frac{n^2}{50(k - a)}.$$
- In general (for all $w \in C$ with $d_B(w) < k - a$),
  $$(a + b - k) \, d_B(w)(a - d_A(w)) + (k - a - d_B(w)) \, e(A, B) > (b - d_B(w)) \frac{n^2}{50}.$$

*Proof.* By triangle-freeness, $e(N_A(w), N_B(w)) = 0$, so every $v \in N_B(w)$ has $d_A(v) \le a - d_A(w)$, hence $e(A, N_B(w)) \le d_B(w)(a - d_A(w))$.
- If $d_B(w) \ge k - a$, apply Lemma 0 to the disjoint independent sets $A$ and $N_B(w)$: $\frac{n^2}{50} < \frac{k - a}{d_B(w)} e(A, N_B(w)) \le (k - a)(a - d_A(w))$, giving $d_A(w) < a - \frac{n^2}{50(k - a)}$.
- If $d_B(w) < k - a$, set $X = A \cup N_B(w)$ and $Y = B \setminus N_B(w)$ ($|Y| = b - d_B(w) > a + b - k \ge 1$, $r = k - a - d_B(w) \in [1, |Y| - 1]$). By Lemma 0, $|Y| e(A, N_B(w)) + r (e(A, B) - e(A, N_B(w))) > |Y| E_0$. Since $|Y| - r = a + b - k > 0$, substituting $e(A, N_B(w)) \le d_B(w)(a - d_A(w))$ gives the second inequality. $\square$

*Note:* Theorem 5b is tight at both $C_5$ and Petersen ($a = 0.4n \implies d_A(w) \le 0.2n$) and directly eliminates Andrásfai graphs $A_3$ ($n=8, a=3, k-a=1, d_B(w)=1, d_A(w)=2 > 3 - 64/50 = 1.72$) and $A_4, A_5$ without Chen-Jin-Koh.

---

## Theorem 6 (Exact Finite Quantile Bound: Universal $n^2/36$ Bound & Automatic $|C_i| < 2n/5$)

**Theorem 6 (Discrete Triangle-Free Quantile Pairing).** Let $G = (V, E)$ be a triangle-free graph on even $n = 2k$ vertices with a proper 3-coloring $V = A \sqcup B \sqcup C$ ($|A| = a, |B| = b, |C| = c$, $a + b + c = 2k$). Suppose $\alpha(G) \le k$ (hence $a, b, c \le k$, and assume $a < k$). Let $q := k - a > 0$, let $B_{\mathrm{low}} \subseteq B$ and $C_{\mathrm{low}} \subseteq C$ be the $q$ vertices of $B$ and $C$ with smallest $A$-degrees $d_A(x)$, and let $d_q^{(B)}$ and $d_q^{(C)}$ be the $q$-th smallest $A$-degrees in $B$ and $C$, respectively. Then:
$$e(A \cup B_{\mathrm{low}}) + e(A \cup C_{\mathrm{low}}) \;\le\; a(k - a) - \bigl(d_q^{(B)} + d_q^{(C)} - a\bigr)_+ \bigl(k - \alpha(G)\bigr) \;\le\; a(k - a).$$

*Proof.* Note first that $b = 2k - a - c \ge k - a = q$ and $c \ge q$, so $B_{\mathrm{low}}$ and $C_{\mathrm{low}}$ are well-defined $q$-subsets and $|A \cup B_{\mathrm{low}}| = |A \cup C_{\mathrm{low}}| = k$.

**Step 1 (Pointwise triangle-free independent sets).** For every integer $t \in \{0, 1, \dots, a - 1\}$, set
$$B_{>t} := \{x \in B : d_A(x) \ge t + 1\}, \qquad C_{\ge a - t} := \{y \in C : d_A(y) \ge a - t\},$$
and let $F_B(t) := |B_{>t}|$ and $F_C(t) := |C_{\ge a - t}|$. For any $x \in B_{>t}$ and $y \in C_{\ge a - t}$, we have $d_A(x) + d_A(y) \ge (t + 1) + (a - t) = a + 1 > |A|$, so $N_A(x) \cap N_A(y) \ne \emptyset$. Since $G$ is triangle-free, $xy \notin E(G)$. Because $B$ and $C$ are independent sets, $I_t := B_{>t} \cup C_{\ge a - t}$ is an independent set in $G$, whence
$$F_B(t) + F_C(t) = |I_t| \le \alpha(G) \qquad \forall t \in \{0, 1, \dots, a - 1\}.$$

**Step 2 (Exact discrete quantile-sum identity).** Sort the $A$-degrees in $B$ as $d_1 \le d_2 \le \dots \le d_b$. For each $t \in \{0, \dots, a - 1\}$, among all $b$ elements of $B$, exactly $F_B(t)$ satisfy $d_i \ge t + 1$. Since $d_1 \le \dots \le d_b$ and the top $b - q = k - c$ indices belong to $B \setminus B_{\mathrm{low}}$, the number of indices $i \in \{1, \dots, q\}$ with $d_i \ge t + 1$ is exactly $(F_B(t) - (k - c))_+$. Summing over $t = 0, \dots, a - 1$ gives
$$e(A \cup B_{\mathrm{low}}) = \sum_{i=1}^q d_i = \sum_{t=0}^{a-1} \bigl(F_B(t) - (k - c)\bigr)_+,$$
and symmetrically (reindexing $s = a - 1 - t$, where $s + 1 = a - t$),
$$e(A \cup C_{\mathrm{low}}) = \sum_{t=0}^{a-1} \bigl(F_C(t) - (k - b)\bigr)_+.$$

**Step 3 (Termwise bound & exact overlap saving).** For each $t \in \{0, \dots, a - 1\}$, set $X(t) := F_B(t) - (k - c)$ and $Y(t) := F_C(t) - (k - b)$. Examine the four sign cases for $X(t)_+ + Y(t)_+$:
1. $X(t) \le 0, Y(t) \le 0$: $0 \le k - a$.
2. $X(t) > 0, Y(t) \le 0$: $X(t) = F_B(t) - (k - c) \le b - (k - c) = 2k - a - k = k - a$.
3. $X(t) \le 0, Y(t) > 0$: $Y(t) = F_C(t) - (k - b) \le c - (k - b) = k - a$.
4. $X(t) > 0, Y(t) > 0$: Using Step 1 and $b + c = 2k - a$,
   $$X(t) + Y(t) = F_B(t) + F_C(t) - (2k - b - c) \le \alpha(G) - a = (k - a) - \bigl(k - \alpha(G)\bigr).$$
Now count the Case-4 indices $t \in \{0, \dots, a - 1\}$:
- $X(t) > 0 \iff F_B(t) \ge b - q + 1 \iff d_q^{(B)} \ge t + 1 \iff t \le d_q^{(B)} - 1$;
- $Y(t) > 0 \iff F_C(t) \ge c - q + 1 \iff d_q^{(C)} \ge a - t \iff t \ge a - d_q^{(C)}$.
Since $0 \le d_q^{(B)}, d_q^{(C)} \le a$, the interval $[a - d_q^{(C)},\, d_q^{(B)} - 1]$ lies entirely inside $\{0, \dots, a - 1\}$ and contains exactly $\Delta := (d_q^{(B)} + d_q^{(C)} - a)_+$ integers. Summing the termwise bound over all $a$ values of $t$ yields
$$e(A \cup B_{\mathrm{low}}) + e(A \cup C_{\mathrm{low}}) \le a(k - a) - \Delta \bigl(k - \alpha(G)\bigr) \le a(k - a). \qquad \square$$

### Corollaries of Theorem 6

- **Corollary 6.1 (Universal $n^2/36$ Bound for ALL 3-Colorable Triangle-Free Graphs — Zero Extra Hypotheses).** For *every* 3-colorable, triangle-free graph $G$ on even $n = 2k \ge 2$ vertices,
  $$\min_{\substack{S \subseteq V \\ |S| = k}} e(G[S]) \;\le\; \left\lfloor \frac{a(k - a)_+}{2} \right\rfloor \;\le\; \left\lfloor \frac{n^2}{36} \right\rfloor,$$
  where $a = \max(|C_0|, |C_1|, |C_2|)$ (if $\alpha(G) \ge k$ — in particular if $a \ge k$ — the minimum is $0 \le \lfloor a(k - a)_+/2 \rfloor$; otherwise $n/3 \le a < k = n/2$ and $x(n/2 - x)$ decreases on $[n/4, n/2]$, so $a(k - a) \le (n/3)(n/6) = n^2/18$). This is exact for $C_6$ blowups ($a = n/3$, $\mathrm{F1}_{\mathrm{sort}} = n^2/36$) and for $C_5$ and Petersen blowups ($a = 2n/5 \implies a(k - a)/2 = n^2/50$).
- **Corollary 6.2 (Automatic $|C_i| < 2n/5$ Without Assuming $\alpha(G) < 2n/5$).** Under $(\star)$ alone ($50 \, e(G[S]) > n^2$ for every $|S| = k$, which implies $\alpha(G) < k$), Theorem 6 gives for every color class $A$:
  $$\frac{n^2}{25} < e(A \cup B_{\mathrm{low}}) + e(A \cup C_{\mathrm{low}}) \le a\left(\frac{n}{2} - a\right) \iff (2n - 5a)(10a - n) > 0 \iff \frac{n}{10} < a < \frac{2n}{5}.$$
  Combined with Theorem 1, every color class of every 3-coloring satisfies $n/5 < |C_i| < 2n/5$ from $(\star)$ + 3-colorability + triangle-freeness alone.
- **Corollary 6.3 (Sharp Quantile-Degree Upper Bound in `H1`).** Under `H1` ($5 \alpha(G) < 2n \implies k - \alpha(G) > n/10$), Theorem 6 yields
  $$d_q^{(B)} + d_q^{(C)} < a + \frac{a(k - a) - n^2/25}{k - \alpha(G)} < 6a - \frac{10 a^2}{n} - \frac{2}{5} n$$
  (note at $a = 2n/5$ the RHS equals $a$, squeezing $d_q^{(B)} + d_q^{(C)} \to a$ tightly as $a \to 2n/5$).

---

## Theorem 7 — Exact Finite Quantile-Variance Bound & Unconditional Harmonic Form (Zero Sorting!)

Let $U$ be any finite set of size $m \ge 2$, let $f : U \to [0, M]$ ($M > 0$) have sorted values $0 \le f_{(1)} \le f_{(2)} \le \dots \le f_{(m)} \le M$, and let $1 \le q \le m - 1$. Set
$$p := \frac{q}{m} \in (0, 1), \quad \mu := \frac{1}{m}\sum_{u \in U} f(u), \quad s_2 := \frac{1}{m}\sum_{u \in U} f(u)^2, \quad \sigma^2 := s_2 - \mu^2 \ge 0, \quad Q := \frac{1}{m}\sum_{i=1}^q f_{(i)}.$$
Then:

1. **(Exact two-regime variance bound):**
   - If $\mu \le (1 - p) M$, then $(M - \mu) Q \le p(M \mu - s_2)$, i.e., for $\mu < M$:
     $$Q \;\le\; \frac{p(M \mu - s_2)}{M - \mu} \;=\; p\mu - \frac{p}{M - \mu}\sigma^2.$$
   - If $\mu \ge (1 - p) M$, then $\mu Q \le \mu^2 - (1 - p) s_2$, i.e., for $\mu > 0$:
     $$Q \;\le\; \mu - \frac{(1 - p) s_2}{\mu} \;=\; p\mu - \frac{1 - p}{\mu}\sigma^2.$$
   In particular, for every $0 < \mu < M$,
   $$Q \;\le\; \max\!\left(\frac{p(M \mu - s_2)}{M - \mu},\; \mu - \frac{(1 - p) s_2}{\mu}\right) \;=\; p\mu - \min\!\left(\frac{p}{M - \mu},\; \frac{1 - p}{\mu}\right)\sigma^2.$$
2. **(Unconditional zero-case-split harmonic bound):** For *all* $\mu \in [0, M]$,
   $$Q \bigl(p\mu + (1 - p)(M - \mu)\bigr) \;\le\; p^2 \mu^2 + p(1 - p)(M \mu - s_2), \qquad \text{i.e., } Q \;\le\; p\mu - \frac{p(1 - p)}{p\mu + (1 - p)(M - \mu)}\,\sigma^2.$$

*Proof.* Partition $U = L \sqcup H$ where $L$ has size $q$ and realizes $f_{(1)}, \dots, f_{(q)}$, and set $t := f_{(q)} \in [0, M]$. Then $Q = \frac{1}{m}\sum_{u \in L} f(u) \le p t$ and $\mu - Q = \frac{1}{m}\sum_{u \in H} f(u) \ge (1 - p) t$, whence $Q / p \le t \le (\mu - Q)/(1 - p)$.
- For every $u \in L$: $0 \le f(u) \le t \implies f(u)^2 \le t \, f(u)$.
- For every $u \in H$: $t \le f(u) \le M \implies (f(u) - t)(M - f(u)) \ge 0 \iff f(u)^2 \le (M + t) f(u) - M t$.

Averaging over $U$ gives
$$s_2 \;\le\; t Q + (M + t)(\mu - Q) - (1 - p) M t \;=\; M \mu - M Q - \bigl((1 - p) M - \mu\bigr) t.$$
- If $\mu \le (1 - p) M$, substituting $t \ge Q/p$ gives $s_2 \le M \mu - \frac{M - \mu}{p} Q \iff (M - \mu) Q \le p(M \mu - s_2)$.
- If $\mu \ge (1 - p) M$, substituting $t \le \frac{\mu - Q}{1 - p}$ gives
  $$s_2 \;\le\; M \mu - M Q + \bigl(\mu - (1 - p) M\bigr)\frac{\mu - Q}{1 - p} \;=\; \frac{\mu(\mu - Q)}{1 - p} \;\iff\; \mu Q \;\le\; \mu^2 - (1 - p) s_2.$$
For (2): the cases $\mu \in \{0, M\}$ hold with equality ($\sigma^2 = 0$); for $0 < \mu < M$, since $\max(x, y) \le x + y$ for $x, y > 0$,
$$\min\!\left(\frac{p}{M - \mu},\; \frac{1 - p}{\mu}\right) = \frac{1}{\max\bigl(\frac{M - \mu}{p},\, \frac{\mu}{1 - p}\bigr)} \ge \frac{1}{\frac{M - \mu}{p} + \frac{\mu}{1 - p}} = \frac{p(1 - p)}{p\mu + (1 - p)(M - \mu)}.$$
Multiplying $Q \le p\mu - \frac{p(1-p)}{D}(s_2 - \mu^2)$ by $D := p\mu + (1-p)(M-\mu) > 0$ cancels $\pm p(1-p)\mu^2$ identically, yielding $Q \cdot D \le p^2 \mu^2 + p(1-p)(M \mu - s_2)$. $\square$

### Graph Applications of Theorem 7 (`F1_var` & `Xu_var` — Degree-5 Flag Polynomials)
Applying Part (1) to $B$ with $f(x) = d_A(x) \in [0, a]$ and $q = k - a$ produces `F1_var(A, B)` (two global scalar regimes determined by the sign of $e(A, B) - a(k - c)$); applying Part (1) to $A$ with $f(v) = d_{R_u}(v) \in [0, r_u]$ and $q = k - r_u$ (for $u \in A$ with $r_u = |R_u| < k$; note in `H1`, $d(u), a \le \alpha(G) < k$, so $r_u = n - a - d(u) > 0$ and whenever $r_u < k$ we automatically have $1 \le q = a + d(u) - k \le a - 1$) produces `Xu_var(u)`. Both Regime-1 and Regime-2 inequalities of `Xu_var` and `F1_var` are **exact degree-5** flag polynomials:
- **Regime 2 (`Xu_B2`, valid when $e(A, R_u) \ge (k - d(u)) r_u$):**
  $$e(A, R_u)^2 - (k - d(u)) S_2(A, R_u) + e(R_u) e(A, R_u) \;\ge\; E_0 \, e(A, R_u),$$
- **Regime 1 (`Xu_B1`, valid when $e(A, R_u) \le (k - d(u)) r_u$):**
  $$(a + d(u) - k)\bigl(r_u e(A, R_u) - S_2(A, R_u)\bigr) + e(R_u)\bigl(a r_u - e(A, R_u)\bigr) \;\ge\; E_0 \bigl(a r_u - e(A, R_u)\bigr),$$
where $S_2(A, R_u) := \sum_{v \in A} d_{R_u}(v)^2$. Remarkably, `min(F1_var, Xu_var)` is **100% exact** on $C_5$ ($0.02000$), Petersen ($0.02000$), and $C_6$ ($0.00000$) with **zero sorting**.

---

## Theorem 8 — Non-Separability Double-Cover & Saturated $e(R_u) = 0$ Component Rigidity

Let $G = (A \sqcup B \sqcup C, E)$ be any 3-colorable, triangle-free graph on $n$ vertices ($a = |A|$). For every $u \in A$, let $R_u := (B \setminus N_B(u)) \sqcup (C \setminus N_C(u))$.

1. **(8a) Exact $e(R_u)$ Identity:**
   $$\sum_{u \in A} e(R_u) \;=\; \sum_{xy \in E(B, C)} \bigl(a - d_A(x) - d_A(y)\bigr) \;\ge\; 0,$$
   with equality $e(R_u) = 0$ for all $u \in A$ iff $d_A(x) + d_A(y) = a$ for every edge $xy \in E(B, C)$.
2. **(8b) 5-Set Non-Separability Double-Cover (Zero Extra Hypotheses):** If there exists $S \subseteq A$ such that every edge $xy \in E(B, C)$ ($x \in B, y \in C$) satisfies $N_A(x) \subseteq S$ and $N_A(y) \subseteq A \setminus S$, then $\alpha(G) \ge \frac{2}{5} n$.
3. **(8c) Saturated $e(R_u) = 0$ Component Rigidity:** Suppose $e(R_u) = 0$ for all $u \in A$, and let $(B_1, C_1), \dots, (B_m, C_m)$ be the non-trivial connected components of $G[B, C]$, with isolated sets $B_0 := \{x \in B : d_C(x) = 0\}$ and $C_0 := \{y \in C : d_B(y) = 0\}$. Then each component $(B_r, C_r)$ has a unique subset $S_r \subseteq A$ with $N_A(x) = S_r$ for all $x \in B_r$ and $N_A(y) = A \setminus S_r$ for all $y \in C_r$, and:
   - **$m = 0$:** $\alpha(G) \ge \max(a, n - a) \ge n/2$ (strictly $> 2n/5$ for $n \ge 1$).
   - **$m = 1$ (arbitrary $B_0, C_0$):** $\alpha(G) \ge 2n/5$.
   - **$m = 2$:** Defining the Venn partition $A_T := \bigcap_{r \in T}(A \setminus S_r) \cap \bigcap_{r \notin T} S_r$ ($T \subseteq \{1, 2\}$) and independent sets $I_T := A_T \cup \bigcup_{r \in T} B_r \cup \bigcup_{r \notin T} C_r$, we have the three exact 5-set covers:
     $$|A| + |I_{00}| + |I_{01}| + |I_{10}| + |I_{11}| = 2n - 2(|B_0| + |C_0|),$$
     $$|A| + |B \cup C_0| + |C \cup B_0| + |I_{01}| + |I_{10}| = 2n - (|A_{00}| + |A_{11}|),$$
     $$|A| + |B \cup C_0| + |C \cup B_0| + |I_{00}| + |I_{11}| = 2n - (|A_{01}| + |A_{10}|).$$
     In particular, **$B_0 = C_0 = \emptyset \implies \alpha(G) \ge 2n/5$**; for arbitrary $B_0, C_0$, summing gives $15 \alpha(G) \ge 6n - |A| - 2(|B_0| + |C_0|)$, and adding $2\bigl(2\alpha(G) \ge |B \cup C_0| + |C \cup B_0| = n - |A| + |B_0| + |C_0|\bigr)$ plus $3\alpha(G) \ge 3|A|$ yields $22\alpha(G) \ge 8n$, i.e. $\alpha(G) \ge 4n/11$ (sharp at $n = 22$ with $|A_T| = 2$, $|B_r| = |C_r| = 3$, $|B_0| = |C_0| = 1$).
   - **$m = 3$ ($B_0 = C_0 = \emptyset$):** $3|A| + \sum_{T \in \{0,1\}^3} |I_T| = 4n \implies \alpha(G) \ge 4n/11$ (sharp on uniform 3-cube); Petersen is the exact 4-atom even-parity configuration ($|A| + |I_{000}| + |I_{011}| + |I_{101}| + |I_{110}| = 2n$).

*Proof.*
- **(8a):** An edge $xy \in E(B, C)$ lies in $E(R_u)$ iff $u \notin N_A(x) \cup N_A(y)$. By triangle-freeness $N_A(x) \cap N_A(y) = \emptyset$, so exactly $a - d_A(x) - d_A(y) \ge 0$ vertices $u \in A$ satisfy $xy \in E(R_u)$. Summing over $xy \in E(B, C)$ yields (8a).
- **(8b):** Let $B_1 := \{x \in B : d_C(x) > 0\}$, $B_0 := B \setminus B_1$, $C_1 := \{y \in C : d_B(y) > 0\}$, $C_0 := C \setminus C_1$. By hypothesis $N_A(x) \subseteq S$ for all $x \in B_1$ and $N_A(y) \subseteq A \setminus S$ for all $y \in C_1$, while $E(B_0, C) = E(B, C_0) = \emptyset$. Thus the five sets
  $$A, \qquad B_0 \cup C, \qquad C_0 \cup B, \qquad (A \setminus S) \cup B_1, \qquad S \cup C_1$$
  are all independent. Checking vertex multiplicities: each $v \in S$ lies in $A$ and $S \cup C_1$; each $v \in A \setminus S$ lies in $A$ and $(A \setminus S) \cup B_1$; each $v \in B_1$ lies in $C_0 \cup B$ and $(A \setminus S) \cup B_1$; each $v \in C_1$ lies in $B_0 \cup C$ and $S \cup C_1$; and each $v \in B_0 \cup C_0$ lies in $B_0 \cup C$ and $C_0 \cup B$. Every vertex is covered exactly twice, so the five sizes sum to $2n$, giving $5 \alpha(G) \ge 2n$.
- **(8c):** Along every edge $xy \in E(B, C)$, $N_A(x) \cap N_A(y) = \emptyset$ and $|N_A(x)| + |N_A(y)| = a$ force $N_A(y) = A \setminus N_A(x)$, so $N_A(\cdot)$ is constant ($= S_r$) on $B_r$ and ($= A \setminus S_r$) on $C_r$ by connectivity. Case $m = 0$ is immediate ($B \cup C$ independent); case $m = 1$ follows from (8b) with $S = S_1$. For $m = 2$ and $m = 3$, each $I_T$ is independent by definition of $A_T$ and the absence of edges between $B_r$ and $C_{r'}$ ($r \ne r'$), and direct vertex-multiplicity counting yields all three $m = 2$ identities and the $m = 3$ identity $3|A| + \sum_{T} |I_T| = 4n$. $\square$

---

## Theorem 9 — Exact Finite Multilinear Fractional-Cut Lemma

Let $G = (V, E)$ be any graph on even $n = 2k \ge 2$ vertices with $D_2(G) := \min_{T \subseteq V}(e(G[T]) + e(G[V \setminus T]))$ and $E_0 := \min_{|S|=k} e(G[S])$. For *every* fractional vector $x \in [0, 1]^V$ (with $|x| := \sum_{v \in V} x_v$ unconstrained), setting $e(x) := \sum_{uv \in E} x_u x_v$ and $e(\mathbf{1} - x) := \sum_{uv \in E} (1 - x_u)(1 - x_v)$, we have:
$$e(x) + e(\mathbf{1} - x) \;\ge\; \max\!\left(D_2(G),\;\; \frac{4|x| - n}{n}\, E_0,\;\; \frac{3n - 4|x|}{n}\, E_0\right).$$

*Proof.* For any constants $\alpha, \beta \in \mathbb{R}$, the function $\Phi(x) := e(x) + e(\mathbf{1} - x) - \alpha |x| - \beta$ is multilinear in each coordinate $x_v \in [0, 1]$ (since $G$ has no self-loops), so $\min_{x \in [0,1]^V} \Phi(x) = \min_{T \subseteq V} \Phi(\mathbf{1}_T)$. Thus it suffices to verify all three lower bounds at $x = \mathbf{1}_T$ with $t := |T| \in \{0, 1, \dots, 2k\}$:
1. $e(T) + e(V \setminus T) \ge D_2(G)$ by definition.
2. For $\frac{4t - n}{n} E_0 = \frac{2t - k}{k} E_0$: if $k = 1$ ($n = 2$), then $E_0 = 0$ and the bound holds trivially ($e(T) + e(V \setminus T) \ge 0$). Assume $k \ge 2$:
   - If $t \ge k$, averaging over all $k$-subsets of $T$ gives $e(T) \ge \frac{t(t-1)}{k(k-1)} E_0$. Since $\frac{t(t-1)}{k(k-1)} - \frac{t^2}{k^2} = \frac{t(t-k)}{k^2(k-1)} \ge 0$, we get $e(T) + e(V \setminus T) \ge \frac{t^2}{k^2} E_0 \ge \frac{2t - k}{k} E_0$ (as $(t/k - 1)^2 \ge 0$).
   - If $t < k$, then $|V \setminus T| = 2k - t > k$, so $e(T) + e(V \setminus T) \ge e(V \setminus T) \ge E_0 \ge \frac{2t - k}{k} E_0$ (as $\frac{2t - k}{k} < 1$ and $E_0 \ge 0$).
3. Applying (2) to $V \setminus T$ (replacing $t$ by $n - t$) gives $e(T) + e(V \setminus T) \ge \frac{3n - 4t}{n} E_0$. $\square$

In particular, applying Theorem 9 (paired with Theorem 3's $4050 D_2(G) > 121 n^2$) to the codegree vector $x = S_{\mathrm{codeg}}(u)$ ($x_v = 1$ on $R_u$, $x_v = 0$ on $N(u)$, $x_v = |N(u) \cap N(v)|/d(u)$ on $A$) and clearing $d(u)$ yields an exact **degree-5** linear flag inequality verified to $< 10^{-16}$ on $C_5$, Petersen, and $A_3$.

---

## Structural Diagnosis of the Remaining Open Core of `H1` (Doors 1 & 2)

To evaluate whether `H1` can be closed completely via either **(Door 1) quantile/sorted subset families** or **(Door 2) 3-/6-colored flag-algebra SDPs**, we ran extensive adversarial searches and exact SDP computations (verified by [`verify_thm7_8_9.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/verify_thm7_8_9.py), [`solve_sdp_3col_n5.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/solve_sdp_3col_n5.py), and [`solve_sdp_6col_n5.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/solve_sdp_6col_n5.py)):

### Door 1: Minimal Two-Family Conjecture $\min(\mathrm{F1}_{\mathrm{sort}}, X_u) \le n^2/50$ & Zero-Sorting Hierarchy
1. **Strong evidence `H1` is true (no 3-colorable counterexample):**
   - Unconstrained maximum of $\min_{|S|=1/2} e(S)$ never exceeded $0.02000$ ($C_5$ and Petersen blowups; neither can be weighted to achieve $\alpha < 0.4$).
   - Under `H1` constraints ($\alpha \le 0.39$, $D_2 \ge 0.0296$, $\delta \le 1/3$), the highest exact $\min_{|S|=1/2} e(S)$ found is **$0.018264$** (a 9-twin-class Petersen-quotient graph with $e = 0.17033$, $\alpha = 0.3811$, $D_2 \le 0.03359$, classes $[0.2863, 0.3537, 0.3600]$).
2. **Sharp Minimal 2-Family Closure Conjecture (strictly simpler than 3-family $\Phi_{\mathrm{sort}}$!):**
   For a 3-coloring $V = A \sqcup B \sqcup C$ and $u \in A$, let $R_u := (B \setminus N_B(u)) \sqcup (C \setminus N_C(u))$. Define $X_u$ as the uniform $k$-trim of $R_u$ if $|R_u| \ge k$, or $R_u \cup A'_{\mathrm{low}}(u)$ (adding the $k - |R_u|$ vertices of $A$ with smallest $d_{R_u}(v) = d(v) - |N(u) \cap N(v)|$) if $|R_u| < k$.
   - **Empirical universality:** Across Petersen/$C_5$/$C_6$/$A_3$-seeded weighted SA (24,000 steps at `cap = 0.40`, `cap = 0.39`, and **unconstrained** `cap = 0.499`), twin-breaking unweighted SA ($n = 21, 24, 30, 32$), 5,600 genuine triangle-free 3-colorable Cayley graphs ($n \le 48$), all symmetric & asymmetric Kneser-3-colorable graphs ($n \le 120$), set-system models ($m = 4, 5$), and exact saturated $e(R_u) = 0$ SA ($m = 2, 3, 4$), **$\min(\mathrm{F1}_{\mathrm{sort}}, X_u)$ NEVER exceeded $0.02000$** (attaining $0.02000$ at $C_5$ and Petersen, $0.00000$ at $C_6$, $\le 0.01653$ at $A_3$–$A_5$, $1/72$ at $A_\infty$, and max $0.019633 = 0.38 \cdot 0.62 / 12$ at `cap = 0.39` — exact weighted Petersen!).
3. **Exact Zero-Sorting Hierarchy (using Theorem 7's `F1_var` & `Xu_var` on `(5, 5, 5)` adversarial SA):**
   - `min(F1_pow2, S_codeg)` (pure degree-4/5 polynomial, 0-sort): max **`0.02256`** (well below Razborov's $27/1024 = 0.02637$).
   - `min(F1_var, Xu_var)` (Theorem 7, 1-vertex, 0-sort): max **`0.02118`** (`cap = 0.40`), **`0.02145`** (`cap = 0.39`).
   - `min(F1_var, Xu_var, Yu_var)` (1-vertex, 0-sort): max **`0.02104`** (`cap = 0.40`), **`0.02037`** (`cap = 0.39`).
   - **`min(F1_var, Xu_var, 2v)` (100% 0-sort!)**: max **`0.02069`** (`cap = 0.40`), **`0.019920 < 0.020000`** (`cap = 0.39`)!

### Door 2: Exact `clarabel` Flag-Algebra SDPs ($N = 4, 5, 6$) — Verified Bounds & Structural Barriers
We built, cached, independently verified (`0.00e+00` violation on $C_5$, Petersen, $A_3$, and 25 random 3-colorable TF graphs; PSD min eigenvalue $\ge -10^{-17}$), and solved both **6-colored ($N = 4, 5$)** and **pure 3-colored ($N = 5, 6$)** triangle-free flag-algebra SDPs to `1e-8` interior-point precision via `clarabel==0.11.1` (scripts: [`build_cache_3col_n6.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/build_cache_3col_n6.py), [`solve_sdp_3col_n6.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/solve_sdp_3col_n6.py), [`run_n6_knockout.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/run_n6_knockout.py), [`run_n6_final_analysis.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/run_n6_final_analysis.py), [`solve_sdp_6col_n5.py`](file:///home/iskam/src/vibe/maths/e128_h3_tri/solve_sdp_6col_n5.py)):

| SDP Formulation (`clarabel` `1e-8` precision) | Vars / PSD Blocks / Rows | Exact Bound `c*` | Status & Verification |
|---|---|---|---|
| 6-col $N=4$ non-$S_3$ (`solve_sdp_6col_n4_edgesym.py`) | 1191 / 70 / 1320 | `0.031722` (dual UB) | Hit $(C_6, \{0,3,1\})$ 1-swap KKT + deg-5 barrier |
| **6-col $N=5$ mod-$S_3$ + Thm 3 $D_2$ (`GEN` & `H1`)** | 1526 / 43 / 931 | **`0.028152`** (`primal=dual`) | Kills $(C_6, \{0,3,1\})$ (`-0.00231`); exact `clarabel` (`76s`) |
| **Pure 3-col $N=5$ Base (`UNCOND`, `cap=0.40`)** | 369 / 32 / 781 | **`0.027940`** (`[0.027939, 0.027940]`) | Exact `clarabel` bisection (`21s`) |
| **Pure 3-col $N=5$ + Thm 9 `S_codeg` (`UNCOND`)** | 369 / 32 / 790 | **`0.027940`** | Hits $D_2$-cut floor $0.040 / (121/81) = 0.02678$ |
| **Pure 3-col $N=5$ + `Xu_B2 + F1_B2` (diag.)** | 369 / 32 / 790 | **`0.025981`** (`[0.025980, 0.025981]`) | Beats Razborov $27/1024 = 0.026367$ |
| **Pure 3-col $N=5$ + `ALL4` (`Xu/F1 B1+B2`, diag.)** | 369 / 32 / 799 | **`0.022761`** (`[0.022761, 0.022761]`) | Close to genuine `min(F1_var, Xu_var) = 0.02145` |
| **Pure 3-col $N=6$ `UNCOND`** (`F1_harm` + Thm 9 + 1-sided, `cap=0.40`) | **1647 / 106 / 2231** | **`∈ [0.02720, 0.02750]`** | **Independently verified strictly-PSD Farkas proof `< 0.02750 < 1/36`** (`raw_min_Qeig = +6.19`, `max_cert = -29.51`!) |
| **Pure 3-col $N=6$ `UNCOND` (`cap=0.39`)** | 1647 / 106 / 2231 | **`> 0.02700`** | Balanced primal insensitive to `cap=0.39` |
| **Pure 3-col $N=6$ + `ALL4` (`cap=0.40`)** | 1647 / 106 / 2231 | **`∈ [0.02240, 0.02280]`** | Primal `[0.340, 0.334, 0.326]`, `e = 0.1657` |
| **Pure 3-col $N=6$ `DIAG_FULL`** (rooted-2-flag `Xu/Yu` + `F1` + `v2t_sd` + `s1_t`) | 1647 / 106 / 2348 | **`> 0.0220`** (`cap=0.40`), **`> 0.0210`** (`cap=0.39`) | **Decisive balanced pseudo-graph barrier:** `[0.346, 0.334, 0.319]`, `e = 0.161`, `d ≈ 0.322`, `E[e(R_u)] ≈ 0.011` |

**Exact Four-Fold Barrier Diagnosis for Flag-Algebra SDPs:**
1. **Universal 6-colored 1-swap KKT saddle-point barrier (`1/36 = 0.02778`):** $(C_6, S = \{0, 3, 1\})$ satisfies every first-order 1-swap KKT, complement, `F1`, `Thm 4`, `T5b_lin`, macro-swap, and `H1` density bound (killed by our Theorem-3 $D_2$ cuts; `clarabel` 6-col $N=5$ still bottoms out at `0.028152`).
2. **Exact $D_2$-cut barrier (`0.02678`) in pure 3-colored SDPs:** Any cut of the form $e(x) + e(1-x) \ge \frac{121}{81} E_0$ has a built-in floor of $0.040 / (121/81) = 0.02678$ at $C_5$/Petersen. Adding Theorem 7(2)'s unconditional degree-6 `F1_harm` + 1-sided cuts (`e(T) >= (8|T|-4)E_0`, `4|T|(2|T|-1)E_0`) at $N = 6$ breaks cleanly past $1/36 = 0.02778$ to an independently verified strictly-PSD Farkas bound **`E_0 < 0.02750`**, stopping at `~0.0273`.
3. **Exact variance-relaxation & averaging barrier (`~0.0215–0.0225`):** Even with full rooted-2-flag `Xu_B1/B2`, `Yu_B1/B2`, `F1_B1/B2`, `v2t_sd`, and `s1_t` simultaneously enforced at $N = 6$, `clarabel` drops from `0.0275` to `~0.0225` (matching `N = 5` `ALL4 = 0.022761` and the genuine-graph max `0.02145` of `min(F1_var, Xu_var)`), and DOES NOT drop below `0.0200` even at `alpha_cap = 0.39`.
4. **The Balanced Pseudo-Graph Invisibility Barrier (`|C_i| ≈ 1/3`, `d ≈ 0.322`):** The surviving $N = 6$ primal flag vector at `c = 0.0210–0.0224` has `|C_i| = [0.346, 0.334, 0.319]`, `e = 0.161`, average degree `d = 0.322`, and `E[e(R_u)] ≈ 0.011`. Every 1-vertex independence bound (`|C_i| <= 0.39`, `d(u) <= 0.39`) has massive `+0.05` slack — so a pure 3-colored flag algebra cannot detect mixed-color independent sets $I = I_A \cup I_B \cup I_C$ of size $> 2/5$, nor pointwise minima $\min_{u, u'}$ over 2-vertex sets (which only break `< 0.0200` when paired with exact mixed-color $\alpha \le 0.39$).

**Summary & Handoff:** Theorems 1–9 (all independently audited `[audit: PASS]`) provide a complete, all-finite-$n$, elementary toolkit for `H1`, and our cached `clarabel` $N = 6$ SDP delivers an independently verified strictly-PSD Farkas proof of **`E_0 < 0.02750 < 1/36`** while rigorously mapping why pure 3-colored degree-6 SDPs plateau at `~0.0225` (balanced pseudo-graph barrier). Completely closing the remaining `0.022 -> 0.020` gap of `H1` therefore requires *either* a **direct combinatorial proof of the sorted 2-family conjecture $\min(\mathrm{F1}_{\mathrm{sort}}, X_u) \le n^2/50$** (leveraging Theorems 6–8) *or* a **6-colored $N \ge 6$ SDP** that tracks both $S^*$ and mixed-color independent sets explicitly.
