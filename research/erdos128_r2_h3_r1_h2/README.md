# Handoff: `Erdos128.erdos_128.R2.H3.R1.H2` ($\chi \ge 4, \delta \le n/3$ Core of Erdős Problem #128)

## What `H2` is
`Erdos128.erdos_128.R2.H3.R1` (PR #10355, CI-green) splits the sole remaining open frontier of the $250 Erdős Problem #128 (`R2.H3`: $\delta(G) \le n/3$) into two chromatic halves:
- **`H1` (sibling branch `wip/erdos128-r2-h3-r1-h1`):** 3-colorable ($\chi = 3$) core.
- **`H2` (this branch):** Non-3-colorable (**$\chi \ge 4$**), triangle-free counterexample on $n \ge 12$ vertices (`58*n^2 < 625*e`, `37*n^2 < 1250*D_2`, `delta <= n/3`, `5*alpha < 2*n`). Exact Lean statement in `R2.H3.R1_target.lean` (lines 54–71).
  *(Note: $3\delta > n$ is already completely eliminated in `R2.H2`, PRs #8805/#10307/#10325.)*

## What is ALREADY proved & audited (do NOT redo)
All 5 theorems in **`proof.md`** passed independent mathematical & numerical audit:
- **Thm 1 (6-line Asymmetric Edge-Neighborhood Half):** Exact at $C_5[2m]$; gives explicit $C_4$ and $(d_u - d_w)^2$ degree-gap caps.
- **Thm 2A–2B (Edge-Dependent $D_2$ Strictly Beating Petersen):** `20*e >= 3*n^2 -> 200*D_2 > 3*n^2 + 20*e` (hence `100*D_2 > 3*n^2`, up to `0.035 n^2` near $e = n^2/5$).
- **Thm 3A–3B ($\tau_3$-Dichotomy `H2a` vs `H2b`):**
  - `tau_3 = 1` ($\exists v_0$, $G - v_0$ 3-colorable): standalone `d(v_0) >= 3`, `5*|C_i| >= n - 3`, `9*e > n^2` (jumping `0.0928 -> 0.1111+ -> 0.12`).
  - `tau_3 >= 2`: under `R2.H1 ∧ R2.H2` minimality, `Even n`, `25*d(v) >= n`, zero pairs of $\chi \ge 4$ components, tight disconnected component bounds.
- **Thm 4 (Hard Structural Obstructions):** Explicit verified Grötzsch $\to D_{\ge 3}(\text{Petersen})$ homomorphism constructs connected $\chi = 4$ TF graphs with $\delta = 3m + 2 = \frac{3}{10}n - \frac{13}{10}$ and $\beta \to 1/50$ (hard $\delta = 3n/10$ barrier); Chvátal-append embeds asymptotic `H1` inside `H2` at $\tau_3 = 1$; no $\chi \ge 4$ gadget attaches to balanced $C_5[2m]$ with $\delta > 3n/10$ (homomorphic to $C_5$).
- **Thm 5 (Uncolored $N=6$ FA Benchmark):** 38-graph SDP proves unconditional $\beta \le 0.026692$ (beating Krivelevich $1/36$), with a strictly PD verified Farkas dual certificate at $c = 67/2500 = 0.02680$ using only **3 active rows** (`dual_cert_n6_0268.npz`).

## What is currently running elsewhere (no overlap)
- A GLM-5.3 job is ONLY formalizing the standalone slice (Thms 1, 2A–2B, 3A(1–3)) into Lean 4. **Nobody is working on pure-math closure of `H2` right now.**

## Best open attack angles
1. Eliminate `tau_3 = 1` (almost 3-colorable — only 1 vertex away from `H1` with `9*e > n^2` and `5*|C_i| >= n - 3`!).
2. Push the $\chi \ge 4$ minimum-degree threshold from $n/3$ down toward the proved $3n/10$ Petersen–Grötzsch barrier (Brandt–Thomassé / Vega / odd-cycle structure for $3n/10 < \delta \le n/3$!).
3. Strengthen the 3-row uncolored $N=6$ SDP (`0.026692`) or explore $\chi \ge 4$-specific subgraph/max-cut obstructions.
