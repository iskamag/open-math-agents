# Handoff: `Erdos128.erdos_128.R2.H3.R1.H1` (3-Colorable Core of Erdős Problem #128)

## What `H1` is
`Erdos128.erdos_128.R2.H3.R1` (PR #10355, CI-green) splits the sole remaining open frontier of the $250 Erdős Problem #128 (`R2.H3`: $\delta(G) \le n/3$) into two chromatic halves:
- **`H1` (this branch):** Minimal-order **3-colorable** ($\chi = 3$) triangle-free connected counterexample on even $n \ge 12$ vertices (`3*n^2 < 25*e`, `37*n^2 < 1250*D_2`, `n <= 25*d(v)`, `37*n < 250*|C_i|`, `5*alpha < 2*n`). Exact Lean statement in `R2.H3.R1_target.lean` (lines 28–52).
- **`H2` (sibling branch `wip/erdos128-r2-h3-r1-h2`):** High-chromatic ($\chi \ge 4$) core.

## What is ALREADY proved & audited (do NOT redo)
1. **`proof.md` — Theorems 1–9 (100% independently audited PASS):**
   - Thm 1: `5 * |C_i| > n` (`|C_i| > 0.20n`, exact $C_5$ boundary).
   - Thm 2 & 3: Sharp 3-colorable subgraph potential $F_3(N)$ & `4050 * D_2(G) > 121 * n^2` (`D_2 > 0.0298765 n^2`, 99.59% of Petersen).
   - Thm 4 + Cor 4.2 & 4.3: `100 * e(C_i, C_j) > 3 * n^2` for EVERY color pair (strictly beating Petersen's $3/100$), and no graph with $\alpha < 2n/5$ is homomorphic to Petersen.
   - Thm 5–9: Exact fractional rounding, 15-line discrete quantile pairing (`min_{|S|=k} e(S) <= floor(n^2/36)`), quantile-variance degree-5 flag bounds (`F1_var`, `Xu_var`), non-separability & $e(R_u)=0$ rigidity, multilinear fractional-cut lemma.
   - `clarabel` $N=6$ 3-colored SDP (`proof.md` §SDP): unconditional strictly-PSD Farkas certificate `< 0.02750 < 1/36`; diagnostic `ALL4` plateaus at `~0.0225` because pure 3-colored flag algebras cannot see mixed-color independent sets $I = I_A \cup I_B \cup I_C$ with $|I| < 2n/5$.
2. **`glm_comb/report.md`:**
   - Complete 10-line proof for all $C_5$ blow-ups (verified on all 124,416 blow-ups).
   - New budget inequality `e(I, V \ I) <= |I|^2` for max independent sets $I$ with bipartite complement.
   - **Reduction of `H1` to Conjecture F:** Given a max IS $I$ with bipartite complement $B \sqcup C$ and $q = k - |I|$, prove $\min(\Sigma_{q,\mathrm{low}}(B), \Sigma_{q,\mathrm{low}}(C)) \le n^2/50$. (Matches $\mathrm{mh}(G)$ to 6 digits on every hard SA graph; hard-constrained `H1` search hit max `0.0157`.)

## What is currently running elsewhere (no overlap)
- A GLM-5.3 job is ONLY formalizing Theorems 1–9 from `proof.md` into Lean 4. **Nobody is working on pure-math closure of `H1` / Conjecture F right now.**

## Best open attack angles
1. Prove **Conjecture F** (or the conditioned 2-family bound `min(F1_sort, X_u) <= n^2/50` using $\alpha < 2n/5$ explicitly — unconstrained is false!).
2. Or build a **6-colored $N \ge 6$ SDP** explicitly tracking $S^*$ and mixed-color independent sets.
