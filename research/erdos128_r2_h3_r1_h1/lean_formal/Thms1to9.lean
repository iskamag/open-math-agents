import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset

/-!
Elementary all-finite-n theorems for Erdos128.erdos_128.R2.H3.R1.H1.

This file connects to the reduction `OMA.R_Erdos128_erdos_128_R2_H3_R1.H1`
(it imports `OMAReductions.R_Erdos128_erdos_128_R2_H3_R1`) and formalizes the
audited elementary all-finite-n results for the 3-colorable core:

- Theorem 1 (`colorClass_lower`, `H1_sharp_color_class`): every color class of a
  proper 3-coloring of a graph with `5 |I| < 2n` for all independent sets has
  size `> n/5`; `H1_sharp_color_class` states this in the vocabulary of `H1`.
- Lemma 0 (`averaging`): the bipartite / independent-extension averaging bound
  `|Y| e(X) + (k - |X|) e(X,Y) > |Y| E₀` under the sparse-half hypothesis.
- Theorem 7 (`quantile_core`, `quantile_regime1`, `quantile_regime2`): the exact
  finite quantile-variance bound in both regimes, from the averaged
  second-moment inequality.
- Corollary 4.3 (`petersen_elim`): no graph with `5 alpha < 2n` maps
  homomorphically into the Petersen graph `KG(5,2)`.
- Theorem 8a (`card_nonadj`, `sum_eR_id`): the exact identity
  `sum over u in A of e(R_u) = sum over edges xy of (a - d_A x - d_A y)`.
- Theorem 2 (`theorem2_caseA`, `theorem2_caseA_identity`, `theorem2_caseC_amgm`,
  `theorem2_caseD`): the exact polynomial identities and potential bounds for
  Cases A, C and D of the 3-colorable subgraph edge potential.
- Theorem 3 (`theorem3_case2a_poly`, `theorem3_case2a`): the exact positive
  certificate behind the sharp bipartite-deletion bound.
- Theorem 4 (`theorem4_case1`) and Corollaries 4.1 / 4.2 (`corollary4_1`,
  `corollary4_2`, `corollary4_2_poly`): the neighborhood-complement bound and
  the Petersen-threshold elimination.
- Theorem 5 (`theorem5a`, `theorem5b`): the exact concavity rounding step and
  the triangle-free degree coupling.
- Theorem 6 (`theorem6_termwise123`, `theorem6_termwise4`, `theorem6`) and
  Corollaries 6.1-6.3 (`corollary6_1`, `corollary6_2`, `corollary6_3`): the
  discrete quantile-pairing bound.
- Theorem 9 (`theorem9_arith`): the binomial-averaging arithmetic behind the
  multilinear fractional-cut lemma.
-/

open Finset

namespace Erdos128.R2H3R1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Degree of `v` into the finset `S`. -/
def dS (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) : ℕ :=
  (S.filter (fun w => G.Adj v w)).card

/-- Number of edges between `X` and `Y` (ordered count; equals the cross-edge count when disjoint). -/
def cross (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ := ∑ v ∈ X, dS G v Y

/-- Number of edges inside `S`. -/
def eS (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #((G.induce (↑S : Set V)).edgeFinset)

variable [DecidableRel G.Adj]

lemma dS_eq (v : V) (S : Finset V) : dS G v S = #(G.neighborFinset v ∩ S) := by
  rw [dS, G.neighborFinset_def]
  apply congrArg Finset.card
  ext w
  simp [and_comm]

lemma neighborFinset_induce (S : Finset V) (v : ↥(↑S : Set V)) :
    ((G.induce (↑S : Set V)).neighborFinset v).map (Function.Embedding.subtype _) =
      G.neighborFinset (v : V) ∩ S := by
  ext w
  simp

lemma degree_induce_finset (S : Finset V) (v : ↥(↑S : Set V)) :
    (G.induce (↑S : Set V)).degree v = dS G (v : V) S := by
  have h : (G.induce (↑S : Set V)).degree v
      = #(((G.induce (↑S : Set V)).neighborFinset v).map
          (Function.Embedding.subtype fun x => x ∈ (↑S : Set V))) := by
    simp only [Finset.card_map]
    exact (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
  rw [h, neighborFinset_induce S v, dS_eq]

/-- `S` is an independent set of `G`. -/
def Indep (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ G.Adj v w

lemma two_mul_eS (S : Finset V) : 2 * eS G S = ∑ v ∈ S, dS G v S := by
  rw [eS, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h1 : (∑ v : ↥(↑S : Set V), (G.induce (↑S : Set V)).degree v)
      = ∑ v : ↥(↑S : Set V), dS G (v : V) S :=
    Finset.sum_congr rfl fun v _ => degree_induce_finset S v
  have h2 : (∑ v : ↥(↑S : Set V), dS G (v : V) S) = ∑ v ∈ S, dS G v S :=
    Finset.sum_finset_coe (fun v : V => dS G v S) S
  rw [h1, h2]

omit [Fintype V] [DecidableEq V] in
lemma cross_def (X Y : Finset V) : cross G X Y = ∑ v ∈ X, dS G v Y := rfl

omit [Fintype V] [DecidableEq V] in
lemma cross_eq_card (X Y : Finset V) :
    cross G X Y = ∑ v ∈ X, ∑ w ∈ Y, (if G.Adj v w then 1 else 0) := by
  rw [cross_def]
  exact Finset.sum_congr rfl fun v _ => Finset.card_filter _ _

omit [Fintype V] [DecidableEq V] in
lemma cross_symm (X Y : Finset V) : cross G X Y = cross G Y X := by
  rw [cross_eq_card, cross_eq_card, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v w
  · rw [if_pos h, if_pos (G.adj_comm v w |>.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (G.adj_comm v w |>.mpr h'))]

lemma dS_union (v : V) (X Y : Finset V) (h : Disjoint X Y) :
    dS G v (X ∪ Y) = dS G v X + dS G v Y := by
  rw [dS_eq, dS_eq, dS_eq, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
  have h1 : Disjoint (G.neighborFinset v ∩ X) Y :=
    Finset.disjoint_of_subset_left (@Finset.inter_subset_right V _ (G.neighborFinset v) X) h
  exact Finset.disjoint_of_subset_right
    (@Finset.inter_subset_right V _ (G.neighborFinset v) Y) h1

lemma eS_union (X Y : Finset V) (h : Disjoint X Y) :
    eS G (X ∪ Y) = eS G X + eS G Y + cross G X Y := by
  have hX : ∑ x ∈ X, dS G x (X ∪ Y) = ∑ x ∈ X, dS G x X + cross G X Y := by
    rw [cross_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => dS_union x X Y h
  have hY : ∑ x ∈ Y, dS G x (X ∪ Y) = ∑ x ∈ Y, dS G x Y + cross G Y X := by
    rw [cross_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dS_union x X Y h]
    exact add_comm _ _
  have h2 : 2 * eS G (X ∪ Y) = 2 * eS G X + 2 * eS G Y + 2 * cross G X Y := by
    simp only [two_mul_eS]
    rw [Finset.sum_union h, hX, hY, cross_symm X Y]
    omega
  omega

lemma cross_self (S : Finset V) : cross G S S = 2 * eS G S := (two_mul_eS S).symm

omit [Fintype V] [DecidableEq V] in
lemma indep_iff_cross_zero (S : Finset V) : Indep G S ↔ cross G S S = 0 := by
  rw [cross_eq_card]
  constructor
  · intro h
    rw [Finset.sum_eq_zero]
    intro v hv
    rw [Finset.sum_eq_zero]
    intro w hw
    exact if_neg (fun hadj => h v hv w hw (fun hne => G.irrefl (hne ▸ hadj)) hadj)
  · intro h v hv w hw hne
    have hz := (Finset.sum_eq_zero_iff.mp h) v hv
    have hz2 := (Finset.sum_eq_zero_iff.mp hz) w hw
    by_contra hadj
    have hone : (if G.Adj v w then (1 : ℕ) else 0) = 1 := if_pos hadj
    rw [hone] at hz2
    simp at hz2

lemma indep_iff_eS_zero (S : Finset V) : Indep G S ↔ eS G S = 0 := by
  rw [indep_iff_cross_zero, cross_self, Nat.mul_eq_zero]
  simp

/- Averaging over subsets. -/

omit [Fintype V] [DecidableEq V] in
lemma dS_eq_sum (v : V) (Y : Finset V) :
    dS G v Y = ∑ w ∈ Y, (if G.Adj v w then (1 : ℕ) else 0) := Finset.card_filter _ _

omit [Fintype V] in
lemma sum_dS_powersetCard (Y : Finset V) (r : ℕ) (hr : 1 ≤ r) (w : V) (hw : w ∈ Y) :
    ∑ S ∈ Y.powersetCard r, (if w ∈ S then (1 : ℕ) else 0) =
      (Y.card - 1).choose (r - 1) := by
  rw [← Finset.card_filter]
  have hf : (Y.powersetCard r).filter (fun S => w ∈ S) =
      (Y.powersetCard r).filter (fun S => ({w} : Finset V) ⊆ S) := by
    ext S
    simp
  rw [hf]
  exact Finset.card_filter_powersetCard_subset {w} Y r
    (Finset.singleton_subset_iff.mpr hw) hr

omit [Fintype V] in
lemma sum_dS_powersetCard' (v : V) (Y : Finset V) (r : ℕ) (hr : 1 ≤ r) :
    ∑ S ∈ Y.powersetCard r, dS G v S =
      ∑ w ∈ Y, (if G.Adj v w then (Y.card - 1).choose (r - 1) else 0) := by
  have hA : ∀ S ∈ Y.powersetCard r, dS G v S =
      ∑ w ∈ Y, (if G.Adj v w then (if w ∈ S then (1 : ℕ) else 0) else 0) := by
    intro S hS
    have hsub : S ⊆ Y := (Finset.mem_powersetCard.mp hS).1
    rw [dS_eq_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w hw => ?_
      by_cases hadj : G.Adj v w
      · simp only [if_pos hadj, if_pos hw]
      · simp only [if_neg hadj]
    · intro w _ hwS
      simp only [if_neg hwS]
      split <;> rfl
  rw [Finset.sum_congr rfl hA, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hadj : G.Adj v w
  · simp only [if_pos hadj]
    rw [sum_dS_powersetCard Y r hr w hw]
  · simp only [if_neg hadj]
    simp

omit [Fintype V] in
lemma sum_cross_powersetCard (X Y : Finset V) (r : ℕ) (hr : 1 ≤ r) :
    ∑ S ∈ Y.powersetCard r, cross G X S =
      (Y.card - 1).choose (r - 1) * cross G X Y := by
  classical
  simp only [cross_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_dS_powersetCard' v Y r hr, dS_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hadj : G.Adj v w
  · rw [if_pos hadj, if_pos hadj, mul_one]
  · rw [if_neg hadj, if_neg hadj]
    ring

/-- Lemma 0: independent-extension averaging over all `r`-subsets of `Y`. -/
lemma averaging
    (X Y : Finset V) (hdisj : Disjoint X Y) (hY : Indep G Y)
    (k : ℕ) (hXk : X.card < k) (hXY : k ≤ X.card + Y.card)
    (E₀ : ℚ) (hstar : ∀ S : Finset V, S.card = k → E₀ < (eS G S : ℚ)) :
    (Y.card : ℚ) * (eS G X : ℚ) + ((k - X.card : ℕ) : ℚ) * (cross G X Y : ℚ)
      > (Y.card : ℚ) * E₀ := by
  classical
  have hr1 : 1 ≤ k - X.card := by omega
  have hrY : k - X.card ≤ Y.card := by omega
  have hcard : ∀ S ∈ Y.powersetCard (k - X.card), (X ∪ S).card = k := by
    intro S hS
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hcardS := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hsub hdisj)]
    omega
  have hsub : ∀ S ∈ Y.powersetCard (k - X.card), Disjoint X S := fun S hS =>
    Finset.disjoint_of_subset_right (Finset.mem_powersetCard.mp hS).1 hdisj
  have hindep : ∀ S ∈ Y.powersetCard (k - X.card), Indep G S := by
    intro S hS v hv w hw hne
    exact hY v ((Finset.mem_powersetCard.mp hS).1 hv) w ((Finset.mem_powersetCard.mp hS).1 hw) hne
  have hsplit : ∀ S ∈ Y.powersetCard (k - X.card),
      eS G (X ∪ S) = eS G X + cross G X S := by
    intro S hS
    rw [eS_union X S (hsub S hS), (indep_iff_eS_zero S).mp (hindep S hS)]
    ring
  obtain ⟨S0, hS0⟩ := Finset.powersetCard_nonempty.mpr hrY
  have hsum : ∑ S ∈ Y.powersetCard (k - X.card), (E₀ : ℚ)
      < ∑ S ∈ Y.powersetCard (k - X.card), (eS G (X ∪ S) : ℚ) :=
    Finset.sum_lt_sum
      (fun S hS => le_of_lt (hstar (X ∪ S) (hcard S hS)))
      ⟨S0, hS0, hstar (X ∪ S0) (hcard S0 hS0)⟩
  have h2 : (∑ S ∈ Y.powersetCard (k - X.card), (eS G (X ∪ S) : ℚ))
      = ((Y.powersetCard (k - X.card)).card : ℚ) * (eS G X : ℚ)
        + ((Y.card - 1).choose (k - X.card - 1) : ℚ) * (cross G X Y : ℚ) := by
    have hc : ∀ S ∈ Y.powersetCard (k - X.card), (eS G (X ∪ S) : ℚ)
        = (eS G X : ℚ) + (cross G X S : ℚ) := by
      intro S hS
      rw [hsplit S hS]
      push_cast
      ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    have h3 : (∑ S ∈ Y.powersetCard (k - X.card), (cross G X S : ℚ))
        = ((Y.card - 1).choose (k - X.card - 1) : ℚ) * (cross G X Y : ℚ) := by
      rw [← Nat.cast_sum, sum_cross_powersetCard X Y (k - X.card) hr1]
      push_cast
      ring
    have h4 : (∑ S ∈ Y.powersetCard (k - X.card), ((eS G X : ℕ) : ℚ))
        = ((Y.powersetCard (k - X.card)).card : ℚ) * ((eS G X : ℕ) : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h3, h4]
  have hcardpw : ((Y.powersetCard (k - X.card)).card : ℚ)
      = ((Y.card.choose (k - X.card) : ℕ) : ℚ) := by
    rw [Finset.card_powersetCard]
  have hsumE : (∑ S ∈ Y.powersetCard (k - X.card), (E₀ : ℚ))
      = ((Y.card.choose (k - X.card) : ℕ) : ℚ) * E₀ := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  rw [hsumE, h2, hcardpw] at hsum
  have hchoose : (Y.card : ℚ) * ((Y.card - 1).choose (k - X.card - 1) : ℚ)
      = ((Y.card.choose (k - X.card) : ℕ) : ℚ) * ((k - X.card : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (Y.card - 1) (k - X.card - 1)
    have hYc : Y.card - 1 + 1 = Y.card := by omega
    have hrc : k - X.card - 1 + 1 = k - X.card := by omega
    rw [hYc, hrc] at h
    exact_mod_cast h
  have hCpos : (0 : ℚ) < ((Y.card.choose (k - X.card) : ℕ) : ℚ) := by
    have : 0 < Y.card.choose (k - X.card) := Nat.choose_pos hrY
    exact_mod_cast this
  have hYpos : (0 : ℚ) < (Y.card : ℚ) := by
    have : 0 < Y.card := by omega
    exact_mod_cast this
  have hmul : (Y.card : ℚ) * (((Y.card.choose (k - X.card) : ℕ) : ℚ) * E₀)
      < (Y.card : ℚ) * (((Y.card.choose (k - X.card) : ℕ) : ℚ) * (eS G X : ℚ)
        + ((Y.card - 1).choose (k - X.card - 1) : ℚ) * (cross G X Y : ℚ)) :=
    mul_lt_mul_of_pos_left hsum hYpos
  have hfinal : ((Y.card.choose (k - X.card) : ℕ) : ℚ) * ((Y.card : ℚ) * E₀)
      < ((Y.card.choose (k - X.card) : ℕ) : ℚ) * ((Y.card : ℚ) * (eS G X : ℚ)
        + ((k - X.card : ℕ) : ℚ) * (cross G X Y : ℚ)) := by
    calc ((Y.card.choose (k - X.card) : ℕ) : ℚ) * ((Y.card : ℚ) * E₀)
        = (Y.card : ℚ) * (((Y.card.choose (k - X.card) : ℕ) : ℚ) * E₀) := by ring
      _ < (Y.card : ℚ) * (((Y.card.choose (k - X.card) : ℕ) : ℚ) * (eS G X : ℚ)
          + ((Y.card - 1).choose (k - X.card - 1) : ℚ) * (cross G X Y : ℚ)) := hmul
      _ = ((Y.card.choose (k - X.card) : ℕ) : ℚ) * ((Y.card : ℚ) * (eS G X : ℚ)
          + ((k - X.card : ℕ) : ℚ) * (cross G X Y : ℚ)) := by
        linear_combination ((cross G X Y : ℚ)) * hchoose
  exact lt_of_mul_lt_mul_left hfinal hCpos.le

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 1: every color class of a proper 3-coloring has size `> n / 5`. -/
theorem colorClass_lower (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v)
    (halpha : ∀ I : Finset V, Indep G I → 5 * I.card < 2 * Fintype.card V)
    (i : Fin 3) (hnpos : 0 < Fintype.card V) :
    5 * ((Finset.univ.filter (fun v => c v = i)).card) > Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  have hindep : ∀ j : Fin 3, Indep G (Finset.univ.filter (fun v => c v = j)) := by
    intro j v hv w hw _ hadj
    have hv' : c v = j := (Finset.mem_filter.mp hv).2
    have hw' : c w = j := (Finset.mem_filter.mp hw).2
    exact hc v w hadj (by rw [hv', hw'])
  have hlt : ∀ j : Fin 3, 5 * ((Finset.univ.filter (fun v => c v = j)).card) < 2 * n :=
    fun j => halpha _ (hindep j)
  have hsum : ∑ j : Fin 3, ((Finset.univ.filter (fun v => c v = j)).card) = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h
    simpa using h.symm
  have hcard2 : (Finset.univ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsplit : ∑ j : Fin 3, ((Finset.univ.filter (fun v => c v = j)).card)
      = ((Finset.univ.filter (fun v => c v = i)).card)
        + ∑ j ∈ Finset.univ.erase i, ((Finset.univ.filter (fun v => c v = j)).card) := by
    rw [add_comm]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have hlt2 : ∑ j ∈ Finset.univ.erase i, (5 * ((Finset.univ.filter (fun v => c v = j)).card))
      < 4 * n := by
    have hle : ∀ j ∈ Finset.univ.erase i,
        5 * ((Finset.univ.filter (fun v => c v = j)).card) ≤ 2 * n - 1 := by
      intro j hj
      have := hlt j
      omega
    calc ∑ j ∈ Finset.univ.erase i, (5 * ((Finset.univ.filter (fun v => c v = j)).card))
        ≤ ∑ _j ∈ Finset.univ.erase i, (2 * n - 1) := Finset.sum_le_sum hle
      _ = 2 * (2 * n - 1) := by rw [Finset.sum_const, hcard2]; simp
      _ < 4 * n := by omega
  have : 5 * (((Finset.univ.filter (fun v => c v = i)).card)
      + ∑ j ∈ Finset.univ.erase i, ((Finset.univ.filter (fun v => c v = j)).card)) = 5 * n := by
    rw [← hsplit]
    linear_combination 5 * hsum
  have h5 : 5 * ((Finset.univ.filter (fun v => c v = i)).card)
      + ∑ j ∈ Finset.univ.erase i, (5 * ((Finset.univ.filter (fun v => c v = j)).card)) = 5 * n := by
    rw [← Finset.mul_sum, ← mul_add]
    exact this
  omega

/-- Theorem 1 in the vocabulary of `OMA.R_Erdos128_erdos_128_R2_H3_R1.H1`. -/
theorem H1_sharp_color_class (V : Type) [Fintype V] (G : SimpleGraph V)
    (hnpos : 0 < Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (c : G.Coloring (Fin 3)) (i : Fin 3) :
    5 * {v : V | c v = i}.ncard > Fintype.card V := by
  classical
  have hc : ∀ u v : V, G.Adj u v → c u ≠ c v := by
    intro u v h
    exact c.map_adj h
  have hconv : ∀ I : Finset V, Indep G I → 5 * I.card < 2 * Fintype.card V := by
    intro I hI
    have h1 := halpha (↑I) (fun x hx y hy hne =>
      hI x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne)
    have h2 : (↑I : Set V).ncard = I.card := by
      rw [Set.ncard_eq_toFinset_card]
      apply congrArg Finset.card
      ext x
      simp
      rfl
    rw [h2] at h1
    exact h1
  have h1 := colorClass_lower (G := G) (fun v => c v) hc hconv i hnpos
  have hc : {v : V | c v = i}.ncard = (Finset.univ.filter (fun v => c v = i)).card := by
    rw [Set.ncard_eq_toFinset_card]
    apply congrArg Finset.card
    ext v
    simp
  rw [hc]
  exact h1

/- Theorem 7: exact finite quantile-variance bound. -/

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Mean of `f` over the whole finite type. -/
noncomputable def meanOf {U : Type*} [Fintype U] (f : U → ℝ) : ℝ := (∑ u, f u) / Fintype.card U

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Second moment of `f`. -/
noncomputable def meanSq {U : Type*} [Fintype U] (f : U → ℝ) : ℝ := (∑ u, f u ^ 2) / Fintype.card U

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Mean of `f` over a finset, normalised by the size of the ambient type. -/
noncomputable def meanIn {U : Type*} [Fintype U] (f : U → ℝ) (L : Finset U) : ℝ :=
  (∑ u ∈ L, f u) / Fintype.card U

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma sum_split_compl {U : Type*} [Fintype U] [DecidableEq U] (L : Finset U) (g : U → ℝ) :
    ∑ u, g u = ∑ u ∈ L, g u + ∑ u ∈ Lᶜ, g u := by
  rw [Finset.sum_add_sum_compl]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 7, core averaged second-moment inequality. -/
lemma quantile_core {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] (f : U → ℝ) {M : ℝ}
    (hf0 : ∀ u, 0 ≤ f u) (hfM : ∀ u, f u ≤ M)
    (L : Finset U) {t : ℝ} (ht1 : ∀ u ∈ L, f u ≤ t) (ht2 : ∀ u, u ∉ L → t ≤ f u) :
    meanSq f ≤ t * meanIn f L + (M + t) * (meanOf f - meanIn f L)
      - ((Fintype.card U - L.card : ℕ) : ℝ) / Fintype.card U * M * t := by
  have hL : ∀ u ∈ L, f u ^ 2 ≤ t * f u := by
    intro u hu
    have h1 := hf0 u
    have h2 := ht1 u hu
    nlinarith
  have hH : ∀ u, u ∉ L → f u ^ 2 ≤ (M + t) * f u - M * t := by
    intro u hu
    have h1 := hf0 u
    have h2 := hfM u
    have h3 := ht2 u hu
    nlinarith
  have hcard : (Lᶜ : Finset U).card = Fintype.card U - L.card := by
    rw [Finset.card_compl]
  have hm : (0 : ℝ) < Fintype.card U := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have key : (∑ u, f u ^ 2) ≤ t * (∑ u ∈ L, f u) + (M + t) * (∑ u ∈ Lᶜ, f u)
      - ((Lᶜ : Finset U).card : ℝ) * M * t := by
    have h1 : (∑ u, f u ^ 2) = (∑ u ∈ L, f u ^ 2) + ∑ u ∈ Lᶜ, f u ^ 2 :=
      sum_split_compl L _
    have h2 : (∑ u ∈ L, f u ^ 2) ≤ ∑ u ∈ L, t * f u := Finset.sum_le_sum hL
    have h3 : (∑ u ∈ Lᶜ, f u ^ 2) ≤ ∑ u ∈ Lᶜ, ((M + t) * f u - M * t) :=
      Finset.sum_le_sum fun u hu => hH u (Finset.mem_compl.mp hu)
    have h4 : (∑ u ∈ L, t * f u) = t * (∑ u ∈ L, f u) := by
      rw [Finset.mul_sum]
    have h5 : (∑ u ∈ Lᶜ, ((M + t) * f u - M * t))
        = (M + t) * (∑ u ∈ Lᶜ, f u) - M * t * ((Lᶜ : Finset U).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hcast : ((Lᶜ : Finset U).card : ℝ) = ((Fintype.card U - L.card : ℕ) : ℝ) := by
    rw [hcard]
  have hgoal : (∑ u, f u ^ 2) / Fintype.card U
      ≤ (t * (∑ u ∈ L, f u) + (M + t) * (∑ u ∈ Lᶜ, f u)
          - ((Lᶜ : Finset U).card : ℝ) * M * t) / Fintype.card U :=
    div_le_div_of_nonneg_right key hm.le
  have heq : (t * (∑ u ∈ L, f u) + (M + t) * (∑ u ∈ Lᶜ, f u)
          - ((Lᶜ : Finset U).card : ℝ) * M * t) / Fintype.card U
      = t * meanIn f L + (M + t) * (meanOf f - meanIn f L)
        - ((Fintype.card U - L.card : ℕ) : ℝ) / Fintype.card U * M * t := by
    rw [hcast]
    unfold meanIn meanOf
    rw [sum_split_compl L (fun u => f u)]
    field_simp
    ring
  unfold meanSq
  rw [← heq]
  exact hgoal

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Basic facts about a quantile threshold `t`. -/
lemma quantile_facts {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (f : U → ℝ) {M : ℝ} (_hM : 0 < M) (hf0 : ∀ u, 0 ≤ f u) (hfM : ∀ u, f u ≤ M)
    (L : Finset U) {q : ℕ} (hq : L.card = q) (hq1 : 1 ≤ q) (hqm : q + 1 ≤ Fintype.card U)
    {t : ℝ} (ht1 : ∀ u ∈ L, f u ≤ t) (ht2 : ∀ u, u ∉ L → t ≤ f u) {p : ℝ}
    (hp : p = (q : ℝ) / Fintype.card U) :
    0 < p ∧ p < 1 ∧ 0 ≤ t ∧ meanIn f L ≤ p * t ∧ (1 - p) * t ≤ meanOf f - meanIn f L
      ∧ meanIn f L ≤ p * meanOf f := by
  have hm : (0 : ℝ) < Fintype.card U := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hm2 : 2 ≤ Fintype.card U := by omega
  have hp0 : 0 < p := by
    rw [hp]
    exact div_pos (by exact_mod_cast hq1) hm
  have hp1 : p < 1 := by
    rw [hp]
    have : (q : ℝ) < Fintype.card U := by exact_mod_cast (by omega)
    exact (div_lt_one hm).mpr this
  have hcard : (Lᶜ : Finset U).card = Fintype.card U - q := by
    rw [Finset.card_compl, hq]
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have ht0 : 0 ≤ t := by
    obtain ⟨u, hu⟩ := hLne
    have := hf0 u
    have := ht1 u hu
    linarith
  have htM : t ≤ M := by
    have hHne : (Lᶜ : Finset U).Nonempty := by
      have hc : 0 < (Lᶜ : Finset U).card := by
        rw [hcard]
        have : q < Fintype.card U := by omega
        omega
      exact Finset.card_pos.mp hc
    obtain ⟨u, hu⟩ := hHne
    have := hfM u
    have := ht2 u (Finset.mem_compl.mp hu)
    linarith
  have hQ : meanIn f L ≤ p * t := by
    have h1 : (∑ u ∈ L, f u) ≤ ∑ u ∈ L, t := Finset.sum_le_sum fun u hu => ht1 u hu
    rw [Finset.sum_const, nsmul_eq_mul, hq] at h1
    unfold meanIn
    rw [hp]
    calc (∑ u ∈ L, f u) / Fintype.card U ≤ (q * t) / Fintype.card U :=
          div_le_div_of_nonneg_right h1 hm.le
      _ = (q : ℝ) / Fintype.card U * t := by field_simp
  have hmuQ : (1 - p) * t ≤ meanOf f - meanIn f L := by
    have h1 : ((Lᶜ : Finset U).card : ℝ) * t ≤ ∑ u ∈ Lᶜ, f u := by
      have h2 : ∑ u ∈ Lᶜ, t ≤ ∑ u ∈ Lᶜ, f u :=
        Finset.sum_le_sum fun u hu => ht2 u (Finset.mem_compl.mp hu)
      rwa [Finset.sum_const, nsmul_eq_mul] at h2
    rw [hcard] at h1
    have h2 : meanOf f - meanIn f L = (∑ u ∈ Lᶜ, f u) / Fintype.card U := by
      unfold meanOf meanIn
      rw [sum_split_compl L (fun u => f u)]
      field_simp
      ring
    have hqle : q ≤ Fintype.card U := by omega
    have h3 : 1 - p = ((Fintype.card U - q : ℕ) : ℝ) / Fintype.card U := by
      rw [hp, Nat.cast_sub hqle]
      field_simp
    rw [h2, h3, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hm.le
  have hw : meanIn f L ≤ p * meanOf f := by
    have hA : (1 - p) * meanIn f L ≤ (1 - p) * (p * t) :=
      mul_le_mul_of_nonneg_left hQ (by linarith)
    have hB : p * ((1 - p) * t) ≤ p * (meanOf f - meanIn f L) :=
      mul_le_mul_of_nonneg_left hmuQ hp0.le
    nlinarith
  exact ⟨hp0, hp1, ht0, hQ, hmuQ, hw⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 7, regime 1: `μ ≤ (1 - p) M`. -/
theorem quantile_regime1 {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (f : U → ℝ) {M : ℝ} (hM : 0 < M) (hf0 : ∀ u, 0 ≤ f u) (hfM : ∀ u, f u ≤ M)
    (L : Finset U) {q : ℕ} (hq : L.card = q) (hq1 : 1 ≤ q) (hqm : q + 1 ≤ Fintype.card U)
    {t : ℝ} (ht1 : ∀ u ∈ L, f u ≤ t) (ht2 : ∀ u, u ∉ L → t ≤ f u)
    {p : ℝ} (hp : p = (q : ℝ) / Fintype.card U)
    (hreg : meanOf f ≤ (1 - p) * M) :
    (M - meanOf f) * meanIn f L ≤ p * (M * meanOf f - meanSq f) := by
  obtain ⟨hp0, hp1, ht0, hQ, hmuQ, hw⟩ := quantile_facts f hM hf0 hfM L hq hq1 hqm ht1 ht2 hp
  have hcore := quantile_core f hf0 hfM L ht1 ht2
  have hqle : q ≤ Fintype.card U := by omega
  have hcoeff : ((Fintype.card U - L.card : ℕ) : ℝ) / Fintype.card U = 1 - p := by
    rw [hp, hq, Nat.cast_sub hqle]
    field_simp
  rw [hcoeff] at hcore
  have hcore' : meanSq f ≤ M * (meanOf f - meanIn f L) + t * (meanOf f - (1 - p) * M) := by
    have h : t * meanIn f L + (M + t) * (meanOf f - meanIn f L) - (1 - p) * M * t
        = M * (meanOf f - meanIn f L) + t * (meanOf f - (1 - p) * M) := by ring
    linarith
  have hmul : p * t * (meanOf f - (1 - p) * M) ≤ meanIn f L * (meanOf f - (1 - p) * M) :=
    mul_le_mul_of_nonpos_right hQ (by linarith)
  have hpmul := mul_le_mul_of_nonneg_left hcore' hp0.le
  rw [mul_add] at hpmul
  have hpmul' : p * (t * (meanOf f - (1 - p) * M)) = p * t * (meanOf f - (1 - p) * M) := by ring
  rw [hpmul'] at hpmul
  have hcomb : p * (M * (meanOf f - meanIn f L)) + meanIn f L * (meanOf f - (1 - p) * M)
      = p * M * meanOf f - M * meanIn f L + meanIn f L * meanOf f := by ring
  nlinarith [hpmul, hmul, hcomb]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 7, regime 2: `μ ≥ (1 - p) M`. -/
theorem quantile_regime2 {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (f : U → ℝ) {M : ℝ} (hM : 0 < M) (hf0 : ∀ u, 0 ≤ f u) (hfM : ∀ u, f u ≤ M)
    (L : Finset U) {q : ℕ} (hq : L.card = q) (hq1 : 1 ≤ q) (hqm : q + 1 ≤ Fintype.card U)
    {t : ℝ} (ht1 : ∀ u ∈ L, f u ≤ t) (ht2 : ∀ u, u ∉ L → t ≤ f u)
    {p : ℝ} (hp : p = (q : ℝ) / Fintype.card U)
    (hreg : (1 - p) * M ≤ meanOf f) :
    meanOf f * meanIn f L ≤ (meanOf f) ^ 2 - (1 - p) * meanSq f := by
  obtain ⟨hp0, hp1, ht0, hQ, hmuQ, hw⟩ := quantile_facts f hM hf0 hfM L hq hq1 hqm ht1 ht2 hp
  have hcore := quantile_core f hf0 hfM L ht1 ht2
  have hqle : q ≤ Fintype.card U := by omega
  have hcoeff : ((Fintype.card U - L.card : ℕ) : ℝ) / Fintype.card U = 1 - p := by
    rw [hp, hq, Nat.cast_sub hqle]
    field_simp
  rw [hcoeff] at hcore
  have hcore' : meanSq f ≤ M * (meanOf f - meanIn f L) + t * (meanOf f - (1 - p) * M) := by
    have h : t * meanIn f L + (M + t) * (meanOf f - meanIn f L) - (1 - p) * M * t
        = M * (meanOf f - meanIn f L) + t * (meanOf f - (1 - p) * M) := by ring
    linarith
  have hX : 0 ≤ meanOf f - (1 - p) * M := by linarith
  have hmul : (1 - p) * t * (meanOf f - (1 - p) * M)
      ≤ (meanOf f - meanIn f L) * (meanOf f - (1 - p) * M) :=
    mul_le_mul_of_nonneg_right hmuQ hX
  have hpmul := mul_le_mul_of_nonneg_left hcore' (show 0 ≤ 1 - p by linarith)
  rw [mul_add] at hpmul
  have hpmul' : (1 - p) * (t * (meanOf f - (1 - p) * M))
      = (1 - p) * t * (meanOf f - (1 - p) * M) := by ring
  rw [hpmul'] at hpmul
  have hcomb : (1 - p) * (M * (meanOf f - meanIn f L))
      + (meanOf f - meanIn f L) * (meanOf f - (1 - p) * M)
      = (meanOf f - meanIn f L) * meanOf f := by ring
  nlinarith [hpmul, hmul, hcomb]

/- The Petersen graph `KG(5,2)`. -/
omit [DecidableEq V] [DecidableRel G.Adj] in
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} where
  Adj s t := Disjoint (s : Finset (Fin 5)) (t : Finset (Fin 5))
  symm := ⟨fun _ _ h => Finset.disjoint_left.mpr fun _ hb ha => Finset.disjoint_left.mp h ha hb⟩
  loopless := ⟨fun s h => by
    have h2 : ((s : Finset (Fin 5))).card = 2 := s.2
    have hne : ((s : Finset (Fin 5))).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    exact Finset.disjoint_left.mp h ha ha⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Corollary 4.3: no graph with independence number below `2n/5` maps into the Petersen graph. -/
theorem petersen_elim (V : Type) [Fintype V] (G : SimpleGraph V)
    (halpha : ∀ I : Finset V, Indep G I → 5 * I.card < 2 * Fintype.card V)
    (φ : G →g petersen) : False := by
  classical
  set n := Fintype.card V with hn
  have hpre : ∀ i : Fin 5,
      Indep G (Finset.univ.filter (fun v => i ∈ (φ v : Finset (Fin 5)))) := by
    intro i v hv w hw _ hadj
    have hv' : i ∈ (φ v : Finset (Fin 5)) := (Finset.mem_filter.mp hv).2
    have hw' : i ∈ (φ w : Finset (Fin 5)) := (Finset.mem_filter.mp hw).2
    have hd : petersen.Adj (φ v) (φ w) := φ.map_adj hadj
    have hd' : Disjoint (φ v : Finset (Fin 5)) (φ w : Finset (Fin 5)) := by
      simpa only [petersen] using hd
    exact Finset.disjoint_left.mp hd' hv' hw'
  have hlt : ∀ i : Fin 5,
      5 * ((Finset.univ.filter (fun v => i ∈ (φ v : Finset (Fin 5)))).card) < 2 * n :=
    fun i => halpha _ (hpre i)
  have hsum : ∑ i : Fin 5, ((Finset.univ.filter (fun v => i ∈ (φ v : Finset (Fin 5)))).card)
      = 2 * n := by
    calc ∑ i : Fin 5, ((Finset.univ.filter (fun v => i ∈ (φ v : Finset (Fin 5)))).card)
        = ∑ i : Fin 5, ∑ v : V, (if i ∈ (φ v : Finset (Fin 5)) then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_filter]
      _ = ∑ v : V, ∑ i : Fin 5, (if i ∈ (φ v : Finset (Fin 5)) then (1 : ℕ) else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ v : V, ((φ v : Finset (Fin 5)).card) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have h1 : ∑ i : Fin 5, (if i ∈ (φ v : Finset (Fin 5)) then (1 : ℕ) else 0)
              = ((Finset.univ : Finset (Fin 5)).filter
                  (fun i => i ∈ (φ v : Finset (Fin 5)))).card := by
            rw [Finset.card_filter]
          have h2 : ((Finset.univ : Finset (Fin 5)).filter
              (fun i => i ∈ (φ v : Finset (Fin 5)))) = (φ v : Finset (Fin 5)) := by
            ext i
            simp
          rw [h1, h2]
      _ = ∑ _v : V, 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          exact (φ v).2
      _ = 2 * n := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hn]
          exact mul_comm _ _
  have hltsum : ∑ i : Fin 5, (5 * ((Finset.univ.filter (fun v => i ∈ (φ v : Finset (Fin 5)))).card))
      < ∑ _i : Fin 5, (2 * n) :=
    Finset.sum_lt_sum (fun i _ => (hlt i).le) ⟨0, Finset.mem_univ _, hlt 0⟩
  rw [← Finset.mul_sum, hsum] at hltsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hltsum
  omega

lemma sum_extend {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M] (S B : Finset α)
    (h : S ⊆ B) (f : α → M) :
    ∑ x ∈ B, (if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
  rw [← Finset.sum_subset h (fun x _ hx => if_neg hx)]
  exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx]

/- Theorem 8a: pointwise non-adjacency count. -/
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_nonadj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (x y : V) (hxy : G.Adj x y)
    (htf : ∀ u v w : V, G.Adj u v → G.Adj u w → ¬ G.Adj v w) :
    (A.filter (fun u => ¬ G.Adj u x ∧ ¬ G.Adj u y)).card
      = A.card - dS G x A - dS G y A := by
  classical
  set Sx := A.filter (fun u => G.Adj u x) with hSx
  set Sy := A.filter (fun u => G.Adj u y) with hSy
  have hdisj : Disjoint Sx Sy := by
    rw [Finset.disjoint_left]
    intro u hu hv
    exact htf u x y (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hxy
  have hcardx : Sx.card = dS G x A := by
    rw [hSx, dS]
    apply congrArg Finset.card
    ext u
    simp [G.adj_comm u x]
  have hcardy : Sy.card = dS G y A := by
    rw [hSy, dS]
    apply congrArg Finset.card
    ext u
    simp [G.adj_comm u y]
  have hcover : (A.filter (fun u => ¬ G.Adj u x ∧ ¬ G.Adj u y)) = A \ (Sx ∪ Sy) := by
    rw [hSx, hSy]
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  rw [hcover, Finset.card_sdiff_of_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_union_of_disjoint hdisj, hcardx, hcardy]
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 8a: the exact summed identity for `∑_{u ∈ A} e(R_u)`. -/
theorem sum_eR_id {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V)
    (htf : ∀ u v w : V, G.Adj u v → G.Adj u w → ¬ G.Adj v w) :
    ∑ u ∈ A, cross G (B.filter (fun v => ¬ G.Adj u v)) (C.filter (fun v => ¬ G.Adj u v))
      = ∑ x ∈ B, ∑ y ∈ C,
          (if G.Adj x y then (A.card - dS G x A - dS G y A : ℕ) else 0) := by
  classical
  have hcross : ∀ u : V,
      cross G (B.filter (fun v => ¬ G.Adj u v)) (C.filter (fun v => ¬ G.Adj u v))
        = ∑ x ∈ B, ∑ y ∈ C,
            (if x ∈ B.filter (fun v => ¬ G.Adj u v) ∧ y ∈ C.filter (fun v => ¬ G.Adj u v)
              then (if G.Adj x y then (1 : ℕ) else 0) else 0) := by
    intro u
    calc cross G (B.filter (fun v => ¬ G.Adj u v)) (C.filter (fun v => ¬ G.Adj u v))
        = ∑ x ∈ B.filter (fun v => ¬ G.Adj u v), dS G x (C.filter (fun v => ¬ G.Adj u v)) :=
          cross_def _ _
      _ = ∑ x ∈ B.filter (fun v => ¬ G.Adj u v),
            ∑ y ∈ C.filter (fun v => ¬ G.Adj u v), (if G.Adj x y then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun x _ => dS_eq_sum x _
      _ = ∑ x ∈ B.filter (fun v => ¬ G.Adj u v),
            ∑ y ∈ C, (if y ∈ C.filter (fun v => ¬ G.Adj u v)
              then (if G.Adj x y then (1 : ℕ) else 0) else 0) :=
          Finset.sum_congr rfl fun x _ => (sum_extend _ C (Finset.filter_subset _ _) _).symm
      _ = ∑ x ∈ B, (if x ∈ B.filter (fun v => ¬ G.Adj u v)
            then (∑ y ∈ C, (if y ∈ C.filter (fun v => ¬ G.Adj u v)
              then (if G.Adj x y then (1 : ℕ) else 0) else 0)) else 0) :=
          (sum_extend _ B (Finset.filter_subset _ _) _).symm
      _ = ∑ x ∈ B, ∑ y ∈ C,
            (if x ∈ B.filter (fun v => ¬ G.Adj u v) ∧ y ∈ C.filter (fun v => ¬ G.Adj u v)
              then (if G.Adj x y then (1 : ℕ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ B.filter (fun v => ¬ G.Adj u v)
          · rw [if_pos hx]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ C.filter (fun v => ¬ G.Adj u v)
            · rw [if_pos (show x ∈ B.filter (fun v => ¬ G.Adj u v) ∧
                y ∈ C.filter (fun v => ¬ G.Adj u v) from ⟨hx, hy⟩), if_pos hy]
            · rw [if_neg (show ¬ (x ∈ B.filter (fun v => ¬ G.Adj u v) ∧
                y ∈ C.filter (fun v => ¬ G.Adj u v)) from fun h => hy h.2), if_neg hy]
          · rw [if_neg hx]
            exact (Finset.sum_eq_zero fun y _ =>
              if_neg (show ¬ (x ∈ B.filter (fun v => ¬ G.Adj u v) ∧
                y ∈ C.filter (fun v => ¬ G.Adj u v)) from fun h => hx h.1)).symm
  rw [Finset.sum_congr rfl fun u _ => hcross u]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hxy : G.Adj x y
  · simp only [if_pos hxy]
    have hsum : ∑ u ∈ A,
          (if x ∈ B.filter (fun v => ¬ G.Adj u v) ∧ y ∈ C.filter (fun v => ¬ G.Adj u v)
            then (1 : ℕ) else 0)
        = (A.filter (fun u => ¬ G.Adj u x ∧ ¬ G.Adj u y)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hxB : x ∈ B.filter (fun v => ¬ G.Adj u v) ↔ ¬ G.Adj u x := by
        simp [hx]
      have hyC : y ∈ C.filter (fun v => ¬ G.Adj u v) ↔ ¬ G.Adj u y := by
        simp [hy]
      by_cases hux : ¬ G.Adj u x
      · by_cases huy : ¬ G.Adj u y
        · rw [if_pos ⟨hxB.mpr hux, hyC.mpr huy⟩, if_pos ⟨hux, huy⟩]
        · rw [if_neg (fun h => huy (hyC.mp h.2)), if_neg (fun h => huy h.2)]
      · rw [if_neg (fun h => hux (hxB.mp h.1)), if_neg (fun h => hux h.1)]
    rw [hsum]
    exact card_nonadj G A x y hxy htf
  · rw [if_neg hxy]
    simp [hxy]

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 2, Case A: the exact polynomial identity. -/
theorem theorem2_caseA_identity (k N a : ℚ) :
    (3*k - N) * ((N - a) * (2*k - N + a) + (N - a) * (k - a)) - 3*N*(k - a)*(2*k - N + a)
      = (3*k - N) * (2*N - 3*k) * (a - N/3) + 3*N*(a - N/3)^2 := by ring

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 2, Case A: the two averaged bounds imply the potential bound `e(H) > 3N/(3k-N) E₀`. -/
theorem theorem2_caseA {k N a x y z E₀ : ℚ}
    (_hk : 0 < k) (_hN : 0 < N) (hNk : N < 3*k) (hka : a < k) (haN : N/3 ≤ a)
    (hd2 : 0 ≤ 2*N - 3*k)
    (hE : 0 < E₀) (_hNa : 0 < N - a)
    (hyz : (N - a) * E₀ < (y + z) * (k - a))
    (hx : (N - a) * E₀ < x * (2*k - N + a)) :
    3*N*E₀ < (x + y + z) * (3*k - N) := by
  have h1 : 0 < 3*k - N := by linarith
  have h2 : 0 < k - a := by linarith
  have h3 : 0 < 2*k - N + a := by nlinarith [haN, hNk]
  have hdel : 0 ≤ a - N/3 := by linarith
  have hid := theorem2_caseA_identity k N a
  have h5 : 0 ≤ (3*k - N) * (2*N - 3*k) * (a - N/3) + 3*N*(a - N/3)^2 :=
    add_nonneg (mul_nonneg (mul_nonneg h1.le hd2) hdel)
      (mul_nonneg (by nlinarith : (0:ℚ) ≤ 3*N) (sq_nonneg (a - N/3)))
  have hkey : 3*N*(k - a)*(2*k - N + a)
      ≤ (3*k - N) * ((N - a) * (2*k - N + a) + (N - a) * (k - a)) := by
    linarith
  have hA : (y + z)*(k - a)*(2*k - N + a) > (N - a)*E₀*(2*k - N + a) :=
    mul_lt_mul_of_pos_right hyz h3
  have hB : x*(2*k - N + a)*(k - a) > (N - a)*E₀*(k - a) :=
    mul_lt_mul_of_pos_right hx h2
  have hC : (x + y + z)*(k - a)*(2*k - N + a)
      > (N - a)*E₀*((2*k - N + a) + (k - a)) := by
    have e : (x + y + z)*(k - a)*(2*k - N + a)
        = (y + z)*(k - a)*(2*k - N + a) + x*(2*k - N + a)*(k - a) := by ring
    have e2 : (N - a)*E₀*((2*k - N + a) + (k - a))
        = (N - a)*E₀*(2*k - N + a) + (N - a)*E₀*(k - a) := by ring
    linarith [e, e2]
  have hD : 3*N*(k - a)*(2*k - N + a)*E₀
      ≤ (3*k - N) * ((N - a)*E₀*((2*k - N + a) + (k - a))) := by
    have eA : (3*k - N) * ((N - a)*E₀*((2*k - N + a) + (k - a)))
        = ((3*k - N)*((N - a)*(2*k - N + a) + (N - a)*(k - a)))*E₀ := by ring
    rw [eA]
    exact mul_le_mul_of_nonneg_right hkey hE.le
  have hC' : (3*k - N) * ((x + y + z)*(k - a)*(2*k - N + a))
      > (3*k - N) * ((N - a)*E₀*((2*k - N + a) + (k - a))) :=
    mul_lt_mul_of_pos_left hC h1
  have hE2 : (3*k - N) * ((x + y + z)*(k - a)*(2*k - N + a))
      > 3*N*(k - a)*(2*k - N + a)*E₀ := by
    have e : 3*N*(k - a)*(2*k - N + a)*E₀
        = (3*k - N) * ((N - a)*E₀*((2*k - N + a) + (k - a)))
          + (3*N*(k - a)*(2*k - N + a)*E₀
            - (3*k - N) * ((N - a)*E₀*((2*k - N + a) + (k - a)))) := by ring
    linarith
  have hpos : 0 < (k - a)*(2*k - N + a) := by nlinarith
  have hgoal : (k - a)*(2*k - N + a) * (3*N*E₀)
      < (k - a)*(2*k - N + a) * ((x + y + z)*(3*k - N)) := by
    have e1 : (k - a)*(2*k - N + a)*(3*N*E₀) = 3*N*(k - a)*(2*k - N + a)*E₀ := by ring
    have e2 : (k - a)*(2*k - N + a)*((x + y + z)*(3*k - N))
        = (3*k - N)*((x + y + z)*(k - a)*(2*k - N + a)) := by ring
    rw [e1, e2]
    exact hE2
  exact lt_of_mul_lt_mul_left hgoal hpos.le

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 2, Case C: exact AM-GM step `4(S(t) - 2ku) ≤ (2k-u)^2`. -/
theorem theorem2_caseC_amgm (k u t : ℚ) :
    4*(t*(2*k + u - t) - 2*k*u) ≤ (2*k - u)^2 := by
  have h : 4*(t*(2*k + u - t)) = (2*k + u)^2 - (2*t - 2*k - u)^2 := by ring
  nlinarith [sq_nonneg (2*t - 2*k - u)]

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 2, Case D: exact closing identity. -/
theorem theorem2_caseD (k u : ℚ) (h1 : k - u ≠ 0) (h2 : 2*k - u ≠ 0) :
    (k + u)/(k - u) - (2*k + u)^2/(2*k - u)^2 = 2*u^3/((k - u)*(2*k - u)^2) := by
  have hd : (k - u)*(2*k - u)^2 ≠ 0 := mul_ne_zero h1 (pow_ne_zero 2 h2)
  have e1 : ((k+u)/(k-u)) * ((k-u)*(2*k-u)^2) = (k+u)*(2*k-u)^2 := by
    field_simp [h1, h2]
  have e2 : ((2*k+u)^2/(2*k-u)^2) * ((k-u)*(2*k-u)^2) = (2*k+u)^2*(k-u) := by
    field_simp [h1, h2]
  rw [eq_div_iff hd, sub_mul, e1, e2]
  ring

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 3, Case 2a: exact polynomial certificate. -/
theorem theorem3_case2a_poly (x : ℚ) :
    (1-10*x)*((82 - 721*x) + x^2*(972 - 405*x))
      = 162*(1+x)^2 + 162*(1-x)^2 - 2025*x*(1-2*x)*(1-x)^2 - 242*(1-x)^2 := by ring

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 3, Case 2a: the certificate is positive for `x ∈ (0, 1/10)`. -/
theorem theorem3_case2a (x : ℚ) (hx0 : 0 < x) (hx1 : x < 1/10) :
    0 < 162*(1+x)^2 + 162*(1-x)^2 - 2025*x*(1-2*x)*(1-x)^2 - 242*(1-x)^2 := by
  have h1 : 0 < 1 - 10*x := by nlinarith
  have h2 : 0 < 82 - 721*x := by nlinarith
  have h3 : 0 < 972 - 405*x := by nlinarith
  have h5 : 0 ≤ x^2*(972 - 405*x) := mul_nonneg (sq_nonneg x) h3.le
  have h6 : 0 < 82 - 721*x + x^2*(972 - 405*x) := by linarith
  rw [← theorem3_case2a_poly x]
  exact mul_pos h1 h6

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 4, Case 1 arithmetic: adding the two averaged cross bounds. -/
theorem theorem4_case1 {k t ebc eb0c1 eb1c0 b0 c0 E₀ : ℚ}
    (htk : t < k) (hb0c1 : b0 * E₀ < (k - t) * eb0c1) (hc0b1 : c0 * E₀ < (k - t) * eb1c0)
    (hle : eb0c1 + eb1c0 ≤ ebc) :
    (b0 + c0) * E₀ < (k - t) * ebc := by
  have h1 : (b0 + c0)*E₀ < (k - t)*(eb0c1 + eb1c0) := by
    have h2 := add_lt_add hb0c1 hc0b1
    have e : (k - t)*(eb0c1 + eb1c0) = (k - t)*eb0c1 + (k - t)*eb1c0 := by ring
    linarith
  have h3 : (k - t)*(eb0c1 + eb1c0) ≤ (k - t)*ebc :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Corollary 4.1: degree ceiling per color class. -/
theorem corollary4_1 {n k a d eBC : ℚ} (h0 : 0 < n) (hnk : n = 2*k)
    (_hE : n^2 < 50*eBC) (havg : n^2*(n - a) + d*(50*eBC - n^2) < 50*k*eBC) :
    d*(50*eBC - n^2) + (k - a)*n^2 < 50*k*eBC := by
  have h1 : 0 < n - k := by nlinarith
  have hid : n^2*(n - a) - (k - a)*n^2 = n^2*(n - k) := by ring
  have h2 : 0 < n^2*(n - k) := mul_pos (pow_pos h0 2) h1
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Corollary 4.2: exact polynomial identity. -/
theorem corollary4_2_poly (n a : ℚ) :
    2*(n - a)*n^2 - 25*(n - 2*a)*a*(4*a - n)
      = (2*n - 5*a)*(8*a*(2*n - 5*a) + n*(n - 2*a)) := by ring

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Corollary 4.2: the two averaged bounds are jointly contradictory. -/
theorem corollary4_2 (n a eABeAC : ℚ) (h0 : 0 < n) (ha : 0 < a) (ha2 : a < 2*n/5)
    (hsum : 2*eABeAC < a*(4*a - n))
    (havg : 2*(n - a)*n^2 < 25*(n - 2*a)*2*eABeAC) : False := by
  have h1 : 0 < 2*n - 5*a := by nlinarith
  have h2 : 0 < n - 2*a := by nlinarith
  have h3 : 0 < 8*a*(2*n - 5*a) + n*(n - 2*a) := by nlinarith
  have h4 : 0 < 2*(n - a)*n^2 - 25*(n - 2*a)*a*(4*a - n) := by
    have e := corollary4_2_poly n a
    nlinarith
  have h5 : 25*(n - 2*a)*2*eABeAC < 25*(n - 2*a)*a*(4*a - n) := by
    have h := mul_lt_mul_of_pos_left hsum h2
    nlinarith [h]
  have h6 : 25*(n - 2*a)*a*(4*a - n) < 2*(n - a)*n^2 := by nlinarith
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 5a: a concave quadratic on `[0,1]` is bounded by an endpoint. -/
theorem theorem5a (a b c t : ℚ) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a (a + b - c) ≤ a + b*t - c*t^2 := by
  have hf : a + b*t - c*t^2 = (1-t)*a + t*(a + b - c) + c*t*(1-t) := by ring
  have h1 : 0 ≤ c*t*(1-t) := by
    have e1 : 0 ≤ c*t := mul_nonneg hc ht0
    have e2 : 0 ≤ 1 - t := by linarith
    exact mul_nonneg e1 e2
  have hle : min a (a + b - c) ≤ a := min_le_left _ _
  have hle2 : min a (a + b - c) ≤ a + b - c := min_le_right _ _
  have e1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 - t by linarith)
  have e2 := mul_le_mul_of_nonneg_left hle2 ht0
  have h3 : (1-t)*(min a (a + b - c)) + t*(min a (a + b - c)) = min a (a + b - c) := by ring
  have h4 : (1-t)*a + t*(a + b - c) + c*t*(1-t) ≥ min a (a + b - c) := by
    linarith
  rw [hf]
  exact h4

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 5b: triangle-free degree coupling. -/
theorem theorem5b {k a dA dB eAN E₀ : ℚ}
    (hk : 0 < k - a) (hdB : 0 < dB)
    (hle : eAN ≤ dB * (a - dA)) (havg : dB * E₀ < (k - a) * eAN) :
    E₀ < (k - a) * (a - dA) := by
  have h1 : dB * E₀ < (k - a) * (dB * (a - dA)) := by nlinarith [hle]
  nlinarith [hdB]

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Corollary 6.2: `(2n-5a)(10a-n) > 0` from `n^2/25 < a(n/2-a)`. -/
theorem corollary6_2 (n a : ℚ) (h : n^2/25 < a*(n/2 - a)) :
    (2*n - 5*a)*(10*a - n) > 0 := by
  have h1 : 50*(a*(n/2 - a) - n^2/25) > 0 := by linarith
  have hid : 50*(a*(n/2 - a) - n^2/25) = (2*n - 5*a)*(10*a - n) := by ring
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Corollary 6.1: `a(k-a) ≤ n^2/18` for `n/3 ≤ a ≤ n/2`. -/
theorem corollary6_1 (n a : ℚ) (hn : 0 < n) (ha : n/3 ≤ a) (hak : a ≤ n/2) :
    a*(n/2 - a) ≤ n^2/18 := by
  have h1 : a*(n/2 - a) - n^2/18 = -((a - n/3)*(a - n/6)) := by ring
  have h2 : 0 ≤ a - n/3 := by linarith
  have h3 : 0 ≤ n/2 - n/6 := by nlinarith
  have h4 : a - n/6 ≤ n/2 - n/6 := by linarith
  nlinarith [h2, h3, h4]

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Corollary 6.3: sharp quantile-degree cap in `H1`. -/
theorem corollary6_3 {n a α Δ : ℚ} (h0 : 0 < n) (hα : 5*α < 2*n)
    (hbound : n^2/25 + Δ*(n/2 - α) < a*(n/2 - a)) :
    Δ*(n/2 - α) < a*(n/2 - a) - n^2/25 ∧ 0 < n/2 - α := by
  constructor
  · linarith
  · nlinarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 6, Step 3 (sign cases 1-3): `max X 0 + max Y 0 ≤ k - a`. -/
theorem theorem6_termwise123 (X Y b c k a : ℚ) (hka : a < k)
    (hX : X ≤ b - (k - c)) (hY : Y ≤ c - (k - b)) (hbc : b + c = 2*k - a)
    (hXY : ¬(0 < X ∧ 0 < Y)) :
    max X 0 + max Y 0 ≤ k - a := by
  have hkey : c - (k - b) = k - a := by
    have e1 : c - (k - b) = b + c - k := by ring
    rw [e1, hbc]
    ring
  have hkey2 : b - (k - c) = k - a := by
    have e1 : b - (k - c) = b + c - k := by ring
    rw [e1, hbc]
    ring
  rw [hkey] at hY
  rw [hkey2] at hX
  by_cases hXle : X ≤ 0
  · rw [max_eq_right hXle]
    by_cases hYle : Y ≤ 0
    · rw [max_eq_right hYle]
      linarith
    · rw [max_eq_left (lt_of_not_ge hYle).le]
      linarith
  · rw [max_eq_left (lt_of_not_ge hXle).le]
    by_cases hYle : Y ≤ 0
    · rw [max_eq_right hYle]
      linarith
    · exact absurd ⟨lt_of_not_ge hXle, lt_of_not_ge hYle⟩ hXY

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 6, Step 3 (sign case 4): the overlap saving. -/
theorem theorem6_termwise4 (X Y a k α : ℚ)
    (hX : 0 < X) (hY : 0 < Y) (hsum : X + Y ≤ α - a) :
    max X 0 + max Y 0 ≤ (k - a) - (k - α) := by
  rw [max_eq_left hX.le, max_eq_left hY.le]
  have e : α - a = (k - a) - (k - α) := by ring
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 6: the quantile-pairing bound. -/
theorem theorem6 (eAB eAC a k α Δ : ℚ) (hΔ : 0 ≤ Δ) (hα : α ≤ k)
    (hsum : eAB + eAC + Δ*(k - α) ≤ a*(k - a)) :
    eAB + eAC ≤ a*(k - a) - Δ*(k - α) ∧ eAB + eAC ≤ a*(k - a) := by
  have hpos : 0 ≤ Δ*(k - α) := mul_nonneg hΔ (by linarith : 0 ≤ k - α)
  constructor <;> linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/- Theorem 9: binomial-averaging arithmetic. -/
theorem theorem9_arith {k t E₀ eT : ℚ} (hk : 2 ≤ k) (ht : k ≤ t) (hE₀ : 0 ≤ E₀)
    (havg : (t*(t-1))/(k*(k-1)) * E₀ ≤ eT) :
    (2*t - k)/k * E₀ ≤ eT := by
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have ht0 : 0 ≤ t := by nlinarith
  have h2 : t^2/k^2 ≤ t*(t-1)/(k*(k-1)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    have e : t*(t-1)*k^2 - t^2*k*(k-1) = t*k*(t-k) := by ring
    have htk : 0 ≤ t*k := mul_nonneg ht0 hk0.le
    have h3 : 0 ≤ t - k := by linarith
    have h4 : 0 ≤ t*k*(t-k) := by nlinarith [htk, h3]
    linarith
  have h3 : (2*t - k)/k ≤ t^2/k^2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    have e : t^2*k - (2*t - k)*k^2 = k*(t-k)^2 := by ring
    have h4 : 0 ≤ k*(t-k)^2 := mul_nonneg hk0.le (sq_nonneg (t-k))
    linarith
  have h4 : (2*t - k)/k * E₀ ≤ t^2/k^2 * E₀ := mul_le_mul_of_nonneg_right h3 hE₀
  have h5 : t^2/k^2 * E₀ ≤ t*(t-1)/(k*(k-1)) * E₀ := mul_le_mul_of_nonneg_right h2 hE₀
  linarith

/- ### Bridging `Set`-level `H1` hypotheses and `Finset`-level statements -/

section GraphLevel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- `eS` computes the `ncard` of the induced edge set used in `H1`. -/
lemma eS_eq_ncard (S : Finset V) :
    eS G S = (G.induce (↑S : Set V)).edgeSet.ncard := by
  rw [eS, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Independence is inherited by subsets. -/
lemma indep_subset {S T : Finset V} (h : Indep G S) (hsub : T ⊆ S) : Indep G T :=
  fun v hv w hw hne => h v (hsub hv) w (hsub hw) hne

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Independence of a `Finset` versus `G.IsIndepSet` on the coerced `Set`. -/
lemma indep_iff_isIndepSet (S : Finset V) :
    Indep G S ↔ G.IsIndepSet (↑S : Set V) := by
  constructor
  · intro h x hx y hy hne
    exact h x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
  · intro h v hv w hw hne hadj
    exact h (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw) hne hadj

omit [Fintype V] [DecidableEq V] in
/-- Degree into a subset is monotone in the subset. -/
lemma dS_mono (v : V) {Y Y' : Finset V} (h : Y ⊆ Y') : dS G v Y ≤ dS G v Y' := by
  unfold dS
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype V] [DecidableEq V] in
/-- Cross counts are monotone in both arguments. -/
lemma cross_mono {X X' Y Y' : Finset V} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    cross G X Y ≤ cross G X' Y' := by
  rw [cross_def X Y, cross_def X' Y']
  exact (Finset.sum_le_sum_of_subset hX).trans (Finset.sum_le_sum fun v _ => dS_mono v hY)

omit [Fintype V] in
lemma cross_union_left (X Y Z : Finset V) (h : Disjoint X Y) :
    cross G (X ∪ Y) Z = cross G X Z + cross G Y Z := by
  rw [cross_def (X ∪ Y) Z, cross_def X Z, cross_def Y Z, Finset.sum_union h]

lemma cross_union_right (X Y Z : Finset V) (h : Disjoint X Y) :
    cross G Z (X ∪ Y) = cross G Z X + cross G Z Y := by
  rw [cross_def Z (X ∪ Y), cross_def Z X, cross_def Z Y, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => dS_union v X Y h

omit [Fintype V] [DecidableEq V] in
lemma cross_zero_of_indep {I X Y : Finset V} (hI : Indep G I) (hX : X ⊆ I) (hY : Y ⊆ I) :
    cross G X Y = 0 := by
  have h : cross G X Y ≤ cross G I I := cross_mono hX hY
  rw [(indep_iff_cross_zero I).mp hI] at h
  exact Nat.eq_zero_of_le_zero h

/-- A disjoint union of two independent sets with no cross edges is independent. -/
lemma indep_union {X Y : Finset V} (h : Disjoint X Y) (hX : Indep G X) (hY : Indep G Y)
    (hxy : cross G X Y = 0) : Indep G (X ∪ Y) := by
  apply (indep_iff_cross_zero (X ∪ Y)).mpr
  rw [cross_union_left X Y (X ∪ Y) h, cross_union_right X Y X h, cross_union_right X Y Y h,
    (indep_iff_cross_zero X).mp hX, (indep_iff_cross_zero Y).mp hY, hxy, ← cross_symm X Y, hxy]

/-- The color class `i` of a coloring `c : V → Fin 3`. -/
def cls (c : V → Fin 3) (i : Fin 3) : Finset V := Finset.univ.filter (fun v => c v = i)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_cls {c : V → Fin 3} {i : Fin 3} {v : V} : v ∈ cls c i ↔ c v = i := by
  simp [cls]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma cls_indep (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (i : Fin 3) :
    Indep G (cls c i) := by
  intro v hv w hw _ hadj
  exact hc v w hadj (by rw [mem_cls.mp hv, mem_cls.mp hw])

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma cls_disjoint (c : V → Fin 3) {i j : Fin 3} (h : i ≠ j) : Disjoint (cls c i) (cls c j) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact h ((mem_cls.mp hv).symm.trans (mem_cls.mp hv'))

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma card_cls_sum (c : V → Fin 3) : ∑ i : Fin 3, (cls c i).card = Fintype.card V := by
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  simpa [cls] using h.symm

omit [DecidableRel G.Adj] in
/-- Restricting a coloring to `W` partitions `W` into three independent sets. -/
lemma cls_union (c : V → Fin 3) (W : Finset V) :
    ((W ∩ cls c 0) ∪ (W ∩ cls c 1)) ∪ (W ∩ cls c 2) = W := by
  ext v
  simp only [Finset.mem_union, Finset.mem_inter, mem_cls]
  by_cases hv : v ∈ W
  · have hv3 : c v = 0 ∨ c v = 1 ∨ c v = 2 := by omega
    rcases hv3 with h | h | h <;> simp [hv, h]
  · simp [hv]

/-- Edge count of a union of three pairwise disjoint independent sets. -/
lemma eS_triple {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : Indep G A) (hB : Indep G B) (hC : Indep G C) :
    eS G ((A ∪ B) ∪ C) = cross G A B + cross G A C + cross G B C := by
  rw [eS_union (A ∪ B) C (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), eS_union A B hAB,
    cross_union_left A B C hAB, (indep_iff_eS_zero A).mp hA, (indep_iff_eS_zero B).mp hB,
    (indep_iff_eS_zero C).mp hC]
  omega

/-- Restricting a coloring to `W`: `e(G[W])` is the sum of the three cross counts. -/
lemma eS_cls_split (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (W : Finset V) :
    eS G W = cross G (W ∩ cls c 0) (W ∩ cls c 1) + cross G (W ∩ cls c 0) (W ∩ cls c 2)
      + cross G (W ∩ cls c 1) (W ∩ cls c 2) := by
  have hi : ∀ i : Fin 3, Indep G (W ∩ cls c i) :=
    fun i => indep_subset (cls_indep c hc i) Finset.inter_subset_right
  have hd : ∀ i j : Fin 3, i ≠ j → Disjoint (W ∩ cls c i) (W ∩ cls c j) :=
    fun i j h => Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (cls_disjoint c h))
  calc eS G W = eS G (((W ∩ cls c 0) ∪ (W ∩ cls c 1)) ∪ (W ∩ cls c 2)) := by rw [cls_union c W]
    _ = _ := eS_triple (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide))
      (hi 0) (hi 1) (hi 2)

/-- Lemma 0 for two independent sets: `50 (k - |X|) e(X,Y) > |Y| n^2`. -/
lemma averaging_indep {n k : ℕ} (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (X Y : Finset V) (hdisj : Disjoint X Y) (hX : Indep G X) (hY : Indep G Y)
    (hXk : X.card < k) (hXY : k ≤ X.card + Y.card) :
    ((k - X.card : ℕ) : ℚ) * (cross G X Y : ℚ) > (Y.card : ℚ) * (((n : ℕ) ^ 2 : ℚ) / 50) := by
  have h := averaging X Y hdisj hY k hXk hXY (((n : ℕ) ^ 2 : ℚ) / 50) (fun S hS => by
    have h3 : ((n : ℕ) ^ 2 : ℚ) < 50 * (eS G S : ℚ) := by exact_mod_cast hstar S hS
    rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 50)]
    linarith)
  rw [(indep_iff_eS_zero X).mp hX] at h
  push_cast at h
  simpa using h

/-- Lemma 0 for arbitrary `X` and independent `Y`, with `E₀ = n^2/50`. -/
lemma averaging_E0 {n k : ℕ} (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (X Y : Finset V) (hdisj : Disjoint X Y) (hY : Indep G Y)
    (hXk : X.card < k) (hXY : k ≤ X.card + Y.card) :
    (Y.card : ℚ) * (eS G X : ℚ) + ((k - X.card : ℕ) : ℚ) * (cross G X Y : ℚ)
      > (Y.card : ℚ) * (((n : ℕ) ^ 2 : ℚ) / 50) := by
  have h := averaging X Y hdisj hY k hXk hXY (((n : ℕ) ^ 2 : ℚ) / 50) (fun S hS => by
    have h3 : ((n : ℕ) ^ 2 : ℚ) < 50 * (eS G S : ℚ) := by exact_mod_cast hstar S hS
    rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 50)]
    linarith)
  exact h

/-- The hypotheses of `OMA.R_Erdos128_erdos_128_R2_H3_R1.H1`, bundled for a fixed `V` and `G`. -/
structure H1Hyps (V : Type) [Fintype V] (G : SimpleGraph V) : Prop where
  hn : 12 ≤ Fintype.card V
  heven : Even (Fintype.card V)
  hcol : G.Colorable 3
  hconn : G.Connected
  hdense : 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard
  hupper : 500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2
  halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V
  hmindeg : ∀ v : V, Fintype.card V ≤ 25 * (G.neighborSet v).ncard
  hsumdeg : ∀ u v : V, u ≠ v →
    4 * Fintype.card V ≤ 25 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) + 3
  hlowdeg : ∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V
  hD2 : ∀ A : Set V, 37 * Fintype.card V ^ 2 <
    1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)
  hclass : ∀ (c : G.Coloring (Fin 3)) (i : Fin 3),
    37 * Fintype.card V < 250 * {v : V | c v = i}.ncard
  hC4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  hC5 : ∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  h2K2 : ∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d
  hstar : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The bundled hypotheses are exactly the hypothesis list of `H1`. -/
theorem H1_apply {V : Type} [Fintype V] {G : SimpleGraph V}
    (hH1 : OMA.R_Erdos128_erdos_128_R2_H3_R1.H1) (h : H1Hyps V G) : ¬ G.CliqueFree 3 :=
  hH1 V G h.hn h.heven h.hcol h.hconn h.hdense h.hupper h.halpha h.hmindeg h.hsumdeg h.hlowdeg
    h.hD2 h.hclass h.hC4 h.hC5 h.h2K2 h.hstar

omit [DecidableEq V] in
/-- Sparse-half hypothesis at `Finset` level. -/
lemma H1Hyps.star_finset {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : H1Hyps V G) (S : Finset V) (hS : S.card = Fintype.card V / 2) :
    50 * eS G S > Fintype.card V ^ 2 := by
  have hc : 2 * (↑S : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, hS]
    omega
  rw [eS_eq_ncard]
  exact h.hstar _ hc

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Independence-number hypothesis at `Finset` level. -/
lemma H1Hyps.alpha_finset {V : Type} [Fintype V] {G : SimpleGraph V} (h : H1Hyps V G)
    (I : Finset V) (hI : Indep G I) : 5 * I.card < 2 * Fintype.card V := by
  have hh := h.halpha (↑I) ((indep_iff_isIndepSet I).mp hI)
  rwa [Set.ncard_coe_finset] at hh

/-- `n = 2k` for `k = n / 2` under the parity hypothesis. -/
lemma H1Hyps.two_mul_half {V : Type} [Fintype V] {G : SimpleGraph V} (h : H1Hyps V G) :
    2 * (Fintype.card V / 2) = Fintype.card V := by
  obtain ⟨m, hm⟩ := h.heven
  omega


/- ### Theorem 4: neighborhood-complement bound and Petersen-threshold elimination -/

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Bridge between the `n^2/50` and `n^2` atom shapes for `linarith`. -/
theorem mul_div_bridge (x n2 : ℚ) : 50 * (x * (n2 / 50)) = x * n2 := by
  field_simp

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 4: rearranging the averaged bound for `B₁ ∪ C` against `B₀`. -/
theorem thm4_step_arith {b0 r2 ka ebc x n2 : ℚ} (hr : b0 = ka + r2)
    (h : b0 * (ebc - x) + r2 * x > b0 * (n2 / 50)) :
    50 * ka * x < b0 * (50 * ebc - n2) := by
  have hid : b0 * (ebc - x) + r2 * x = b0 * ebc - ka * x := by
    linear_combination (-x) * hr
  have h1 : 50 * (b0 * ebc - ka * x) > 50 * (b0 * (n2 / 50)) := by linarith
  have h2 : 50 * (b0 * (n2 / 50)) = b0 * n2 := by ring
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 4, Case 2 arithmetic. -/
theorem thm4_case2_arith {b0 kt ka n2 ebc x1 x2 : ℚ} (hb0 : 0 < b0) (hkt : 0 < kt) (hka : 0 < ka)
    (h1 : b0 * n2 < 50 * kt * x1) (h2 : x1 ≤ x2)
    (h3 : 50 * ka * x2 < b0 * (50 * ebc - n2)) : ka * n2 < kt * (50 * ebc - n2) := by
  have hA : b0 * ka * n2 < 50 * ka * kt * x1 := by
    have h5 := mul_lt_mul_of_pos_left h1 hka
    rw [show b0 * ka * n2 = ka * (b0 * n2) by ring,
      show 50 * ka * kt * x1 = ka * (50 * kt * x1) by ring]
    exact h5
  have hB : 50 * ka * kt * x1 ≤ 50 * ka * kt * x2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hC : 50 * ka * kt * x2 < kt * b0 * (50 * ebc - n2) := by
    have h5 := mul_lt_mul_of_pos_left h3 hkt
    rw [show 50 * ka * kt * x2 = kt * (50 * ka * x2) by ring,
      show kt * b0 * (50 * ebc - n2) = kt * (b0 * (50 * ebc - n2)) by ring]
    exact h5
  have hD : b0 * (ka * n2) < b0 * (kt * (50 * ebc - n2)) := by
    rw [show b0 * (ka * n2) = b0 * ka * n2 by ring,
      show b0 * (kt * (50 * ebc - n2)) = kt * b0 * (50 * ebc - n2) by ring]
    linarith
  exact lt_of_mul_lt_mul_left hD hb0.le

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 4, Case 4 arithmetic. -/
theorem thm4_case4_arith {b0 c0 ka kt T n2 ebc x1 x2 : ℚ} (hka : 0 ≤ ka) (hT : b0 + c0 = T)
    (hTk : T = ka + kt) (hle : ebc ≤ x1 + x2)
    (h1 : 50 * ka * x1 < b0 * (50 * ebc - n2)) (h2 : 50 * ka * x2 < c0 * (50 * ebc - n2)) :
    T * n2 < 50 * kt * ebc := by
  have hA : 50 * ka * ebc ≤ 50 * ka * (x1 + x2) := mul_le_mul_of_nonneg_left hle (by positivity)
  have hB : 50 * ka * (x1 + x2) < (b0 + c0) * (50 * ebc - n2) := by
    rw [show 50 * ka * (x1 + x2) = 50 * ka * x1 + 50 * ka * x2 by ring,
      show (b0 + c0) * (50 * ebc - n2) = b0 * (50 * ebc - n2) + c0 * (50 * ebc - n2) by ring]
    linarith
  have hC : 50 * ka * ebc < T * (50 * ebc - n2) := by rw [← hT]; linarith
  rw [hTk] at hC
  have e : (ka + kt) * (50 * ebc - n2) = 50 * ka * ebc + 50 * kt * ebc - (ka + kt) * n2 := by
    ring
  rw [e] at hC
  rw [hTk]
  linarith

/-- Theorem 4, Cases 1, 2 and 4 for an independent set `B₁ ∪ C₁ ⊆ B ∪ C`. -/
theorem thm4_cases124 {n k : ℕ} (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (B C B₁ C₁ : Finset V) (hB : Indep G B) (hC : Indep G C) (hBC : Disjoint B C)
    (hB₁ : B₁ ⊆ B) (hC₁ : C₁ ⊆ C) (hI : Indep G (B₁ ∪ C₁))
    (ka : ℕ) (hka : 1 ≤ ka) (hsum : B.card + C.card = k + ka)
    (htk : B₁.card + C₁.card < k)
    (hsplit : k ≤ B.card + C₁.card ∨ ¬ k ≤ C.card + B₁.card) :
    50 * (k - (B₁.card + C₁.card)) * cross G B C
      > (ka + (k - (B₁.card + C₁.card))) * n ^ 2 := by
  classical
  set B₀ := B \ B₁ with hB₀def
  set C₀ := C \ C₁ with hC₀def
  have hB₀sub : B₀ ⊆ B := Finset.sdiff_subset
  have hC₀sub : C₀ ⊆ C := Finset.sdiff_subset
  have hB₁le : B₁.card ≤ B.card := Finset.card_le_card hB₁
  have hC₁le : C₁.card ≤ C.card := Finset.card_le_card hC₁
  have hdB : Disjoint B₀ B₁ :=
    Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 hy
  have hdC : Disjoint C₀ C₁ :=
    Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 hy
  have hdB₁C : Disjoint B₁ C := Finset.disjoint_of_subset_left hB₁ hBC
  have hdBC₁ : Disjoint B C₁ := Finset.disjoint_of_subset_right hC₁ hBC
  have hB₁C₁ : Disjoint B₁ C₁ :=
    Finset.disjoint_left.mpr fun x hx hx' => Finset.disjoint_left.mp hBC (hB₁ hx) (hC₁ hx')
  have hBsplit : B₀ ∪ B₁ = B := by rw [hB₀def, Finset.sdiff_union_of_subset hB₁]
  have hCsplit : C₀ ∪ C₁ = C := by rw [hC₀def, Finset.sdiff_union_of_subset hC₁]
  have hB₀card : B₀.card = B.card - B₁.card := by
    rw [hB₀def, Finset.card_sdiff_of_subset hB₁]
  have hC₀card : C₀.card = C.card - C₁.card := by
    rw [hC₀def, Finset.card_sdiff_of_subset hC₁]
  have hIcard : (B₁ ∪ C₁).card = B₁.card + C₁.card := Finset.card_union_of_disjoint hB₁C₁
  have hkt : (k - (B₁ ∪ C₁).card : ℕ) = k - (B₁.card + C₁.card) := by rw [hIcard]
  have hIk : (B₁ ∪ C₁).card < k := by rw [hIcard]; exact htk
  have hIB₀ : Disjoint (B₁ ∪ C₁) B₀ := by
    refine Finset.disjoint_left.mpr fun x hx hx₀ => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_sdiff.mp hx₀).2 hx
    · exact Finset.disjoint_left.mp hBC (hB₀sub hx₀) (hC₁ hx)
  have hIC₀ : Disjoint (B₁ ∪ C₁) C₀ := by
    refine Finset.disjoint_left.mpr fun x hx hx₀ => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp hBC (hB₁ hx) (hC₀sub hx₀)
    · exact (Finset.mem_sdiff.mp hx₀).2 hx
  have hxB₁C₁ : cross G B₁ C₁ = 0 :=
    cross_zero_of_indep hI (fun x hx => Finset.mem_union.mpr (Or.inl hx))
      (fun x hx => Finset.mem_union.mpr (Or.inr hx))
  have hxB₁B₀ : cross G B₁ B₀ = 0 := cross_zero_of_indep hB hB₁ hB₀sub
  have hxC₁C₀ : cross G C₁ C₀ = 0 := cross_zero_of_indep hC hC₁ hC₀sub
  have hxIB₀ : cross G (B₁ ∪ C₁) B₀ = cross G B₀ C₁ := by
    rw [cross_union_left B₁ C₁ B₀ hB₁C₁, hxB₁B₀, zero_add, cross_symm]
  have hxIC₀ : cross G (B₁ ∪ C₁) C₀ = cross G B₁ C₀ := by
    rw [cross_union_left B₁ C₁ C₀ hB₁C₁, hxC₁C₀, add_zero]
  have hxBBC : cross G B C = cross G B₀ C + cross G B₁ C := by
    rw [← hBsplit, cross_union_left B₀ B₁ C hdB]
  have hxCCB : cross G B C = cross G B C₀ + cross G B C₁ := by
    rw [← hCsplit, cross_union_right C₀ C₁ B hdC]
  have hxBCsplit : cross G B₀ C = cross G B₀ C₀ + cross G B₀ C₁ := by
    rw [← hCsplit, cross_union_right C₀ C₁ B₀ hdC]
  have hxebc : cross G B C = cross G B₀ C₀ + cross G B₀ C₁ + cross G B₁ C₀ := by
    rw [hxBBC, hxBCsplit, ← hCsplit, cross_union_right C₀ C₁ B₁ hdC, hxB₁C₁]
    omega
  have hB₀C₀ : B₀.card + C₀.card = ka + (k - (B₁.card + C₁.card)) := by omega
  -- averaged bounds available whenever `k ≤ b + |C₁|` (resp. `k ≤ c + |B₁|`)
  have havgB₀ : k ≤ (B₁ ∪ C₁).card + B₀.card →
      (B₀.card : ℚ) * (((n : ℕ) ^ 2 : ℚ) / 50)
        < ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * (cross G B₀ C₁ : ℚ) := by
    intro hk1
    have h := averaging_indep hstar (B₁ ∪ C₁) B₀ hIB₀ hI (indep_subset hB hB₀sub) hIk hk1
    rw [hkt, hxIB₀] at h
    exact h
  have havgC₀ : k ≤ (B₁ ∪ C₁).card + C₀.card →
      (C₀.card : ℚ) * (((n : ℕ) ^ 2 : ℚ) / 50)
        < ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * (cross G B₁ C₀ : ℚ) := by
    intro hk1
    have h := averaging_indep hstar (B₁ ∪ C₁) C₀ hIC₀ hI (indep_subset hC hC₀sub) hIk hk1
    rw [hkt, hxIC₀] at h
    exact h
  -- the Case-2 step for `(B₁ ∪ C, B₀)`: valid when `|B₁| + c < k`
  have hstepB₀ : ¬ k ≤ C.card + B₁.card →
      50 * (ka : ℚ) * (cross G B₀ C : ℚ)
        < (B₀.card : ℚ) * (50 * (cross G B C : ℚ) - ((n : ℕ) ^ 2 : ℚ)) := by
    intro hk2
    have hdXB₀ : Disjoint (B₁ ∪ C) B₀ := by
      refine Finset.disjoint_left.mpr fun x hx hx₀ => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp hx₀).2 hx
      · exact Finset.disjoint_left.mp hBC (hB₀sub hx₀) hx
    have hXk : (B₁ ∪ C).card < k := by
      rw [Finset.card_union_of_disjoint hdB₁C]
      omega
    have hXY : k ≤ (B₁ ∪ C).card + B₀.card := by
      rw [Finset.card_union_of_disjoint hdB₁C]
      omega
    have h := averaging_E0 hstar (B₁ ∪ C) B₀ hdXB₀ (indep_subset hB hB₀sub) hXk hXY
    have hrid : (k - (B₁ ∪ C).card : ℕ) = k - (B₁.card + C.card) := by
      rw [Finset.card_union_of_disjoint hdB₁C]
    rw [hrid] at h
    have hx : cross G (B₁ ∪ C) B₀ = cross G B₀ C := by
      rw [cross_union_left B₁ C B₀ hdB₁C, hxB₁B₀, zero_add, cross_symm]
    rw [hx] at h
    have heS : (eS G (B₁ ∪ C) : ℚ) = (cross G B C : ℚ) - (cross G B₀ C : ℚ) := by
      rw [eS_union B₁ C hdB₁C, (indep_iff_eS_zero B₁).mp (indep_subset hB hB₁),
        (indep_iff_eS_zero C).mp hC]
      have hx' : cross G B₀ C + cross G B₁ C = cross G B C := by omega
      push_cast
      have hx'' : ((cross G B₀ C : ℕ) : ℚ) + ((cross G B₁ C : ℕ) : ℚ)
          = ((cross G B C : ℕ) : ℚ) := by exact_mod_cast hx'
      linarith
    rw [heS] at h
    have hrnat : ka + (k - (B₁.card + C.card)) = B₀.card := by omega
    have hr : (ka : ℚ) + ((k - (B₁.card + C.card) : ℕ) : ℚ) = (B₀.card : ℚ) := by
      exact_mod_cast hrnat
    exact thm4_step_arith hr.symm h
  -- the Case-2 step for `(B ∪ C₁, C₀)`: valid when `b + |C₁| < k`
  have hstepC₀ : ¬ k ≤ B.card + C₁.card →
      50 * (ka : ℚ) * (cross G B C₀ : ℚ)
        < (C₀.card : ℚ) * (50 * (cross G B C : ℚ) - ((n : ℕ) ^ 2 : ℚ)) := by
    intro hk2
    have hdXC₀ : Disjoint (B ∪ C₁) C₀ := by
      refine Finset.disjoint_left.mpr fun x hx hx₀ => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.disjoint_left.mp hBC hx (hC₀sub hx₀)
      · exact (Finset.mem_sdiff.mp hx₀).2 hx
    have hXk : (B ∪ C₁).card < k := by
      rw [Finset.card_union_of_disjoint hdBC₁]
      omega
    have hXY : k ≤ (B ∪ C₁).card + C₀.card := by
      rw [Finset.card_union_of_disjoint hdBC₁]
      omega
    have h := averaging_E0 hstar (B ∪ C₁) C₀ hdXC₀ (indep_subset hC hC₀sub) hXk hXY
    have hrid : (k - (B ∪ C₁).card : ℕ) = k - (B.card + C₁.card) := by
      rw [Finset.card_union_of_disjoint hdBC₁]
    rw [hrid] at h
    have hx : cross G (B ∪ C₁) C₀ = cross G B C₀ := by
      rw [cross_union_left B C₁ C₀ hdBC₁, hxC₁C₀, add_zero]
    rw [hx] at h
    have heS : (eS G (B ∪ C₁) : ℚ) = (cross G B C : ℚ) - (cross G B C₀ : ℚ) := by
      rw [eS_union B C₁ hdBC₁, (indep_iff_eS_zero B).mp hB,
        (indep_iff_eS_zero C₁).mp (indep_subset hC hC₁)]
      have hx' : cross G B C₀ + cross G B C₁ = cross G B C := by omega
      push_cast
      have hx'' : ((cross G B C₀ : ℕ) : ℚ) + ((cross G B C₁ : ℕ) : ℚ)
          = ((cross G B C : ℕ) : ℚ) := by exact_mod_cast hx'
      linarith
    rw [heS] at h
    have hrnat : ka + (k - (B.card + C₁.card)) = C₀.card := by omega
    have hr : (ka : ℚ) + ((k - (B.card + C₁.card) : ℕ) : ℚ) = (C₀.card : ℚ) := by
      exact_mod_cast hrnat
    exact thm4_step_arith hr.symm h
  -- the target inequality in ℚ form
  have hfin : ((ka + (k - (B₁.card + C₁.card)) : ℕ) : ℚ) * ((n : ℕ) ^ 2 : ℚ)
      < 50 * ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * (cross G B C : ℚ) := by
    have hksub : ((k - (B₁.card + C₁.card) : ℕ) : ℚ)
        = (k : ℚ) - ((B₁.card + C₁.card : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    have hcase2 : k ≤ B.card + C₁.card → ¬ k ≤ C.card + B₁.card →
        ((ka + (k - (B₁.card + C₁.card)) : ℕ) : ℚ) * ((n : ℕ) ^ 2 : ℚ)
          < 50 * ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * (cross G B C : ℚ) := by
      intro h1 h2
      have hB₀pos : (0 : ℚ) < (B₀.card : ℚ) := by
        have : 0 < B₀.card := by omega
        positivity
      have hkB : k ≤ (B₁ ∪ C₁).card + B₀.card := by omega
      have hh1 : (B₀.card : ℚ) * ((n : ℕ) ^ 2 : ℚ)
          < 50 * ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * (cross G B₀ C₁ : ℚ) := by
        have h4 := havgB₀ hkB
        have hbr := mul_div_bridge (B₀.card : ℚ) ((n : ℕ) ^ 2 : ℚ)
        linarith
      have hh2 : (cross G B₀ C₁ : ℚ) ≤ (cross G B₀ C : ℚ) := by
        exact_mod_cast cross_mono (Finset.Subset.refl B₀) hC₁
      have hh3 := hstepB₀ h2
      have hcase := thm4_case2_arith (b0 := (B₀.card : ℚ))
        (kt := ((k - (B₁.card + C₁.card) : ℕ) : ℚ)) (ka := (ka : ℚ)) (n2 := ((n : ℕ) ^ 2 : ℚ))
        (ebc := (cross G B C : ℚ)) (x1 := (cross G B₀ C₁ : ℚ)) (x2 := (cross G B₀ C : ℚ))
        hB₀pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hka) hh1 hh2 hh3
      have hexp : ((k - (B₁.card + C₁.card) : ℕ) : ℚ)
          * (50 * (cross G B C : ℚ) - ((n : ℕ) ^ 2 : ℚ))
          = 50 * ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * (cross G B C : ℚ)
            - ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * ((n : ℕ) ^ 2 : ℚ) := by ring
      rw [hexp] at hcase
      have hadd : ((ka + (k - (B₁.card + C₁.card)) : ℕ) : ℚ) * ((n : ℕ) ^ 2 : ℚ)
          = (ka : ℚ) * ((n : ℕ) ^ 2 : ℚ)
            + ((k - (B₁.card + C₁.card) : ℕ) : ℚ) * ((n : ℕ) ^ 2 : ℚ) := by
        push_cast
        ring
      rw [hadd]
      linarith
    rcases hsplit with h1 | h1
    · by_cases h2 : k ≤ C.card + B₁.card
      · -- Case 1: both pairwise sums reach `k`
        have hkB : k ≤ (B₁ ∪ C₁).card + B₀.card := by omega
        have hkB' : k ≤ (B₁ ∪ C₁).card + C₀.card := by omega
        have hh1 := havgB₀ hkB
        have hh2 := havgC₀ hkB'
        have hh1' : (B₀.card : ℚ) * (((n : ℕ) ^ 2 : ℚ) / 50)
            < ((k : ℚ) - ((B₁.card + C₁.card : ℕ) : ℚ)) * (cross G B₀ C₁ : ℚ) := by
          rw [← hksub]
          exact havgB₀ hkB
        have hh2' : (C₀.card : ℚ) * (((n : ℕ) ^ 2 : ℚ) / 50)
            < ((k : ℚ) - ((B₁.card + C₁.card : ℕ) : ℚ)) * (cross G B₁ C₀ : ℚ) := by
          rw [← hksub]
          exact havgC₀ hkB'
        have hle : (cross G B₀ C₁ : ℚ) + (cross G B₁ C₀ : ℚ) ≤ (cross G B C : ℚ) := by
          have hx' : cross G B₀ C₁ + cross G B₁ C₀ ≤ cross G B C := by omega
          exact_mod_cast hx'
        have hcase := theorem4_case1 (k := (k : ℚ)) (t := ((B₁.card + C₁.card : ℕ) : ℚ))
          (ebc := (cross G B C : ℚ)) (eb0c1 := (cross G B₀ C₁ : ℚ)) (eb1c0 := (cross G B₁ C₀ : ℚ))
          (b0 := (B₀.card : ℚ)) (c0 := (C₀.card : ℚ)) (E₀ := ((n : ℕ) ^ 2 : ℚ) / 50)
          (by exact_mod_cast htk) hh1' hh2' hle
        have hsumcast : (B₀.card : ℚ) + (C₀.card : ℚ)
            = ((ka + (k - (B₁.card + C₁.card)) : ℕ) : ℚ) := by
          have := hB₀C₀
          exact_mod_cast this
        rw [hsumcast, ← mul_div_assoc, div_lt_iff₀ (by norm_num : (0 : ℚ) < 50), ← hksub] at hcase
        linarith
      · exact hcase2 h1 h2
    · by_cases h2 : k ≤ B.card + C₁.card
      · exact hcase2 h2 h1
      · -- Case 4: both pairwise sums below `k`
        have hstep1 := hstepB₀ h1
        have hstep2 := hstepC₀ h2
        have hle : (cross G B C : ℚ) ≤ (cross G B₀ C : ℚ) + (cross G B C₀ : ℚ) := by
          have hx1 : cross G B₀ C₁ ≤ cross G B₀ C := cross_mono (Finset.Subset.refl B₀) hC₁
          have hx2 : cross G B₁ C₀ ≤ cross G B C₀ := cross_mono hB₁ (Finset.Subset.refl C₀)
          have hx' : cross G B C ≤ cross G B₀ C + cross G B C₀ := by omega
          exact_mod_cast hx'
        have hT : (B₀.card : ℚ) + (C₀.card : ℚ)
            = ((ka + (k - (B₁.card + C₁.card)) : ℕ) : ℚ) := by
          have := hB₀C₀
          exact_mod_cast this
        have hcase := thm4_case4_arith (b0 := (B₀.card : ℚ)) (c0 := (C₀.card : ℚ))
          (ka := (ka : ℚ)) (kt := ((k - (B₁.card + C₁.card) : ℕ) : ℚ))
          (T := ((ka + (k - (B₁.card + C₁.card)) : ℕ) : ℚ)) (n2 := ((n : ℕ) ^ 2 : ℚ))
          (ebc := (cross G B C : ℚ)) (x1 := (cross G B₀ C : ℚ)) (x2 := (cross G B C₀ : ℚ))
          (Nat.cast_nonneg _) hT (by push_cast; ring) hle hstep1 hstep2
        exact hcase
  exact_mod_cast hfin

/-- Theorem 4: the four exhaustive cases for an independent set inside `B ∪ C`. -/
theorem thm4_core {n k : ℕ} (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (B C B₁ C₁ : Finset V) (hB : Indep G B) (hC : Indep G C) (hBC : Disjoint B C)
    (hB₁ : B₁ ⊆ B) (hC₁ : C₁ ⊆ C) (hI : Indep G (B₁ ∪ C₁))
    (ka : ℕ) (hka : 1 ≤ ka) (hsum : B.card + C.card = k + ka)
    (htk : B₁.card + C₁.card < k) :
    50 * (k - (B₁.card + C₁.card)) * cross G B C
      > (ka + (k - (B₁.card + C₁.card))) * n ^ 2 := by
  by_cases h1 : k ≤ B.card + C₁.card
  · exact thm4_cases124 hstar B C B₁ C₁ hB hC hBC hB₁ hC₁ hI ka hka hsum htk (Or.inl h1)
  · by_cases h2 : k ≤ C.card + B₁.card
    · have hI2 : Indep G (C₁ ∪ B₁) := by rw [Finset.union_comm]; exact hI
      have h := thm4_cases124 hstar C B C₁ B₁ hC hB hBC.symm hC₁ hB₁ hI2 ka hka
        (by omega) (by omega) (Or.inl h2)
      have hcard : C₁.card + B₁.card = B₁.card + C₁.card := Nat.add_comm _ _
      rw [hcard] at h
      rw [cross_symm]
      exact h
    · exact thm4_cases124 hstar B C B₁ C₁ hB hC hBC hB₁ hC₁ hI ka hka hsum htk (Or.inr h2)

/-- Theorem 4 (graph level): for every proper 3-coloring `c` and every independent `I ⊆ C₁ ∪ C₂`
inside the last two color classes, `50 (k - |I|) e(C₁, C₂) > (n - |C₀| - |I|) n^2`. -/
theorem theorem4_graph {n k : ℕ} (hkn : n = 2 * k) (hk : 0 < k) (hnV : Fintype.card V = n)
    (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (halpha : ∀ I : Finset V, Indep G I → 5 * I.card < 2 * n)
    (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v)
    (I : Finset V) (hI : Indep G I) (hIsub : I ⊆ cls c 1 ∪ cls c 2) :
    50 * (k - I.card) * cross G (cls c 1) (cls c 2)
      > (n - (cls c 0).card - I.card) * n ^ 2 := by
  classical
  have hAind : Indep G (cls c 0) := cls_indep c hc 0
  have hBind : Indep G (cls c 1) := cls_indep c hc 1
  have hCind : Indep G (cls c 2) := cls_indep c hc 2
  have hBC : Disjoint (cls c 1) (cls c 2) := cls_disjoint c (by decide)
  have hcard : (cls c 0).card + (cls c 1).card + (cls c 2).card = n := by
    have h := card_cls_sum c
    rw [Fin.sum_univ_three, hnV] at h
    exact h
  have halphaA : 5 * (cls c 0).card < 2 * n := halpha _ hAind
  have hAk : (cls c 0).card < k := by omega
  set ka := k - (cls c 0).card with hkadef
  have hka : 1 ≤ ka := by omega
  have hsumB : (cls c 1).card + (cls c 2).card = k + ka := by omega
  set B₁ := I ∩ cls c 1 with hB₁def
  set C₁ := I ∩ cls c 2 with hC₁def
  have hIeq : B₁ ∪ C₁ = I := by
    rw [hB₁def, hC₁def]
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hx
      · exact hx
    · intro hx
      rcases Finset.mem_union.mp (hIsub hx) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hIcard2 : B₁.card + C₁.card = I.card := by
    have h1 : Disjoint B₁ C₁ :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hBC)
    have h2 := Finset.card_union_of_disjoint h1
    rw [hIeq] at h2
    exact h2.symm
  have hIk : B₁.card + C₁.card < k := by
    rw [hIcard2]
    have := halpha I hI
    omega
  have hI2 : Indep G (B₁ ∪ C₁) := by rw [hIeq]; exact hI
  have h := thm4_core hstar (cls c 1) (cls c 2) B₁ C₁ hBind hCind hBC
    (Finset.inter_subset_right) (Finset.inter_subset_right) hI2 ka hka hsumB hIk
  rw [hIcard2] at h
  have hconv : n - (cls c 0).card - I.card = ka + (k - I.card) := by omega
  rw [hconv]
  exact h

/-- Corollary 4.1 (graph level): the exact degree ceiling per color class. -/
theorem corollary4_1_graph {n k : ℕ} (hkn : n = 2 * k) (hk : 0 < k) (hnV : Fintype.card V = n)
    (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (halpha : ∀ I : Finset V, Indep G I → 5 * I.card < 2 * n)
    (hTF : G.CliqueFree 3) (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v)
    (u : V) (hu : u ∈ cls c 0) (hpos : n ^ 2 < 50 * cross G (cls c 1) (cls c 2)) :
    (dS G u (cls c 1) + dS G u (cls c 2) : ℚ)
      < (k : ℚ) - ((k - (cls c 0).card : ℕ) : ℚ) * ((n : ℕ) : ℚ) ^ 2
          / (50 * (cross G (cls c 1) (cls c 2) : ℚ) - ((n : ℕ) : ℚ) ^ 2) := by
  classical
  have hAind : Indep G (cls c 0) := cls_indep c hc 0
  have hBind : Indep G (cls c 1) := cls_indep c hc 1
  have hCind : Indep G (cls c 2) := cls_indep c hc 2
  have hBC : Disjoint (cls c 1) (cls c 2) := cls_disjoint c (by decide)
  have hNind : Indep G (G.neighborFinset u) := by
    intro v hv w hw _ hadj
    exact OMA.R_Erdos128_erdos_128_R2.not_adj_of_cliqueFree_three hTF hadj
      (G.adj_comm u w |>.mp (by simpa using hw)) (G.adj_comm u v |>.mp (by simpa using hv))
  have hNsub : G.neighborFinset u ⊆ cls c 1 ∪ cls c 2 := by
    intro x hx
    have hadj : G.Adj u x := by simpa using hx
    have hcux : c x ≠ 0 := by
      intro h0
      exact hc u x hadj (by rw [mem_cls.mp hu, h0])
    have h3 : c x = 1 ∨ c x = 2 := by omega
    rcases h3 with h | h
    · exact Finset.mem_union.mpr (Or.inl (mem_cls.mpr h))
    · exact Finset.mem_union.mpr (Or.inr (mem_cls.mpr h))
  have hT4 := theorem4_graph hkn hk hnV hstar halpha c hc (G.neighborFinset u) hNind hNsub
  have hd : (G.neighborFinset u).card = dS G u (cls c 1) + dS G u (cls c 2) := by
    have h4 : dS G u (cls c 1 ∪ cls c 2) = dS G u (cls c 1) + dS G u (cls c 2) :=
      dS_union u _ _ hBC
    have h5 : (G.neighborFinset u).card = dS G u (cls c 1 ∪ cls c 2) := by
      rw [dS_eq]
      have h6 : G.neighborFinset u ∩ (cls c 1 ∪ cls c 2) = G.neighborFinset u := by
        ext x
        simp only [Finset.mem_inter]
        exact ⟨fun h => h.1, fun h => ⟨h, hNsub h⟩⟩
      rw [h6]
    rw [h5]
    exact h4
  rw [hd] at hT4
  set d := (dS G u (cls c 1) + dS G u (cls c 2) : ℕ) with hddef
  have hdk : d < k := by
    have := halpha (G.neighborFinset u) hNind
    omega
  have hAk : (cls c 0).card < k := by
    have := halpha (cls c 0) (cls_indep c hc 0)
    omega
  have hdisjAN : Disjoint (cls c 0) (G.neighborFinset u) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have hadj : G.Adj u x := by simpa using hx'
    have hc0 : c x ≠ 0 := by
      intro h0
      exact hc u x hadj (by rw [mem_cls.mp hu, h0])
    exact hc0 (mem_cls.mp hx)
  have had : (cls c 0).card + d ≤ n := by
    have h8 := Finset.card_union_of_disjoint hdisjAN
    have h9 : (cls c 0) ∪ G.neighborFinset u ⊆ Finset.univ :=
      Finset.union_subset (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    have h10 := Finset.card_le_card h9
    rw [h8, hd, Finset.card_univ, hnV] at h10
    exact h10
  -- ℚ abbreviations
  set A : ℚ := ((cls c 0).card : ℚ) with hAq
  set N : ℚ := ((n : ℕ) : ℚ) with hNq
  set K : ℚ := ((k : ℕ) : ℚ) with hKq
  set E : ℚ := (cross G (cls c 1) (cls c 2) : ℚ) with hEq
  set Dg : ℚ := ((d : ℕ) : ℚ) with hDgq
  have hTAq : A + Dg + ((n - (cls c 0).card - d : ℕ) : ℚ) = N := by
    have h6 : (cls c 0).card + d + (n - (cls c 0).card - d) = n := by omega
    rw [hAq, hDgq, hNq]
    exact_mod_cast h6
  have hKDq : Dg + ((k - d : ℕ) : ℚ) = K := by
    have h6 : d + (k - d) = k := by omega
    rw [hDgq, hKq]
    exact_mod_cast h6
  have hknq : N = 2 * K := by rw [hNq, hKq]; exact_mod_cast hkn
  have hT4Q : ((n - (cls c 0).card - d : ℕ) : ℚ) * N ^ 2
      < 50 * ((k - d : ℕ) : ℚ) * E := by
    have h7 : ((n - (cls c 0).card - d : ℕ) : ℚ) * ((n ^ 2 : ℕ) : ℚ)
        < ((50 * (k - d) * cross G (cls c 1) (cls c 2) : ℕ) : ℚ) := by exact_mod_cast hT4
    push_cast at h7
    rw [hNq, hEq]
    exact h7
  have e1 : ((n - (cls c 0).card - d : ℕ) : ℚ) * N ^ 2
      = N ^ 3 - A * N ^ 2 - Dg * N ^ 2 := by
    rw [show ((n - (cls c 0).card - d : ℕ) : ℚ) = N - A - Dg by linarith]
    ring
  have e2 : 50 * ((k - d : ℕ) : ℚ) * E = 50 * K * E - 50 * Dg * E := by
    rw [show ((k - d : ℕ) : ℚ) = K - Dg by linarith]
    ring
  have e3 : ((k - (cls c 0).card : ℕ) : ℚ) * N ^ 2 = K * N ^ 2 - A * N ^ 2 := by
    have h7 : ((k - (cls c 0).card : ℕ) : ℚ) + A = K := by
      rw [hAq, hKq]
      have h6 : (k - (cls c 0).card) + (cls c 0).card = k := by omega
      exact_mod_cast h6
    rw [show ((k - (cls c 0).card : ℕ) : ℚ) = K - A by linarith]
    ring
  have eN : N ^ 3 = 2 * K * N ^ 2 := by
    rw [show N = 2 * K from hknq]
    ring
  have hkeyExp : ((k - (cls c 0).card : ℕ) : ℚ) * N ^ 2 + 50 * Dg * E - Dg * N ^ 2
      < 50 * K * E - K * N ^ 2 := by
    rw [e3]
    have h6 := hT4Q
    rw [e1, e2] at h6
    linarith
  have hDpos : (0 : ℚ) < 50 * E - N ^ 2 := by
    have h1 : ((n : ℕ) : ℚ) ^ 2 < 50 * (cross G (cls c 1) (cls c 2) : ℚ) := by
      exact_mod_cast hpos
    rw [hEq, hNq]
    linarith
  have hkey : ((k - (cls c 0).card : ℕ) : ℚ) * N ^ 2 + Dg * (50 * E - N ^ 2)
      < K * (50 * E - N ^ 2) := by
    rw [show Dg * (50 * E - N ^ 2) = 50 * Dg * E - Dg * N ^ 2 by ring,
      show K * (50 * E - N ^ 2) = 50 * K * E - K * N ^ 2 by ring]
    linarith
  have hfin : Dg < K - ((k - (cls c 0).card : ℕ) : ℚ) * N ^ 2 / (50 * E - N ^ 2) := by
    have hdiv : ((k - (cls c 0).card : ℕ) : ℚ) * N ^ 2 / (50 * E - N ^ 2)
        = ((k - (cls c 0).card : ℕ) : ℚ) * (N ^ 2 * (50 * E - N ^ 2)⁻¹) := by
      rw [div_eq_mul_inv]
      ring
    rw [lt_sub_iff_add_lt, hdiv]
    have hDne : (50 * E - N ^ 2) ≠ 0 := ne_of_gt hDpos
    have h1 : (Dg + ((k - (cls c 0).card : ℕ) : ℚ) * (N ^ 2 * (50 * E - N ^ 2)⁻¹))
        * (50 * E - N ^ 2)
        = Dg * (50 * E - N ^ 2) + ((k - (cls c 0).card : ℕ) : ℚ) * N ^ 2 := by
      field_simp
    have h2 : Dg + ((k - (cls c 0).card : ℕ) : ℚ) * (N ^ 2 * (50 * E - N ^ 2)⁻¹) < K ↔
        (Dg + ((k - (cls c 0).card : ℕ) : ℚ) * (N ^ 2 * (50 * E - N ^ 2)⁻¹))
          * (50 * E - N ^ 2) < K * (50 * E - N ^ 2) :=
      ⟨fun h => mul_lt_mul_of_pos_right h hDpos, fun h => by
        have h5 : (Dg + ((k - (cls c 0).card : ℕ) : ℚ) * (N ^ 2 * (50 * E - N ^ 2)⁻¹))
            * (50 * E - N ^ 2) * (50 * E - N ^ 2)⁻¹
            < K * (50 * E - N ^ 2) * (50 * E - N ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_right h (inv_pos.mpr hDpos)
        rw [mul_inv_cancel_right₀ hDne, mul_inv_cancel_right₀ hDne] at h5
        exact h5⟩
    rw [h2, h1]
    linarith
  rw [hDgq, hKq, hNq, hEq] at hfin
  have hgc : (dS G u (cls c 1) : ℚ) + (dS G u (cls c 2) : ℚ) = ((d : ℕ) : ℚ) := by
    rw [← Nat.cast_add, ← hddef]
  rw [hgc]
  exact hfin

/-- Corollary 4.2 (graph level): `100 e(C_i, C_j) > 3 n^2` for every pair of distinct colors. -/
theorem corollary4_2_graph {n k : ℕ} (hkn : n = 2 * k) (hk : 0 < k) (hn : 0 < n)
    (hnV : Fintype.card V = n)
    (hstar : ∀ S : Finset V, S.card = k → 50 * eS G S > n ^ 2)
    (halpha : ∀ I : Finset V, Indep G I → 5 * I.card < 2 * n)
    (hTF : G.CliqueFree 3) (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v)
    (h1 : 5 * (cls c 0).card > n) :
    100 * cross G (cls c 1) (cls c 2) > 3 * n ^ 2 := by
  classical
  have hAind : Indep G (cls c 0) := cls_indep c hc 0
  have hBind : Indep G (cls c 1) := cls_indep c hc 1
  have hCind : Indep G (cls c 2) := cls_indep c hc 2
  have hBC : Disjoint (cls c 1) (cls c 2) := cls_disjoint c (by decide)
  have hABdisj : Disjoint (cls c 0) (cls c 1) := cls_disjoint c (by decide)
  have hACdisj : Disjoint (cls c 0) (cls c 2) := cls_disjoint c (by decide)
  have hcard : (cls c 0).card + (cls c 1).card + (cls c 2).card = n := by
    have h := card_cls_sum c
    rw [Fin.sum_univ_three, hnV] at h
    exact h
  have halphaA : 5 * (cls c 0).card < 2 * n := halpha _ hAind
  have hAk : (cls c 0).card < k := by omega
  by_contra hcon
  rw [not_lt] at hcon
  set A : ℚ := ((cls c 0).card : ℚ) with hAq
  set N : ℚ := ((n : ℕ) : ℚ) with hNq
  set K : ℚ := ((k : ℕ) : ℚ) with hKq
  set E : ℚ := (cross G (cls c 1) (cls c 2) : ℚ) with hEq
  have hconQ : (100 : ℚ) * E ≤ 3 * N ^ 2 := by
    rw [hEq, hNq]
    exact_mod_cast hcon
  have hknq : N = 2 * K := by rw [hNq, hKq]; exact_mod_cast hkn
  -- per-vertex bound: `2 d(u) + n < 4 a` for all `u` in the first class
  have hdeg : ∀ u ∈ cls c 0, 2 * ((dS G u (cls c 1) + dS G u (cls c 2) : ℕ) : ℚ) + N < 4 * A := by
    intro u hu
    have hc0u : c u = 0 := mem_cls.mp hu
    have hNind : Indep G (G.neighborFinset u) := by
      intro v hv w hw _ hadj
      exact OMA.R_Erdos128_erdos_128_R2.not_adj_of_cliqueFree_three hTF hadj
        (G.adj_comm u w |>.mp (by simpa using hw)) (G.adj_comm u v |>.mp (by simpa using hv))
    have hNsub : G.neighborFinset u ⊆ cls c 1 ∪ cls c 2 := by
      intro x hx
      have hadj : G.Adj u x := by simpa using hx
      have hcux : c x ≠ 0 := by
        intro h0
        exact hc u x hadj (by rw [hc0u, h0])
      have h3 : c x = 1 ∨ c x = 2 := by omega
      rcases h3 with h | h
      · exact Finset.mem_union.mpr (Or.inl (mem_cls.mpr h))
      · exact Finset.mem_union.mpr (Or.inr (mem_cls.mpr h))
    have hNcard : (G.neighborFinset u).card = dS G u (cls c 1) + dS G u (cls c 2) := by
      have h4 : dS G u (cls c 1 ∪ cls c 2) = dS G u (cls c 1) + dS G u (cls c 2) :=
        dS_union u _ _ hBC
      have h5 : (G.neighborFinset u).card = dS G u (cls c 1 ∪ cls c 2) := by
        rw [dS_eq]
        have h6 : G.neighborFinset u ∩ (cls c 1 ∪ cls c 2) = G.neighborFinset u := by
          ext x
          simp only [Finset.mem_inter]
          exact ⟨fun hh => hh.1, fun hh => ⟨hh, hNsub hh⟩⟩
        rw [h6]
      rw [h5]
      exact h4
    have hT4 := theorem4_graph hkn hk hnV hstar halpha c hc (G.neighborFinset u) hNind hNsub
    rw [hNcard] at hT4
    set d : ℕ := dS G u (cls c 1) + dS G u (cls c 2) with hddef
    set Dg : ℚ := ((d : ℕ) : ℚ) with hDgq
    have hNk : d < k := by
      have h6 := halpha (G.neighborFinset u) hNind
      rw [hNcard] at h6
      omega
    have hdisj : Disjoint (cls c 0) (G.neighborFinset u) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      have hadj : G.Adj u x := by simpa using hx'
      have hcux : c x ≠ 0 := by
        intro h0
        exact hc u x hadj (by rw [hc0u, h0])
      exact hcux (mem_cls.mp hx)
    have hTA : (cls c 0).card + d + (n - (cls c 0).card - d) = n := by
      have h8 := Finset.card_union_of_disjoint hdisj
      have h9 : (cls c 0) ∪ G.neighborFinset u ⊆ Finset.univ :=
        Finset.union_subset (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      have h10 := Finset.card_le_card h9
      rw [h8, hNcard, Finset.card_univ, hnV] at h10
      omega
    have hTAq : A + Dg + ((n - (cls c 0).card - d : ℕ) : ℚ) = N := by
      have h6 := hTA
      rw [hAq, hDgq, hNq]
      exact_mod_cast h6
    have hKDq : Dg + ((k - d : ℕ) : ℚ) = K := by
      have h6 : d + (k - d) = k := by omega
      rw [hDgq, hKq]
      exact_mod_cast h6
    have hT4Q : (2 : ℚ) * (((n - (cls c 0).card - d : ℕ) : ℚ)) * N ^ 2
        < (100 : ℚ) * ((k - d : ℕ) : ℚ) * E := by
      rw [hNq, show ((n : ℕ) : ℚ) ^ 2 = ((n ^ 2 : ℕ) : ℚ) from (Nat.cast_pow n 2).symm]
      have h8q : (2 : ℚ) * (((n - (cls c 0).card - d : ℕ) : ℚ) * ((n ^ 2 : ℕ) : ℚ))
          < (100 : ℚ) * ((k - d : ℕ) : ℚ) * E := by
        rw [hEq]
        have h9 : ((n - (cls c 0).card - d : ℕ) : ℚ) * ((n ^ 2 : ℕ) : ℚ)
            < ((50 * (k - d) * cross G (cls c 1) (cls c 2) : ℕ) : ℚ) := by exact_mod_cast hT4
        rw [show ((50 * (k - d) * cross G (cls c 1) (cls c 2) : ℕ) : ℚ)
            = (50 : ℚ) * ((k - d : ℕ) : ℚ) * (cross G (cls c 1) (cls c 2) : ℚ) by push_cast; rfl]
          at h9
        linarith
      linarith
    have hB1 : (100 : ℚ) * ((k - d : ℕ) : ℚ) * E
        ≤ (3 : ℚ) * ((k - d : ℕ) : ℚ) * N ^ 2 := by
      have h6 : (100 * E) * ((k - d : ℕ) : ℚ) ≤ (3 * N ^ 2) * ((k - d : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right hconQ (Nat.cast_nonneg _)
      rw [show (100 * E) * ((k - d : ℕ) : ℚ) = (100 : ℚ) * ((k - d : ℕ) : ℚ) * E by ring,
        show (3 * N ^ 2) * ((k - d : ℕ) : ℚ) = (3 : ℚ) * ((k - d : ℕ) : ℚ) * N ^ 2 by ring] at h6
      exact h6
    have hchain : (2 : ℚ) * (((n - (cls c 0).card - d : ℕ) : ℚ)) * N ^ 2
        < (3 : ℚ) * ((k - d : ℕ) : ℚ) * N ^ 2 := by linarith
    have h2lt : (2 : ℚ) * ((n - (cls c 0).card - d : ℕ) : ℚ) < (3 : ℚ) * ((k - d : ℕ) : ℚ) := by
      by_contra hh
      rw [not_lt] at hh
      have hbad : (3 : ℚ) * ((k - d : ℕ) : ℚ) * N ^ 2
          ≤ (2 : ℚ) * ((n - (cls c 0).card - d : ℕ) : ℚ) * N ^ 2 := by
        have h5 := mul_le_mul_of_nonneg_right hh (sq_nonneg N)
        rw [show (3 * ((k - d : ℕ) : ℚ)) * N ^ 2
            = (3 : ℚ) * ((k - d : ℕ) : ℚ) * N ^ 2 by ring,
          show (2 * ((n - (cls c 0).card - d : ℕ) : ℚ)) * N ^ 2
            = (2 : ℚ) * ((n - (cls c 0).card - d : ℕ) : ℚ) * N ^ 2 by ring] at h5
        exact h5
      linarith
    linarith
  -- sum the per-vertex bound over the first class
  have hAne : (cls c 0).Nonempty := by
    have h6 : 0 < (cls c 0).card := by omega
    exact Finset.card_pos.mp h6
  obtain ⟨u₀, hu₀⟩ := hAne
  have hsumq : ∑ u ∈ cls c 0, (2 * ((dS G u (cls c 1) + dS G u (cls c 2) : ℕ) : ℚ))
      < ((cls c 0).card : ℚ) * (4 * A - N) := by
    have h6 : ∑ _u ∈ cls c 0, (4 * A - N) = ((cls c 0).card : ℚ) * (4 * A - N) := by
      simp
      ring
    rw [← h6]
    exact Finset.sum_lt_sum (fun u hu => by have := hdeg u hu; linarith)
      ⟨u₀, hu₀, by have := hdeg u₀ hu₀; linarith⟩
  have hsumcross : ∑ u ∈ cls c 0, ((dS G u (cls c 1) + dS G u (cls c 2) : ℕ) : ℚ)
      = ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ) := by
    have e1 : ∑ u ∈ cls c 0, ((dS G u (cls c 1) + dS G u (cls c 2) : ℕ) : ℚ)
        = ∑ u ∈ cls c 0, (dS G u (cls c 1) : ℚ) + ∑ u ∈ cls c 0, (dS G u (cls c 2) : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      push_cast
      ring
    rw [e1, ← Nat.cast_sum, ← Nat.cast_sum, cross_def, cross_def, Nat.cast_add]
  rw [← Finset.mul_sum, hsumcross] at hsumq
  -- `n < 4a`
  have hn4a : n < 4 * (cls c 0).card := by
    by_contra hh
    rw [not_lt] at hh
    have hdu := hdeg u₀ hu₀
    have hdnonneg : (0 : ℚ) ≤ ((dS G u₀ (cls c 1) + dS G u₀ (cls c 2) : ℕ) : ℚ) :=
      Nat.cast_nonneg _
    have hhq : N ≥ 4 * A := by rw [hNq, hAq]; exact_mod_cast hh
    linarith
  -- the two averaged bounds from Lemma 0
  have halphaB : 5 * (cls c 1).card < 2 * n := halpha _ hBind
  have halphaC : 5 * (cls c 2).card < 2 * n := halpha _ hCind
  have hABk : k ≤ (cls c 0).card + (cls c 1).card := by omega
  have hACk : k ≤ (cls c 0).card + (cls c 2).card := by omega
  have havg1 := averaging_indep hstar (cls c 0) (cls c 1) hABdisj hAind hBind hAk hABk
  have havg2 := averaging_indep hstar (cls c 0) (cls c 2) hACdisj hAind hCind hAk hACk
  have havg : (2 : ℚ) * (N - A) * N ^ 2
      < (25 : ℚ) * (N - 2 * A) * 2 * ((cross G (cls c 0) (cls c 1)
        + cross G (cls c 0) (cls c 2) : ℕ) : ℚ) := by
    have hBCna : ((cls c 1).card + (cls c 2).card : ℕ) + (cls c 0).card = n := by omega
    have hBCq : (((cls c 1).card + (cls c 2).card : ℕ) : ℚ) = N - A := by
      have h7 : (((cls c 1).card + (cls c 2).card : ℕ) : ℚ)
          + (((cls c 0).card : ℕ) : ℚ) = ((n : ℕ) : ℚ) := by exact_mod_cast hBCna
      rw [hNq, hAq]
      push_cast at h7 ⊢
      linarith
    have hkaq : ((k - (cls c 0).card : ℕ) : ℚ) + A = K := by
      have h6 : (k - (cls c 0).card) + (cls c 0).card = k := by omega
      rw [hAq, hKq]
      exact_mod_cast h6
    have hcomb : ((k - (cls c 0).card : ℕ) : ℚ)
        * ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ)
        > (((cls c 1).card + (cls c 2).card : ℕ) : ℚ) * (N ^ 2 / 50) := by
      rw [show ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ)
          = (cross G (cls c 0) (cls c 1) : ℚ) + (cross G (cls c 0) (cls c 2) : ℚ) by push_cast; rfl,
        show (((cls c 1).card + (cls c 2).card : ℕ) : ℚ) * (N ^ 2 / 50)
          = ((cls c 1).card : ℚ) * (N ^ 2 / 50) + ((cls c 2).card : ℚ) * (N ^ 2 / 50)
            by push_cast; ring,
        show ((k - (cls c 0).card : ℕ) : ℚ) * ((cross G (cls c 0) (cls c 1) : ℚ)
            + (cross G (cls c 0) (cls c 2) : ℚ))
          = ((k - (cls c 0).card : ℕ) : ℚ) * (cross G (cls c 0) (cls c 1) : ℚ)
            + ((k - (cls c 0).card : ℕ) : ℚ) * (cross G (cls c 0) (cls c 2) : ℚ) by ring,
        hNq]
      linarith
    have hbridge : (50 : ℚ) * ((((cls c 1).card + (cls c 2).card : ℕ) : ℚ) * (N ^ 2 / 50))
        = (((cls c 1).card + (cls c 2).card : ℕ) : ℚ) * N ^ 2 := mul_div_bridge _ _
    have h5 : (50 : ℚ) * ((k - (cls c 0).card : ℕ) : ℚ)
        * ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ)
        > (((cls c 1).card + (cls c 2).card : ℕ) : ℚ) * N ^ 2 := by
      have h6 := mul_lt_mul_of_pos_left hcomb (by norm_num : (0 : ℚ) < 50)
      rw [hbridge] at h6
      rw [show (50 : ℚ) * (((k - (cls c 0).card : ℕ) : ℚ)
            * ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ))
          = (50 : ℚ) * ((k - (cls c 0).card : ℕ) : ℚ)
            * ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ) by ring] at h6
      exact h6
    rw [hBCq] at h5
    have eK : (25 : ℚ) * (N - 2 * A) = (50 : ℚ) * ((k - (cls c 0).card : ℕ) : ℚ) := by linarith
    rw [eK]
    linarith
  have hsum : (2 : ℚ) * ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ)
      < A * (4 * A - N) := by
    have h5 : (2 : ℚ) * ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ)
        < ((cls c 0).card : ℚ) * (4 * A - N) := by
      have h6 := hsumq
      rw [hAq, hNq] at h6
      exact h6
    rw [hAq]
    linarith
  have h0q : (0 : ℚ) < N := by rw [hNq]; exact_mod_cast hn
  have haq : (0 : ℚ) < ((cls c 0).card : ℚ) := by
    have h6 : 0 < (cls c 0).card := by omega
    exact Nat.cast_pos.mpr h6
  have ha2 : A < 2 * N / 5 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 5), hAq, hNq]
    have h5 : (5 : ℚ) * ((cls c 0).card : ℚ) < 2 * ((n : ℕ) : ℚ) := by
      have h6 : (5 : ℚ) * (((cls c 0).card : ℕ) : ℚ) < 2 * ((n : ℕ) : ℚ) :=
        by exact_mod_cast halphaA
      exact h6
    linarith
  rw [hAq, hNq] at ha2
  exact corollary4_2 ((n : ℕ) : ℚ) ((cls c 0).card : ℚ)
    ((cross G (cls c 0) (cls c 1) + cross G (cls c 0) (cls c 2) : ℕ) : ℚ)
    (by exact_mod_cast hn) haq ha2 hsum havg
/- ### Theorem 2: the 3-colorable subgraph edge potential -/

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Divide a strict inequality by a positive factor. -/
theorem pos_div_lt (p q r : ℚ) (hr : 0 < r) (h : r * p > r * q) : p > q := by
  have e : r * (p - q) = r * p - r * q := by ring
  have h1 : 0 < r * (p - q) := by linarith
  have h2 : 0 < p - q := (mul_pos_iff_of_pos_left hr).mp h1
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Case B, sub-range `r ≤ 3/10`: `Q1` is decreasing on `(0, u]`. -/
theorem thm2_g_pos (r : ℚ) (h1 : 3 / 10 ≤ r) (h2 : r ≤ 3 / 5) :
    0 < 32 * r * (2 - r) ^ 2 - (4 + 4 * r - r ^ 2) ^ 2 := by
  set s : ℚ := (r - 3 / 10) * (10 / 3) with hsdef
  have hs0 : 0 ≤ s := by
    unfold s
    nlinarith
  have hs1 : s ≤ 1 := by
    unfold s
    nlinarith
  have hrs : r = 3 / 10 + (3 / 10) * s := by
    rw [hsdef]
    field_simp
    ring
  have h1s : 0 ≤ 1 - s := by linarith
  have hid : 32 * r * (2 - r) ^ 2 - (4 + 4 * r - r ^ 2) ^ 2
      = (16319 / 10000) * (1 - s) ^ 4 + (70276 / 5000) * s * (1 - s) ^ 3
        + (58314 / 2500) * s ^ 2 * (1 - s) ^ 2 + (15076 / 1250) * s ^ 3 * (1 - s)
        + (719 / 625) * s ^ 4 := by
    rw [hrs]
    ring
  rw [hid]
  have tA : (0 : ℚ) ≤ (16319 / 10000) * (1 - s) ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg h1s 4)
  have tB : (0 : ℚ) ≤ (70276 / 5000) * (s * (1 - s) ^ 3) :=
    mul_nonneg (by norm_num) (mul_nonneg hs0 (pow_nonneg h1s 3))
  have tC : (0 : ℚ) ≤ (58314 / 2500) * (s ^ 2 * (1 - s) ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hs0 2) (pow_nonneg h1s 2))
  have tD : (0 : ℚ) ≤ (15076 / 1250) * (s ^ 3 * (1 - s)) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hs0 3) h1s)
  have tE : (0 : ℚ) ≤ (719 / 625) * s ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hs0 4)
  by_cases hs : s ≤ 1 / 2
  · have hq1 : (1 / 2 : ℚ) ^ 4 ≤ (1 - s) ^ 4 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by linarith) 4
    have hhalf : (0 : ℚ) < (1 / 2) ^ 4 := by norm_num
    have hq1' : (0 : ℚ) < (1 - s) ^ 4 := by linarith
    have hA1 : (0 : ℚ) < (16319 / 10000) * (1 - s) ^ 4 :=
      mul_pos (by norm_num) hq1'
    linarith
  · have hq1 : (1 / 2 : ℚ) ^ 4 ≤ s ^ 4 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by have hs2 := not_le.mp hs; linarith) 4
    have hhalf : (0 : ℚ) < (1 / 2) ^ 4 := by norm_num
    have hq1' : (0 : ℚ) < s ^ 4 := by linarith
    have hE1 : (0 : ℚ) < (719 / 625) * s ^ 4 := mul_pos (by norm_num) hq1'
    linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Case B, sub-range `r ≥ 3/5`: `Q2` has negative discriminant. -/
theorem thm2_g2_pos (r : ℚ) (h1 : 3 / 5 ≤ r) (h2 : r ≤ 1) :
    0 < 4 * r ^ 2 * (1 + 4 * r) * (2 - r) - (1 + r) ^ 4 := by
  set s : ℚ := (r - 3 / 5) * (5 / 2) with hsdef
  have hs0 : 0 ≤ s := by
    unfold s
    nlinarith
  have hs1 : s ≤ 1 := by
    unfold s
    nlinarith
  have hrs : r = 3 / 5 + (2 / 5) * s := by
    rw [hsdef]
    field_simp
    ring
  have h1s : 0 ≤ 1 - s := by linarith
  have hid : 4 * r ^ 2 * (1 + 4 * r) * (2 - r) - (1 + r) ^ 4
      = (188 / 625) * (1 - s) ^ 4 + (632 / 125) * s * (1 - s) ^ 3
        + (368 / 25) * s ^ 2 * (1 - s) ^ 2 + (72 / 5) * s ^ 3 * (1 - s)
        + 4 * s ^ 4 := by
    rw [hrs]
    ring
  rw [hid]
  have tA : (0 : ℚ) ≤ (188 / 625) * (1 - s) ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg h1s 4)
  have tB : (0 : ℚ) ≤ (632 / 125) * (s * (1 - s) ^ 3) :=
    mul_nonneg (by norm_num) (mul_nonneg hs0 (pow_nonneg h1s 3))
  have tC : (0 : ℚ) ≤ (368 / 25) * (s ^ 2 * (1 - s) ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hs0 2) (pow_nonneg h1s 2))
  have tD : (0 : ℚ) ≤ (72 / 5) * (s ^ 3 * (1 - s)) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hs0 3) h1s)
  have tE : (0 : ℚ) ≤ 4 * s ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hs0 4)
  by_cases hs : s ≤ 1 / 2
  · have hq1 : (1 / 2 : ℚ) ^ 4 ≤ (1 - s) ^ 4 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by linarith) 4
    have hhalf : (0 : ℚ) < (1 / 2) ^ 4 := by norm_num
    have hq1' : (0 : ℚ) < (1 - s) ^ 4 := by linarith
    have hA1 : (0 : ℚ) < (188 / 625) * (1 - s) ^ 4 :=
      mul_pos (by norm_num) hq1'
    linarith
  · have hq1 : (1 / 2 : ℚ) ^ 4 ≤ s ^ 4 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by have hs2 := not_le.mp hs; linarith) 4
    have hhalf : (0 : ℚ) < (1 / 2) ^ 4 := by norm_num
    have hq1' : (0 : ℚ) < s ^ 4 := by linarith
    have hE1 : (0 : ℚ) < 4 * s ^ 4 := mul_pos (by norm_num) hq1'
    linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A quadratic with negative discriminant is positive. -/
theorem thm2_quad_pos (a b c t : ℚ) (ha : 0 < a) (hd : b ^ 2 - 4 * a * c < 0) :
    0 < a * t ^ 2 + b * t + c := by
  have e : a * (a * t ^ 2 + b * t + c) * 4 = (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  have h1 : 0 ≤ (2 * a * t + b) ^ 2 := sq_nonneg _
  have h2 : 0 < a * (a * t ^ 2 + b * t + c) * 4 := by
    rw [e]
    linarith
  have h3 : 0 < a * (a * t ^ 2 + b * t + c) := by
    have h4 : (0 : ℚ) < 4 * (a * (a * t ^ 2 + b * t + c)) := by
      rw [show 4 * (a * (a * t ^ 2 + b * t + c))
          = a * (a * t ^ 2 + b * t + c) * 4 by ring]
      exact h2
    have h5 : (4 : ℚ) * (a * (a * t ^ 2 + b * t + c)) > (4 : ℚ) * (0 : ℚ) := by
      rw [mul_zero]
      exact h4
    exact pos_div_lt _ _ 4 (by norm_num) h5
  exact (mul_pos_iff_of_pos_left ha).mp h3


omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 2, Case B1: `Q1 >= 0` on `(0, u]` for `5u <= 3k`. -/
theorem thm2_Q1 (k u t : ℚ) (hk : 0 < k) (hu : 0 < u) (ht : 0 < t) (htu : t ≤ u)
    (h5u : 5 * u ≤ 3 * k) :
    8 * k * t * (k - t) ≤ (u + t) * (2 * k - u) ^ 2 := by
  by_cases hu3 : 10 * u ≤ 3 * k
  · -- `Q1` is decreasing on `(0, u]` and `Q1(u) = 2u^3 > 0`
    have hbr : 8 * k * (t + u) - (4 * k ^ 2 + 4 * k * u - u ^ 2) ≤ 0 := by
      have hA : 8 * k * t ≤ 8 * k * u :=
        mul_le_mul_of_nonneg_left htu (by linarith : (0 : ℚ) ≤ 8 * k)
      have hB : 10 * u ≤ 3 * k := hu3
      have hD : 12 * k * u ≤ (36 / 10) * k * k := by
        have hD1 : (10 * u) * ((6 / 5) * k) ≤ (3 * k) * ((6 / 5) * k) :=
          mul_le_mul_of_nonneg_right hB (mul_nonneg (by norm_num) hk.le)
        have eD : (10 * u) * ((6 / 5) * k) = 12 * k * u := by ring
        have eD2 : (3 * k) * ((6 / 5) * k) = (36 / 10) * k * k := by ring
        rw [eD, eD2] at hD1
        exact hD1
      have hE : u * u ≤ (9 / 100) * k * k := by
        have hE1 : u ≤ (3 / 10) * k := by linarith
        have hE2 : u * u ≤ ((3 / 10) * k) * u :=
          mul_le_mul_of_nonneg_right hE1 hu.le
        have hE3 : ((3 / 10) * k) * u ≤ ((3 / 10) * k) * ((3 / 10) * k) :=
          mul_le_mul_of_nonneg_left hE1 (mul_nonneg (by norm_num) hk.le)
        have hE4 : ((3 / 10) * k) * ((3 / 10) * k) = (9 / 100) * k * k := by ring
        rw [hE4] at hE3
        linarith
      have hkk : (0 : ℚ) < k * k := by nlinarith [hk]
      have e1 : 8 * k * (t + u) - (4 * k ^ 2 + 4 * k * u - u ^ 2)
          = 8 * k * t + 4 * k * u + u * u - 4 * k * k := by ring
      rw [e1]
      linarith
    have eid : (u + t) * (2 * k - u) ^ 2 - 8 * k * t * (k - t)
        = ((u + u) * (2 * k - u) ^ 2 - 8 * k * u * (k - u))
          + (t - u) * (8 * k * (t + u) - (4 * k ^ 2 + 4 * k * u - u ^ 2)) := by ring
    have e2 : (u + u) * (2 * k - u) ^ 2 - 8 * k * u * (k - u) = 2 * u ^ 3 := by ring
    have hprod : 0 ≤ (t - u) * (8 * k * (t + u) - (4 * k ^ 2 + 4 * k * u - u ^ 2)) := by
      have e1 : (t - u) * (8 * k * (t + u) - (4 * k ^ 2 + 4 * k * u - u ^ 2))
          = (u - t) * ((4 * k ^ 2 + 4 * k * u - u ^ 2) - 8 * k * (t + u)) := by ring
      rw [e1]
      exact mul_nonneg (by linarith) (by linarith)
    have h2u3 : (0 : ℚ) < 2 * u ^ 3 := by positivity
    have hdiff : 2 * u ^ 3 ≤ (u + t) * (2 * k - u) ^ 2 - 8 * k * t * (k - t) := by
      rw [eid, ← e2]
      linarith
    linarith
  · -- `3/10 <= u/k <= 3/5`: negative discriminant via the Bernstein certificate
    have hu3' : 3 * k ≤ 10 * u := by linarith
    set r : ℚ := u / k with hrdef
    have hkne : k ≠ 0 := ne_of_gt hk
    have hr1 : 3 / 10 ≤ r := by
      rw [le_div_iff₀ hk]
      linarith
    have hr2 : r ≤ 3 / 5 := by
      rw [div_le_iff₀ hk]
      linarith
    have hg := thm2_g_pos r hr1 hr2
    have hru : u = r * k := by
      rw [hrdef, mul_comm]
      exact (div_mul_cancel₀ hkne).symm
    have e3 : (4 * k ^ 2 + 4 * k * u - u ^ 2) ^ 2 - 32 * k * u * (2 * k - u) ^ 2
        = -(k ^ 4) * (32 * r * (2 - r) ^ 2 - (4 + 4 * r - r ^ 2) ^ 2) := by
      rw [hru]
      ring
    have hdisc : (4 * k ^ 2 + 4 * k * u - u ^ 2) ^ 2 - 32 * k * u * (2 * k - u) ^ 2 < 0 := by
      rw [e3]
      have hpos : (0 : ℚ) < k ^ 4 := by positivity
      nlinarith
    have hpos : (0 : ℚ) < 8 * k * t ^ 2 - (4 * k ^ 2 + 4 * k * u - u ^ 2) * t
        + u * (2 * k - u) ^ 2 :=
      thm2_quad_pos (a := 8 * k) (b := -(4 * k ^ 2 + 4 * k * u - u ^ 2))
        (c := u * (2 * k - u) ^ 2) t (by positivity) hdisc
    have eQ : (u + t) * (2 * k - u) ^ 2 - 8 * k * t * (k - t)
        = 8 * k * t ^ 2 - (4 * k ^ 2 + 4 * k * u - u ^ 2) * t + u * (2 * k - u) ^ 2 := by ring
    linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Theorem 2, Case B2: `Q2 >= 0` for `3k <= 5u <= 5k`. -/
theorem thm2_Q2 (k u t a : ℚ) (hk : 0 < k) (hu : 0 < u) (huk : u ≤ k) (ht : 0 < t)
    (hat : t + a = k) (h3k : 3 * k ≤ 5 * u) :
    a * t * (k + 4 * u) ≤ u * (u + t) * (2 * k - u) := by
  set r : ℚ := u / k with hrdef
  have hkne : k ≠ 0 := ne_of_gt hk
  have hr1 : 3 / 5 ≤ r := by
    rw [le_div_iff₀ hk]
    linarith
  have hr2 : r ≤ 1 := by
    rw [div_le_iff₀ hk]
    linarith
  have hg := thm2_g2_pos r hr1 hr2
  have hru : u = r * k := by
    rw [hrdef, mul_comm]
    exact (div_mul_cancel₀ hkne).symm
  have e3 : (k + u) ^ 4 - 4 * (k + 4 * u) * u ^ 2 * (2 * k - u)
      = -(k ^ 4) * (4 * r ^ 2 * (1 + 4 * r) * (2 - r) - (1 + r) ^ 4) := by
    rw [hru]
    ring
  have hdisc : (k + u) ^ 4 - 4 * (k + 4 * u) * u ^ 2 * (2 * k - u) < 0 := by
    rw [e3]
    have hpos : (0 : ℚ) < k ^ 4 := by positivity
    nlinarith
  have hpos : (0 : ℚ) < (k + 4 * u) * t ^ 2 - (k + u) ^ 2 * t + u ^ 2 * (2 * k - u) :=
    thm2_quad_pos (a := k + 4 * u) (b := -(k + u) ^ 2) (c := u ^ 2 * (2 * k - u)) t
      (by linarith) hdisc
  have eQ : u * (u + t) * (2 * k - u) - a * t * (k + 4 * u)
      = (k + 4 * u) * t ^ 2 - (k + u) ^ 2 * t + u ^ 2 * (2 * k - u) := by
    linear_combination (k - t - a) * hat + t * hat
  linarith

end GraphLevel

end Erdos128.R2H3R1


