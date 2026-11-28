import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1

/-! # scratch -/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1

section TauOneCore

/-- Theorem 3A (1): if `G - v₀` has a proper 3-coloring `c` (as a function on `V`) and `G` is not
3-colorable, then `G` has a proper 4-coloring with singleton color class `{v₀}` whose other three
classes are the classes of `c`, and `v₀` has a neighbor in each class of `c`. -/
theorem tau_one_four_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnot3 : ¬ G.Colorable 3) (v₀ : V) (c : V → Fin 3)
    (hc : ∀ u w : V, G.Adj u w → u ≠ v₀ → w ≠ v₀ → c u ≠ c w) :
    ∃ c' : G.Coloring (Fin 4), (∀ v, c' v = 3 ↔ v = v₀) ∧
      (∀ v, v ≠ v₀ → c' v = (c v).castSucc) ∧
      ∀ i : Fin 3, 1 ≤ {v | G.Adj v₀ v ∧ c v = i}.ncard := by
  classical
  have hneigh : ∀ i : Fin 3, ∃ x, G.Adj v₀ x ∧ c x = i := by
    intro i
    by_contra hnone
    push Not at hnone
    refine hnot3 ⟨SimpleGraph.Coloring.mk (fun v => if v = v₀ then i else c v) ?_⟩
    intro u w huw
    have huw' : u ≠ w := G.ne_of_adj huw
    by_cases h1 : u = v₀
    · by_cases h2 : w = v₀
      · exact absurd (h1.trans h2.symm) huw'
      · simp only [if_pos h1, if_neg h2]
        exact fun h => hnone w (h1 ▸ huw) h.symm
    · by_cases h2 : w = v₀
      · simp only [if_neg h1, if_pos h2]
        exact fun h => hnone u (h2 ▸ huw.symm) h
      · simp only [if_neg h1, if_neg h2]
        exact hc u w huw h1 h2
  have hcast : ∀ x : Fin 3, Fin.castSucc x ≠ 3 := by
    intro x hcon
    have hval : x.val = 3 := congrArg Fin.val hcon
    have := x.isLt
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v = v₀ then 3 else (c v).castSucc) ?_, ?_, ?_, ?_⟩
  · intro u w huw
    have huw' : u ≠ w := G.ne_of_adj huw
    by_cases h1 : u = v₀
    · by_cases h2 : w = v₀
      · exact absurd (h1.trans h2.symm) huw'
      · simp only [if_pos h1, if_neg h2]
        exact fun h => hcast _ h.symm
    · by_cases h2 : w = v₀
      · simp only [if_neg h1, if_pos h2]
        exact hcast _
      · simp only [if_neg h1, if_neg h2]
        exact fun hcon => hc u w huw h1 h2 (Fin.castSucc_injective 3 hcon)
  · intro v
    show (if v = v₀ then 3 else (c v).castSucc) = 3 ↔ v = v₀
    by_cases hv : v = v₀
    · simp [hv]
    · simp [hv]
      exact hcast _
  · intro v hv
    show (if v = v₀ then 3 else (c v).castSucc) = (c v).castSucc
    simp [hv]
  · intro i
    obtain ⟨x, hadj, hcx⟩ := hneigh i
    exact (Set.ncard_pos).mpr ⟨x, by simp [hcx, hadj]⟩

/-- Pure rational core of Theorem 3A (3). -/
lemma tau_one_algebra {n k a b d eAB eAD eBD : ℚ}
    (hn : 12 ≤ n) (hk_lo : 2 * k ≤ n)
    (ha0 : 0 ≤ a) (hba : b ≤ a) (hbd : d ≤ b) (habd : a + b + d = n - 1)
    (hka : 0 < k - a) (hkb : 0 < k - b) (_hk2 : b + d < 2 * k) (hkbc : k ≤ b + d)
    (h1 : (b + d) * n ^ 2 < 50 * (k - a) * (eAB + eAD))
    (h2 : d * n ^ 2 < 50 * (k - b) * eBD) :
    3 * (n - 1) * n ^ 2 < 25 * (n + 2) * (eAB + eAD + eBD) := by
  have hnpos : (0 : ℚ) < n := by linarith
  have hb0 : (0 : ℚ) ≤ b := by linarith
  have hd0 : (0 : ℚ) ≤ d := by linarith
  have hbc0 : (0 : ℚ) ≤ b + d := by linarith
  have hn2 : (0 : ℚ) < n ^ 2 := by positivity
  have hnp2 : (0 : ℚ) < n + 2 := by linarith
  have hap1 : (0 : ℚ) < a + 1 := by linarith
  have hn2a : (0 : ℚ) < n / 2 - a := by linarith
  have hk2pos : (0 : ℚ) < 2 * k - b - d := by linarith
  have hn2a' : (0 : ℚ) < n - 2 * a := by linarith
  have hka_le : k - a ≤ n / 2 - a := by linarith
  have hk2_le : 2 * k - b - d ≤ a + 1 := by linarith
  have hkbc0 : (0 : ℚ) ≤ b + d - k := by linarith
  have hbd0 : (0 : ℚ) ≤ b - d := by linarith
  -- (iv): (b + d) / (2k - b - d) ≤ d / (k - b)
  have hiv : (b + d) / (2 * k - b - d) ≤ d / (k - b) := by
    rw [div_le_div_iff₀ hk2pos hkb]
    have hid : (b + d) * (k - b) - d * (2 * k - b - d) = -(b - d) * (b + d - k) := by ring
    have hprod : (0 : ℚ) ≤ (b - d) * (b + d - k) := mul_nonneg hbd0 hkbc0
    linarith
  -- (iii): (b + d) / (a + 1) ≤ (b + d) / (2k - b - d)
  have hiii : (b + d) / (a + 1) ≤ (b + d) / (2 * k - b - d) :=
    div_le_div_of_nonneg_left hbc0 hk2pos hk2_le
  -- (ii): (b + d) / (n / 2 - a) ≤ (b + d) / (k - a)
  have hii : (b + d) / (n / 2 - a) ≤ (b + d) / (k - a) :=
    div_le_div_of_nonneg_left hbc0 hka hka_le
  -- (i): (b + d) / (n / 2 - a) + (b + d) / (a + 1) ≥ 6 * (n - 1) / (n + 2)
  have hbc_eq : b + d = n - 1 - a := by linarith
  have hi_sum : (b + d) / (n / 2 - a) + (b + d) / (a + 1) =
      (n - 1 - a) * (n + 2) / ((n - 2 * a) * (a + 1)) := by
    rw [hbc_eq, show n / 2 - a = (n - 2 * a) / 2 by ring]
    have hne1 : n - a * 2 ≠ 0 := by linarith
    have hne2 : a + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  have hdelta : (0 : ℚ) ≤ a - (n - 1) / 3 := by linarith
  have hsos : (n - 1 - a) * (n + 2) ^ 2 - 6 * (n - 1) * (n - 2 * a) * (a + 1) =
      (n + 2) * (n - 4) * (a - (n - 1) / 3) + 12 * (n - 1) * (a - (n - 1) / 3) ^ 2 := by ring
  have hi : 6 * (n - 1) / (n + 2) ≤ (b + d) / (n / 2 - a) + (b + d) / (a + 1) := by
    rw [hi_sum, div_le_div_iff₀ hnp2 (show (0 : ℚ) < (n - 2 * a) * (a + 1) by positivity)]
    have h1' : (0 : ℚ) ≤ (n + 2) * (n - 4) * (a - (n - 1) / 3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hdelta
    have h2' : (0 : ℚ) ≤ 12 * (n - 1) * (a - (n - 1) / 3) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    have hsos' : 6 * (n - 1) * (n - 2 * a) * (a + 1) ≤ (n - 1 - a) * (n + 2) ^ 2 := by
      linarith
    have heq1 : 6 * (n - 1) * ((n - 2 * a) * (a + 1)) = 6 * (n - 1) * (n - 2 * a) * (a + 1) := by
      ring
    have heq2 : (n - 1 - a) * (n + 2) * (n + 2) = (n - 1 - a) * (n + 2) ^ 2 := by ring
    rw [heq1, heq2]
    exact hsos'
  have hchain : 6 * (n - 1) / (n + 2) ≤ (b + d) / (k - a) + d / (k - b) := by linarith
  have h1' : (b + d) * n ^ 2 / (k - a) < 50 * (eAB + eAD) := (div_lt_iff₀ hka).mpr (by linarith)
  have h2' : d * n ^ 2 / (k - b) < 50 * eBD := (div_lt_iff₀ hkb).mpr (by linarith)
  have hcomb : n ^ 2 * ((b + d) / (k - a) + d / (k - b)) < 50 * (eAB + eAD + eBD) := by
    have hsplit : n ^ 2 * ((b + d) / (k - a) + d / (k - b)) =
        (b + d) * n ^ 2 / (k - a) + d * n ^ 2 / (k - b) := by ring
    rw [hsplit]
    linarith
  have hfinal : n ^ 2 * (6 * (n - 1) / (n + 2)) < 50 * (eAB + eAD + eBD) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hchain (sq_nonneg n)) hcomb
  have hmul := mul_lt_mul_of_pos_right hfinal hnp2
  have hid : n ^ 2 * (6 * (n - 1) / (n + 2)) * (n + 2) = 6 * (n - 1) * n ^ 2 := by
    field_simp [hnp2.ne']
  rw [hid] at hmul
  nlinarith only [hmul]


/-- Theorem 3A (1b): under the hypotheses of `tau_one_four_coloring`, `v₀` has degree at least `3`
(each color class of `c` contains a neighbor of `v₀`, and the classes partition `V - v₀`). -/
theorem tau_one_degree_ge_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnot3 : ¬ G.Colorable 3) (v₀ : V) (c : V → Fin 3)
    (hc : ∀ u w : V, G.Adj u w → u ≠ v₀ → w ≠ v₀ → c u ≠ c w) :
    3 ≤ (G.neighborSet v₀).ncard := by
  classical
  obtain ⟨c', _, _, hcls⟩ := tau_one_four_coloring G hnot3 v₀ c hc
  set S : Fin 3 → Finset V := fun i => (G.neighborFinset v₀).filter (fun v => c v = i) with hS
  have hcardS : ∀ i, 1 ≤ #(S i) := by
    intro i
    have h1 : ∀ v, v ∈ S i ↔ G.Adj v₀ v ∧ c v = i := by
      intro v
      simp only [hS, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    have h2 : 1 ≤ {v | G.Adj v₀ v ∧ c v = i}.ncard := hcls i
    rw [Set.ncard_eq_toFinset_card'] at h2
    refine le_trans h2 (Finset.card_le_card ?_)
    intro v hv
    simp only [Set.mem_toFinset] at hv
    exact (h1 v).mpr hv
  have hcov : S 0 ∪ S 1 ∪ S 2 = G.neighborFinset v₀ := by
    ext v
    simp only [hS, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ((hv | hv) | hv) <;> exact hv.1
    · intro hv
      generalize hc' : c v = x
      fin_cases x <;> simp [hv]
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro v hvi hvj
    have h1 := (Finset.mem_filter.mp hvi).2
    have h2 := (Finset.mem_filter.mp hvj).2
    exact hij (h1.symm.trans h2)
  have hcard : #(S 0) + #(S 1) + #(S 2) = (G.neighborSet v₀).ncard := by
    rw [← Finset.card_union_of_disjoint (hdisj 0 1 (by decide)),
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩),
      hcov, SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card']
  have h0 := hcardS 0
  have h1 := hcardS 1
  have h2 := hcardS 2
  omega

/-- Theorem 3A (2): every color class `C_i` of any proper 3-coloring `c` of `G - v₀` satisfies
`5 * |C_i| ≥ n - 3`. -/
theorem tau_one_class_lower {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (v₀ : V) (c : V → Fin 3)
    (hc : ∀ u w : V, G.Adj u w → u ≠ v₀ → w ≠ v₀ → c u ≠ c w) (i : Fin 3) :
    Fintype.card V ≤ 5 * {v | v ≠ v₀ ∧ c v = i}.ncard + 3 := by
  classical
  set C : Fin 3 → Finset V := fun j => Finset.univ.filter (fun v => v ≠ v₀ ∧ c v = j) with hC
  have hC_indep : ∀ j, ∀ u ∈ C j, ∀ w ∈ C j, ¬ G.Adj u w := by
    intro j u hu w hw hadj
    have hu' := Finset.mem_filter.mp hu
    have hw' := Finset.mem_filter.mp hw
    exact hc u w hadj hu'.2.1 hw'.2.1 (hu'.2.2.trans hw'.2.2.symm)
  have h5 : ∀ j, 5 * #(C j) < 2 * Fintype.card V := by
    intro j
    have h := five_mul_indep_lt_two_mul_card G hTF hH {v | v ≠ v₀ ∧ c v = j} (by
      intro u hu w hw _ hadj
      exact hC_indep j u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) hadj)
    rw [Set.ncard_eq_toFinset_card'] at h
    have hEq : {v | v ≠ v₀ ∧ c v = j}.toFinset = C j := by
      rw [hC]
      ext v
      simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rwa [hEq] at h
  have hdisj : ∀ j l : Fin 3, j ≠ l → Disjoint (C j) (C l) := by
    intro j l hjl
    rw [Finset.disjoint_left]; intro v hvj hvl
    have h1 := (Finset.mem_filter.mp hvj).2.2
    have h2 := (Finset.mem_filter.mp hvl).2.2
    exact hjl (h1.symm.trans h2)
  have hsum : #(C 0) + #(C 1) + #(C 2) = Fintype.card V - 1 := by
    have hu : C 0 ∪ C 1 ∪ C 2 = Finset.univ.erase v₀ := by
      ext v
      simp only [hC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        generalize hc' : c v = x
        fin_cases x <;> simp_all
    rw [← Finset.card_union_of_disjoint (hdisj 0 1 (by decide)),
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩),
      hu, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [Set.ncard_eq_toFinset_card' {v | v ≠ v₀ ∧ c v = i}]
  have hci : {v | v ≠ v₀ ∧ c v = i}.toFinset = C i := by
    rw [hC]
    ext v
    simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hci]
  have h0 := h5 0
  have h1 := h5 1
  have h2 := h5 2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;> omega

/-- Theorem 3A (3), core: `25 * (n + 2) * e(G - v₀) > 3 * (n - 1) * n^2` for every proper
3-coloring `c` of `G - v₀` (given as a function `V → Fin 3`). -/
theorem tau_one_edges_core {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (v₀ : V) (c : V → Fin 3)
    (hc : ∀ u w : V, G.Adj u w → u ≠ v₀ → w ≠ v₀ → c u ≠ c w) :
    3 * (Fintype.card V - 1) * Fintype.card V ^ 2 <
      25 * (Fintype.card V + 2) * (G.induce {v | v ≠ v₀}).edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hn1 : 1 ≤ n := by omega
  set C : Fin 3 → Finset V := fun i => Finset.univ.filter (fun v => v ≠ v₀ ∧ c v = i) with hC
  have hC_indep : ∀ i, ∀ u ∈ C i, ∀ w ∈ C i, ¬ G.Adj u w := by
    intro i u hu w hw hadj
    have hu' := Finset.mem_filter.mp hu
    have hw' := Finset.mem_filter.mp hw
    exact hc u w hadj hu'.2.1 hw'.2.1 (hu'.2.2.trans hw'.2.2.symm)
  have hC_lt : ∀ i, 5 * #(C i) < 2 * n := by
    intro i
    have h := five_mul_indep_lt_two_mul_card G hTF hH {v | v ≠ v₀ ∧ c v = i} (by
      intro u hu w hw _ hadj
      exact hC_indep i u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) hadj)
    rw [Set.ncard_eq_toFinset_card'] at h
    have hEq : {v | v ≠ v₀ ∧ c v = i}.toFinset = C i := by
      rw [hC]
      ext v
      simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rwa [hEq] at h
  have hC_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro v hvi hvj
    have h1 := (Finset.mem_filter.mp hvi).2.2
    have h2 := (Finset.mem_filter.mp hvj).2.2
    exact hij (h1.symm.trans h2)
  have hCov : C 0 ∪ C 1 ∪ C 2 = Finset.univ.erase v₀ := by
    ext v
    simp only [hC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      generalize hc' : c v = x
      fin_cases x <;> simp_all
  have hC_sum : #(C 0) + #(C 1) + #(C 2) = n - 1 := by
    rw [← Finset.card_union_of_disjoint (hC_disj 0 1 (by decide)),
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hC_disj 0 2 (by decide), hC_disj 1 2 (by decide)⟩),
      hCov, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
  have hex_ord : ∃ i0 i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      #(C i2) ≤ #(C i1) ∧ #(C i1) ≤ #(C i0) ∧ #(C i0) + #(C i1) + #(C i2) = n - 1 := by
    by_cases h01 : #(C 1) ≤ #(C 0)
    · by_cases h12 : #(C 2) ≤ #(C 1)
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, h01, hC_sum⟩
      · by_cases h02 : #(C 2) ≤ #(C 0)
        · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, h02, by omega⟩
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, by omega, by omega⟩
    · by_cases h02 : #(C 2) ≤ #(C 0)
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, by omega, by omega⟩
      · by_cases h12 : #(C 2) ≤ #(C 1)
        · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, h12, by omega⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega, by omega⟩
  obtain ⟨i0, i1, i2, h01, h02, h12, hcb, hba, habc⟩ := hex_ord
  set A := C i0 with hA
  set B := C i1 with hB
  set D := C i2 with hD
  set a := #A with ha
  set b := #B with hb
  set d := #D with hd
  have ha5 : 5 * a < 2 * n := hC_lt i0
  have hb5 : 5 * b < 2 * n := hC_lt i1
  have hd5 : 5 * d < 2 * n := hC_lt i2
  have hk_lo : 2 * k ≤ n := by omega
  have hk_hi : n ≤ 2 * k + 1 := by omega
  have hak : a < k := by omega
  have hbk : b < k := by omega
  have hkab : k ≤ a + b := by omega
  have hkad : k ≤ a + d := by omega
  have hkbd : k ≤ b + d := by omega
  have heAB := cross_edges_gt_of_indep G hH (hC_disj i0 i1 h01) (hC_indep i0) (hC_indep i1)
    (by change a < k; exact hak) (by change k ≤ a + b; exact hkab)
  have heAD := cross_edges_gt_of_indep G hH (hC_disj i0 i2 h02) (hC_indep i0) (hC_indep i2)
    (by change a < k; exact hak) (by change k ≤ a + d; exact hkad)
  have heBD := cross_edges_gt_of_indep G hH (hC_disj i1 i2 h12) (hC_indep i1) (hC_indep i2)
    (by change b < k; exact hbk) (by change k ≤ b + d; exact hkbd)
  change b * n ^ 2 < 50 * (k - a) * (∑ w ∈ B, #(A.filter (G.Adj w))) at heAB
  change d * n ^ 2 < 50 * (k - a) * (∑ w ∈ D, #(A.filter (G.Adj w))) at heAD
  change d * n ^ 2 < 50 * (k - b) * (∑ w ∈ D, #(B.filter (G.Adj w))) at heBD
  set eAB := ∑ w ∈ B, #(A.filter (G.Adj w)) with heAB'
  set eAD := ∑ w ∈ D, #(A.filter (G.Adj w)) with heAD'
  set eBD := ∑ w ∈ D, #(B.filter (G.Adj w)) with heBD'
  -- Edge decomposition e(G - v₀) = e(A, B) + e(A, D) + e(B, D)
  have hcov : A ∪ B ∪ D = Finset.univ.erase v₀ := by
    ext v
    simp only [hA, hB, hD, hC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Finset.mem_erase]
    have hall : ∀ x : Fin 3, x = i0 ∨ x = i1 ∨ x = i2 := by
      fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> first
        | contradiction
        | (intro x; fin_cases x <;> simp)
    rcases hall (c v) with h | h | h
    · constructor
      · rintro ((h1 | h1) | h1) <;> exact h1.1
      · intro h1; exact Or.inl (Or.inl ⟨h1, h⟩)
    · constructor
      · rintro ((h1 | h1) | h1) <;> exact h1.1
      · intro h1; exact Or.inl (Or.inr ⟨h1, h⟩)
    · constructor
      · rintro ((h1 | h1) | h1) <;> exact h1.1
      · intro h1; exact Or.inr ⟨h1, h⟩
  have hedge_sum : (G.induce {v | v ≠ v₀}).edgeSet.ncard = eAB + eAD + eBD := by
    have hset : ((A ∪ B ∪ D : Finset V) : Set V) = {v | v ≠ v₀} := by
      rw [hcov]; ext v; simp
    rw [← hset]
    have hdAB : Disjoint A B := hC_disj i0 i1 h01
    have hdABD : Disjoint (A ∪ B) D :=
      Finset.disjoint_union_left.mpr ⟨hC_disj i0 i2 h02, hC_disj i1 i2 h12⟩
    have h2G : 2 * (G.induce ((A ∪ B ∪ D : Finset V) : Set V)).edgeSet.ncard =
        ∑ u ∈ A ∪ B ∪ D, #((A ∪ B ∪ D).filter (G.Adj u)) := two_mul_induce_edgeSet_ncard G _
    have hstep1 := sum_adj_union G hdABD
    have hstep2 := sum_adj_union_indep G hdAB (hC_indep i0)
    have hBB0 : ∑ u ∈ B, #(B.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => hC_indep i1 u hu v hv
    have hDD0 : ∑ u ∈ D, #(D.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun v hv => hC_indep i2 u hu v hv
    have hcross : ∑ w ∈ D, #((A ∪ B).filter (G.Adj w)) = eAD + eBD := by
      have h1 : ∀ w, #((A ∪ B).filter (G.Adj w)) = #(A.filter (G.Adj w)) + #(B.filter (G.Adj w)) := by
        intro w
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (hdAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [← heAD', ← heBD']
    rw [← heAB'] at hstep2
    omega
  -- Rational stage
  have hka_le : a ≤ k := by omega
  have hk2 : a ≤ 2 * k - b - d := by omega
  have hsum1 : (b + d) * n ^ 2 < 50 * (k - a) * (eAB + eAD) := by nlinarith only [heAB, heAD]
  have habcq : (a : ℚ) + (b : ℚ) + (d : ℚ) = (n : ℚ) - 1 := by
    have h0 : (((a + b + d : ℕ)) : ℚ) = ((n - 1 : ℕ) : ℚ) := by rw [habc]
    push_cast [Nat.cast_sub hn1] at h0
    exact h0
  have hq := tau_one_algebra (n := (n : ℚ)) (k := (k : ℚ)) (a := (a : ℚ)) (b := (b : ℚ))
    (d := (d : ℚ)) (eAB := (eAB : ℚ)) (eAD := (eAD : ℚ)) (eBD := (eBD : ℚ))
    (by exact_mod_cast hn12) (by exact_mod_cast hk_lo)
    (by exact_mod_cast (show 0 ≤ a by omega)) (by exact_mod_cast hba) (by exact_mod_cast hcb)
    habcq
    (by rw [sub_pos]; exact_mod_cast hak) (by rw [sub_pos]; exact_mod_cast hbk)
    (by exact_mod_cast (show b + d < 2 * k by omega)) (by exact_mod_cast hkbd)
    (by rw [← Nat.cast_sub hka_le]; exact_mod_cast hsum1)
    (by rw [← Nat.cast_sub hbk.le]; exact_mod_cast heBD)
  rw [hedge_sum]
  have hq' : 3 * ((n - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 <
      25 * ((n + 2 : ℕ) : ℚ) * (((eAB + eAD + eBD : ℕ)) : ℚ) := by
    push_cast [Nat.cast_sub hn1]
    exact hq
  exact_mod_cast hq'

/-- Induced-edge identity for the full vertex set. -/
lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ u : V, #((Finset.univ : Finset V).filter (G.Adj u)) := by
  have hcard : G.edgeSet.ncard = #G.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  congr 1
  ext v
  simp

/-- Edge count identity for deleting one vertex: `e(G) = e(G - v₀) + d(v₀)`. -/
lemma edgeSet_delete_add {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) :
    (G.induce {v | v ≠ v₀}).edgeSet.ncard + (G.neighborSet v₀).ncard = G.edgeSet.ncard := by
  set W := Finset.univ.erase v₀ with hWdef
  have hWcoe : ((W : Finset V) : Set V) = {v | v ≠ v₀} := by
    ext v; simp [hWdef]
  have hins : insert v₀ W = Finset.univ := by
    ext v; simp [hWdef]
  have hd : Disjoint ({v₀} : Finset V) W := Finset.disjoint_singleton_left.mpr (by simp [hWdef])
  have h2G := two_mul_edgeSet_ncard G
  have h2W := two_mul_induce_edgeSet_ncard G W
  have hsum := sum_adj_union_indep G hd (by
    rintro _ h1 _ h2
    rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    exact G.loopless.irrefl _)
  rw [Finset.singleton_union, hins] at hsum
  have hcross : ∑ w ∈ W, #(({v₀} : Finset V).filter (G.Adj w)) = #(W.filter (G.Adj v₀)) := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hadj : G.Adj v₀ w
    · have hsingle : ({v₀} : Finset V).filter (G.Adj w) = {v₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hadj.symm⟩⟩
      rw [hsingle, if_pos hadj]; simp
    · have hempty : ({v₀} : Finset V).filter (G.Adj w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact fun h => hadj h.symm
      rw [hempty, if_neg hadj]; simp
  have hfil : W.filter (G.Adj v₀) = G.neighborFinset v₀ := by
    ext v
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp only [hWdef, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hv : v = v₀
    · subst hv
      exact ⟨fun h => h.2, fun h => absurd h (G.loopless.irrefl v)⟩
    · exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  have hfilc : #(W.filter (G.Adj v₀)) = #(G.neighborFinset v₀) := congrArg Finset.card hfil
  have hN : #(G.neighborFinset v₀) = (G.neighborSet v₀).ncard := by
    rw [SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card']
  rw [hWcoe] at h2W
  omega

/-- Theorem 3A (3): `25 * (n + 2) * e(G) > 3 * (n - 1) * n^2 + 75 * (n + 2)`. -/
theorem tau_one_edges_gt {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3) (v₀ : V) (hcol : (G.induce {v | v ≠ v₀}).Colorable 3) :
    3 * (Fintype.card V - 1) * Fintype.card V ^ 2 + 75 * (Fintype.card V + 2) <
      25 * (Fintype.card V + 2) * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn
  have hex : ∃ c : V → Fin 3, ∀ u w : V, G.Adj u w → u ≠ v₀ → w ≠ v₀ → c u ≠ c w := by
    obtain ⟨col⟩ := hcol
    refine ⟨fun v => if h : v ≠ v₀ then col ⟨v, h⟩ else 0, ?_⟩
    intro u w huw hu hw
    show dite (u ≠ v₀) (fun h => col ⟨u, h⟩) (fun _ => 0) ≠
      dite (w ≠ v₀) (fun h => col ⟨w, h⟩) (fun _ => 0)
    have h1 : dite (u ≠ v₀) (fun h => col ⟨u, h⟩) (fun _ => 0) = col ⟨u, hu⟩ := dif_pos hu
    have h2 : dite (w ≠ v₀) (fun h => col ⟨w, h⟩) (fun _ => 0) = col ⟨w, hw⟩ := dif_pos hw
    rw [h1, h2]
    exact col.valid (SimpleGraph.induce_adj.mpr huw)
  obtain ⟨c, hc⟩ := hex
  have hcore := tau_one_edges_core G hTF hH v₀ c hc
  have hdeg := tau_one_degree_ge_three G hnot3 v₀ c hc
  have hadd := edgeSet_delete_add G v₀
  have hmul : 25 * (n + 2) * ((G.induce {v | v ≠ v₀}).edgeSet.ncard + (G.neighborSet v₀).ncard) =
      25 * (n + 2) * (G.induce {v | v ≠ v₀}).edgeSet.ncard +
        25 * (n + 2) * (G.neighborSet v₀).ncard := by ring
  have hdeg' : 75 * (n + 2) ≤ 25 * (n + 2) * (G.neighborSet v₀).ncard := by
    have := Nat.mul_le_mul_left (25 * (n + 2)) hdeg
    have h3 : 25 * (n + 2) * 3 = 75 * (n + 2) := by ring
    linarith
  nlinarith only [hcore, hadd, hmul, hdeg']

/-- Theorem 3A (3), integer form: `9 * e(G) > n^2` in the `tau_3 = 1` branch. -/
theorem tau_one_nine_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3) (v₀ : V) (hcol : (G.induce {v | v ≠ v₀}).Colorable 3) :
    Fintype.card V ^ 2 < 9 * G.edgeSet.ncard := by
  classical
  have hmain := tau_one_edges_gt G hTF hH hnot3 v₀ hcol
  set n := Fintype.card V with hn
  have hn1 : 1 ≤ n := by
    have := twelve_le_card G hTF hH
    omega
  by_contra hle
  push Not at hle
  have hmul1 := Nat.mul_lt_mul_of_pos_left hmain (show 0 < 9 by norm_num)
  have hle' : 25 * (n + 2) * (9 * G.edgeSet.ncard) ≤ 25 * (n + 2) * n ^ 2 :=
    Nat.mul_le_mul_left _ hle
  have heq : 25 * (n + 2) * (9 * G.edgeSet.ncard) = 9 * (25 * (n + 2) * G.edgeSet.ncard) := by
    ring
  rw [heq] at hle'
  have hineq : 9 * (3 * (n - 1) * n ^ 2 + 75 * (n + 2)) < 25 * (n + 2) * n ^ 2 := by
    linarith
  have hq : (9 * (3 * (n - 1) * n ^ 2 + 75 * (n + 2) : ℕ) : ℚ) < ((25 * (n + 2) * n ^ 2 : ℕ) : ℚ) :=
    by exact_mod_cast hineq
  push_cast [Nat.cast_sub hn1] at hq
  have hsos : (12 : ℚ) * (2 * (n : ℚ) ^ 3 - 77 * (n : ℚ) ^ 2 + 675 * (n : ℚ) + 1350) =
      24 * (n : ℚ) * ((n : ℚ) - 20) ^ 2 + (6 * (n : ℚ) - 125) ^ 2 + 575 := by ring
  have hnpos : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (Nat.zero_le n)
  have h1 : (0 : ℚ) ≤ 24 * (n : ℚ) * ((n : ℚ) - 20) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hnpos) (sq_nonneg _)
  have h2 : (0 : ℚ) ≤ (6 * (n : ℚ) - 125) ^ 2 := sq_nonneg _
  have hexp : 9 * (3 * ((n : ℚ) - 1) * (n : ℚ) ^ 2 + 75 * ((n : ℚ) + 2)) -
      25 * ((n : ℚ) + 2) * (n : ℚ) ^ 2 =
      2 * (n : ℚ) ^ 3 - 77 * (n : ℚ) ^ 2 + 675 * (n : ℚ) + 1350 := by ring
  nlinarith only [hq, hsos, hexp, h1, h2]

end TauOneCore


end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1
