import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1
set_option profiler true

/-! # scratch2 -/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1

section BipartitionCoupling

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



/-- Theorem 2A (Sharp Bipartition-Neighborhood Coupling): for every bipartition
`V = A ⊔ B` with `k ≤ |A|` and `1 ≤ |B|`, both `5 * e(A, B) < 2 * n * |B|` and
`(|A| * |B| - e(A, B)) * n^2 < 50 * (k * |B| - e(A, B)) * e(G[A])`. -/
theorem bipartition_coupling {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (A B : Finset V) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hAk : Fintype.card V / 2 ≤ #A) (hB1 : 1 ≤ #B) :
    5 * (∑ w ∈ B, #(A.filter (G.Adj w))) < 2 * Fintype.card V * #B ∧
    (#A * #B - ∑ w ∈ B, #(A.filter (G.Adj w))) * Fintype.card V ^ 2 <
      50 * (Fintype.card V / 2 * #B - ∑ w ∈ B, #(A.filter (G.Adj w))) *
        (G.induce (A : Set V)).edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  set eAB := ∑ w ∈ B, #(A.filter (G.Adj w)) with heABdef
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hsum : #A + #B = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  -- pick v₀ ∈ B with maximal A-degree
  have hBne : B.Nonempty := Finset.card_pos.mp hB1
  obtain ⟨v₀, hv₀B, hmax⟩ := Finset.exists_max_image B (fun v => #(A.filter (G.Adj v))) hBne
  set I := A.filter (G.Adj v₀) with hIdef
  have hIS : I ⊆ A := Finset.filter_subset _ _
  have hIleA : #I ≤ #A := Finset.card_le_card hIS
  have hIindep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := filter_adj_indep hTF A v₀
  have h5I : 5 * #I < 2 * n := by
    have h := five_mul_indep_lt_two_mul_card G hTF hH (I : Set V) (by
      intro x hx y hy _ hadj
      exact hIindep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hadj)
    rwa [Set.ncard_coe_finset] at h
  have hIk : #I < k := by omega
  -- (1): 5 * eAB < 2 * n * b
  have hmax' : ∀ w ∈ B, #(A.filter (G.Adj w)) ≤ #I := fun w hw => by simpa using hmax w hw
  have hbdi : eAB ≤ #I * #B := by
    calc eAB = ∑ w ∈ B, #(A.filter (G.Adj w)) := rfl
      _ ≤ ∑ _w ∈ B, #I := Finset.sum_le_sum (fun w hw => hmax' w hw)
      _ = #I * #B := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hpart1 : 5 * eAB < 2 * n * #B := by
    have h5b : 5 * #I * #B < 2 * n * #B := Nat.mul_lt_mul_of_pos_right h5I (by omega)
    have h5e : 5 * eAB ≤ 5 * (#I * #B) := Nat.mul_le_mul_left _ hbdi
    have hEq : 5 * (#I * #B) = 5 * #I * #B := by ring
    omega
  set eA := (G.induce (A : Set V)).edgeSet.ncard with heAdef
  have hA50 : n ^ 2 < 50 * eA := hH (A : Set V) (by rw [Set.ncard_coe_finset]; omega)
  -- averaging: (#A - #I) * n ^ 2 < 50 * (k - #I) * eA
  set K := A \ I with hKdef
  have hKcard : #K = #A - #I := by rw [hKdef, Finset.card_sdiff_of_subset hIS]
  have hdisjIK : Disjoint I K := Finset.disjoint_sdiff
  have hcovA : I ∪ K = A := Finset.union_sdiff_of_subset hIS
  have havg : (#A - #I) * n ^ 2 < 50 * (k - #I) * eA := by
    rw [← hKcard]
    by_cases hr : 2 ≤ k - #I
    · -- sharp two-term averaging via avg_union_gt
      have hrK : k - #I ≤ #K := by omega
      have hK2 : 2 ≤ #K := by omega
      have hbound : ∀ S ∈ K.powersetCard (k - #I),
          n ^ 2 < 25 * (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) := by
        intro S hS
        have hcard : #(I ∪ S) = k := by
          rw [Finset.card_union_of_disjoint (hdisjIK.mono_right (Finset.mem_powersetCard.mp hS).1),
            (Finset.mem_powersetCard.mp hS).2]
          omega
        have h50 := hH ((I ∪ S : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard]; omega)
        omega
      have hav := avg_union_gt G hdisjIK hr hrK hK2 (T := n ^ 2) hbound
      have hIsum : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun v hv => hIindep u hu v hv
      rw [hIsum, mul_zero, zero_add] at hav
      have hle : (k - #I) - 1 ≤ #K - 1 := by omega
      have hprod : (k - #I) * ((k - #I) - 1) * ∑ u ∈ K, #(K.filter (G.Adj u)) ≤
          (k - #I) * (#K - 1) * ∑ u ∈ K, #(K.filter (G.Adj u)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      have h2K := two_mul_induce_edgeSet_ncard G K
      have h2A := two_mul_induce_edgeSet_ncard G A
      rw [← heAdef] at h2A
      have hsumA := sum_adj_union G hdisjIK
      rw [hcovA, hIsum, zero_add] at hsumA
      have hlink : 25 * (2 * (k - #I) * (#K - 1) * ∑ w ∈ K, #(I.filter (G.Adj w)) +
          (k - #I) * (#K - 1) * ∑ u ∈ K, #(K.filter (G.Adj u))) =
          25 * ((k - #I) * (#K - 1)) * (2 * eA) := by
        have h2e : 2 * eA = 2 * ∑ w ∈ K, #(I.filter (G.Adj w)) +
            ∑ u ∈ K, #(K.filter (G.Adj u)) := by omega
        rw [h2e]
        ring
      have hkey2 : n ^ 2 * #K * (#K - 1) < 25 * ((k - #I) * (#K - 1)) * (2 * eA) := by
        omega
      have hkey3 : n ^ 2 * #K * (#K - 1) < 50 * (k - #I) * eA * (#K - 1) := by
        have hEq : 25 * ((k - #I) * (#K - 1)) * (2 * eA) = 50 * (k - #I) * eA * (#K - 1) := by
          ring
        omega
      have hposK : 0 < #K - 1 := by omega
      have hfinal : n ^ 2 * #K < 50 * (k - #I) * eA := Nat.lt_of_mul_lt_mul_right hkey3
      have hcomm : #K * n ^ 2 = n ^ 2 * #K := Nat.mul_comm _ _
      omega
    · -- k - #I = 1: average over singletons
      have hr1 : k - #I = 1 := by omega
      have hsingle : ∀ x ∈ K, n ^ 2 < 50 * #(I.filter (G.Adj x)) := by
        intro x hxK
        have hcard : #(I ∪ ({x} : Finset V)) = k := by
          rw [Finset.card_union_of_disjoint
            (hdisjIK.mono_right (Finset.singleton_subset_iff.mpr hxK)), Finset.card_singleton]
          omega
        have h50 := hH ((I ∪ ({x} : Finset V) : Finset V) : Set V) (by
          rw [Set.ncard_coe_finset, hcard]; omega)
        have hsplit : (G.induce ((I ∪ ({x} : Finset V) : Finset V) : Set V)).edgeSet.ncard =
            #(I.filter (G.Adj x)) := by
          have h2 := two_mul_induce_edgeSet_ncard G (I ∪ ({x} : Finset V))
          have hsumx := sum_adj_union_indep G
            (hdisjIK.mono_right (Finset.singleton_subset_iff.mpr hxK)) hIindep
          have hx0 : ∑ u ∈ ({x} : Finset V), #(({x} : Finset V).filter (G.Adj u)) = 0 := by
            rw [Finset.sum_singleton]
            simp
          rw [hx0, add_zero] at hsumx
          have hw : ∑ w ∈ ({x} : Finset V), #(I.filter (G.Adj w)) = #(I.filter (G.Adj x)) := by
            rw [Finset.sum_singleton]
          omega
        omega
      have hsumK : ∑ x ∈ K, #(I.filter (G.Adj x)) ≤ eA := by
        have h2A := two_mul_induce_edgeSet_ncard G A
        rw [← heAdef] at h2A
        have hsumA := sum_adj_union G hdisjIK
        rw [hcovA] at hsumA
        have hIsum : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun v hv => hIindep u hu v hv
        rw [hIsum, zero_add] at hsumA
        omega
      have hlt : #K * n ^ 2 < 50 * ∑ x ∈ K, #(I.filter (G.Adj x)) := by
        have hKpos : 0 < #K := by omega
        calc #K * n ^ 2 = ∑ _x ∈ K, n ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ < ∑ x ∈ K, 50 * #(I.filter (G.Adj x)) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                (fun x hx => hsingle x hx)
          _ = 50 * ∑ x ∈ K, #(I.filter (G.Adj x)) := by rw [Finset.mul_sum]
      have hfin : #K * n ^ 2 < 50 * (k - #I) * eA := by
        rw [hr1, Nat.mul_one]
        omega
      exact hfin
  -- side bounds on eAB
  have hAS : A ⊆ Finset.univ := Finset.subset_univ A
  have heABle : eAB ≤ #A * #B := by
    calc eAB = ∑ w ∈ B, #(A.filter (G.Adj w)) := rfl
      _ ≤ ∑ _w ∈ B, #A :=
          Finset.sum_le_sum (fun w _ => Finset.card_le_card (Finset.filter_subset _ _))
      _ = #A * #B := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2n5k : 2 * n ≤ 5 * k := by omega
  have heABlt : eAB < k * #B := by
    have h3 : 2 * n * #B ≤ 5 * k * #B := Nat.mul_le_mul_right #B h2n5k
    have h5 := hpart1
    have hEq : 5 * (k * #B) = 5 * k * #B := by ring
    omega
  -- (2.1): sharp coupling via the maximal-degree bound
  have hbpos : (0 : ℚ) < (#B : ℚ) := by exact_mod_cast (by omega : 0 < #B)
  have hX : (0 : ℚ) < 50 * (eA : ℚ) - (n : ℚ) ^ 2 := by
    have h50 : (n : ℚ) ^ 2 < 50 * (eA : ℚ) := by exact_mod_cast hA50
    linarith
  have hbdq : (eAB : ℚ) ≤ (#B : ℚ) * (#I : ℚ) := by
    have h := hbdi
    rw [Nat.mul_comm] at h
    exact_mod_cast h
  have hcast : (((#A - #I : ℕ)) : ℚ) * ((n : ℚ)) ^ 2 < 50 * (((k - #I : ℕ)) : ℚ) * (eA : ℚ) :=
    by exact_mod_cast havg
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
  have hcastb : (((#A : ℚ) - (#I : ℚ)) * ((n : ℚ)) ^ 2) * (#B : ℚ) <
      (50 * ((k : ℚ) - (#I : ℚ)) * (eA : ℚ)) * (#B : ℚ) :=
    mul_lt_mul_of_pos_right hcast hbpos
  have hkey : (((#B : ℚ)) * (#I : ℚ) - (eAB : ℚ)) * (((n : ℚ)) ^ 2 - 50 * (eA : ℚ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hfinq : (((#A * #B - eAB : ℕ)) : ℚ) * ((n : ℚ)) ^ 2 <
      50 * (((k * #B - eAB : ℕ)) : ℚ) * (eA : ℚ) := by
    rw [Nat.cast_sub heABle, Nat.cast_sub heABlt.le]
    push_cast
    nlinarith only [hcastb, hkey]
  have hfin : (#A * #B - eAB) * n ^ 2 < 50 * (k * #B - eAB) * eA := by
    exact_mod_cast hfinq
  exact ⟨hpart1, hfin⟩


/-- Pure rational endpoint-concavity core for Theorem 2B, Case 1 (`|B| ≤ 2n/5`): the quadratic
`x ↦ ((N - x) * x - M) * N^2 - 50 * D * (N * x / 2 - M)` is concave, so it suffices to check
its two endpoints `x = 5 * M / (2 * N)` and `x = 2 * N / 5`. -/
lemma del_sharp_case1 {N Bq Dq M : ℚ}
    (hN : 0 < N) (hBle : Bq ≤ 2 * N / 5) (hD0 : 0 ≤ Dq)
    (hDlt : Dq < 7 * N ^ 2 / 200)
    (hMpos : 0 < M) (hMlt : M < 2 * N * Bq / 5)
    (hbranch : (Dq ≤ 3 * N ^ 2 / 100 ∧ M = 3 * N ^ 2 / 20 - Dq) ∨
      (3 * N ^ 2 / 100 ≤ Dq ∧ M = 9 * Dq - 3 * N ^ 2 / 20)) :
    0 ≤ (N - Bq) * Bq * N ^ 2 - M * N ^ 2 - (25 * Dq * N * Bq - 50 * Dq * M) := by
  have h2N : (0 : ℚ) < 2 * N := by positivity
  set bL : ℚ := 5 * M / (2 * N) with hbL
  set bR : ℚ := 2 * N / 5 with hbR
  have h2NbL : 2 * N * bL = 5 * M := by
    rw [hbL]
    field_simp [h2N.ne']
  have h2NbR : 2 * N * bR = 4 * N ^ 2 / 5 := by
    rw [hbR]
    field_simp
    norm_num
  have hbL0 : (0 : ℚ) ≤ bL := by
    show (0 : ℚ) ≤ 5 * M / (2 * N)
    exact div_nonneg (by positivity) h2N.le
  have hbLlt : bL < Bq := by
    have h5 : 5 * M < 2 * N * Bq := by linarith
    have hlt : 2 * N * bL < 2 * N * Bq := by rw [h2NbL]; exact h5
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hbLle : bL ≤ bR := by
    have hB : 2 * N * Bq ≤ 4 * N ^ 2 / 5 := by
      have h1 := mul_le_mul_of_nonneg_left hBle h2N.le
      rw [← h2NbR]
      exact h1
    have h5 : 5 * M ≤ 4 * N ^ 2 / 5 := by linarith
    have hle : 2 * N * bL ≤ 2 * N * bR := by rw [h2NbL, h2NbR]; exact h5
    exact le_of_mul_le_mul_left hle h2N
  -- endpoint value at bL
  have hFLexpr : (0 : ℚ) ≤ (N - bL) * bL * N ^ 2 - M * N ^ 2 -
      (25 * Dq * N * bL - 50 * Dq * M) := by
    have hMbL : M = 2 * N * bL / 5 := by
      rw [h2NbL]
      field_simp
    have hid : (N - bL) * bL * N ^ 2 - M * N ^ 2 - (25 * Dq * N * bL - 50 * Dq * M) =
        bL * N * (3 * N ^ 2 / 5 - bL * N - 5 * Dq) := by
      rw [hMbL]
      ring
    rw [hid]
    have hfac : (0 : ℚ) ≤ 3 * N ^ 2 / 5 - bL * N - 5 * Dq := by
      have h5D : 5 * Dq < 7 * N ^ 2 / 40 := by nlinarith only [hDlt]
      have hbLN : bL * N ≤ 2 * N ^ 2 / 5 := by
        have h1 : bL * N ≤ bR * N := mul_le_mul_of_nonneg_right hbLle hN.le
        have hEq : bR * N = 2 * N ^ 2 / 5 := by rw [hbR]; ring
        linarith
      have hN2pos : (0 : ℚ) < N ^ 2 := by positivity
      linarith
    exact mul_nonneg (mul_nonneg hbL0 hN.le) hfac
  -- endpoint value at bR
  have hFRexpr : (0 : ℚ) ≤ (N - bR) * bR * N ^ 2 - M * N ^ 2 -
      (25 * Dq * N * bR - 50 * Dq * M) := by
    rcases hbranch with ⟨hle100, hM⟩ | ⟨hge100, hM⟩
    · have hid : (N - bR) * bR * N ^ 2 - M * N ^ 2 - (25 * Dq * N * bR - 50 * Dq * M) =
        (3 * N ^ 2 / 100 - Dq) * (3 * N ^ 2 + 50 * Dq) := by
        rw [hbR, hM]
        ring
      rw [hid]
      exact mul_nonneg (by linarith) (by positivity)
    · have hid : (N - bR) * bR * N ^ 2 - M * N ^ 2 - (25 * Dq * N * bR - 50 * Dq * M) =
        450 * (Dq - 3 * N ^ 2 / 100) * (Dq - 13 * N ^ 2 / 450) := by
        rw [hbR, hM]
        ring
      rw [hid]
      have h2 : 13 * N ^ 2 / 450 ≤ Dq := by
        have h13 : (13 : ℚ) / 450 ≤ 3 / 100 := by norm_num
        have h3 := mul_le_mul_of_nonneg_left h13 hN.le
        have hEq : 3 / 100 * N ^ 2 = 3 * N ^ 2 / 100 := by ring
        linarith
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  -- concavity identity
  have hid : (bR - bL) * ((N - Bq) * Bq * N ^ 2 - M * N ^ 2 - (25 * Dq * N * Bq - 50 * Dq * M)) =
      (bR - Bq) * ((N - bL) * bL * N ^ 2 - M * N ^ 2 - (25 * Dq * N * bL - 50 * Dq * M)) +
      (Bq - bL) * ((N - bR) * bR * N ^ 2 - M * N ^ 2 - (25 * Dq * N * bR - 50 * Dq * M)) +
      (bR - bL) * N ^ 2 * (Bq - bL) * (bR - Bq) := by ring
  have hRpos : (0 : ℚ) < bR - bL := by linarith
  have hprod1 : (0 : ℚ) ≤ (bR - Bq) * ((N - bL) * bL * N ^ 2 - M * N ^ 2 -
      (25 * Dq * N * bL - 50 * Dq * M)) := mul_nonneg (by linarith) hFLexpr
  have hprod2 : (0 : ℚ) ≤ (Bq - bL) * ((N - bR) * bR * N ^ 2 - M * N ^ 2 -
      (25 * Dq * N * bR - 50 * Dq * M)) := mul_nonneg (by linarith) hFRexpr
  have hprod3 : (0 : ℚ) ≤ (bR - bL) * N ^ 2 * (Bq - bL) * (bR - Bq) := by positivity
  have hall : (0 : ℚ) ≤ (bR - bL) * ((N - Bq) * Bq * N ^ 2 - M * N ^ 2 -
      (25 * Dq * N * Bq - 50 * Dq * M)) := by
    rw [hid]
    nlinarith only [hprod1, hprod2, hprod3]
  have hall0 : (bR - bL) * ((0 : ℚ)) ≤ (bR - bL) * ((N - Bq) * Bq * N ^ 2 - M * N ^ 2 -
      (25 * Dq * N * Bq - 50 * Dq * M)) := by
    have h0 : (bR - bL) * ((0 : ℚ)) = 0 := by ring
    rw [h0]
    exact hall
  exact le_of_mul_le_mul_left hall0 hRpos

/-- Pure rational SOS core for Theorem 2B, Case 2 (`2n/5 < |B|`). -/
lemma del_sharp_case2 {N Bq Dq M : ℚ}
    (hN : 0 < N) (hT : 0 < Bq - 2 * N / 5) (hTle : Bq - 2 * N / 5 ≤ N / 10)
    (hDlt : Dq < 7 * N ^ 2 / 200)
    (hbranch : (Dq ≤ 3 * N ^ 2 / 100 ∧ M = 3 * N ^ 2 / 25) ∨
      (3 * N ^ 2 / 100 < Dq ∧ M = 9 * Dq - 3 * N ^ 2 / 20)) :
    0 < ((N - Bq) * Bq - M) * N ^ 2 +
      (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * Dq) * (N * Bq / 2 - M) := by
  set T : ℚ := Bq - 2 * N / 5 with hTdef
  have hN2 : (0 : ℚ) < N / 2 := by positivity
  have hNsq : (0 : ℚ) < N ^ 2 := by positivity
  have hBqgt : 2 * N / 5 < Bq := by
    have h := hT
    rw [hTdef] at h
    linarith
  have hNBq : N ^ 2 / 5 < N * Bq / 2 := by
    have hprod : (0 : ℚ) < (Bq - 2 * N / 5) * (N / 2) := mul_pos hT hN2
    have hEq : (Bq - 2 * N / 5) * (N / 2) = N * Bq / 2 - N ^ 2 / 5 := by ring
    linarith
  rcases hbranch with ⟨hle100, hM⟩ | ⟨hlt100, hM⟩
  · -- Branch 1: M = 3 * N^2 / 25, Dq ≤ 3 * N^2 / 100; QU is decreasing in Dq
    rw [hM] at ⊢
    have hQM : (0 : ℚ) < N * Bq / 2 - 3 * N ^ 2 / 25 := by linarith
    have hidQ : ((N - Bq) * Bq - 3 * N ^ 2 / 25) * N ^ 2 +
        (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * (3 * N ^ 2 / 100)) * (N * Bq / 2 - 3 * N ^ 2 / 25) =
        T * N ^ 3 / 20 + 19 * T ^ 2 * N ^ 2 / 4 + 25 * T ^ 3 * N / 2 := by
      rw [hTdef]
      ring
    have hexp : (((N - Bq) * Bq - 3 * N ^ 2 / 25) * N ^ 2 +
        (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * Dq) * (N * Bq / 2 - 3 * N ^ 2 / 25)) -
        (((N - Bq) * Bq - 3 * N ^ 2 / 25) * N ^ 2 +
        (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * (3 * N ^ 2 / 100)) *
          (N * Bq / 2 - 3 * N ^ 2 / 25)) =
        50 * ((3 * N ^ 2 / 100 - Dq) * (N * Bq / 2 - 3 * N ^ 2 / 25)) := by ring
    have hfac : (0 : ℚ) ≤ (3 * N ^ 2 / 100 - Dq) * (N * Bq / 2 - 3 * N ^ 2 / 25) :=
      mul_nonneg (by linarith) hQM.le
    have hdec : ((N - Bq) * Bq - 3 * N ^ 2 / 25) * N ^ 2 +
        (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * Dq) * (N * Bq / 2 - 3 * N ^ 2 / 25) ≥
        ((N - Bq) * Bq - 3 * N ^ 2 / 25) * N ^ 2 +
        (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * (3 * N ^ 2 / 100)) *
          (N * Bq / 2 - 3 * N ^ 2 / 25) := by
      linarith
    have hpos : (0 : ℚ) < T * N ^ 3 / 20 + 19 * T ^ 2 * N ^ 2 / 4 + 25 * T ^ 3 * N / 2 := by
      have hTN : (0 : ℚ) < T * N := mul_pos hT hN
      nlinarith only [hTN]
    rw [hidQ] at hdec
    linarith
  · -- Branch 2: M = 9 * Dq - 3 * N^2 / 20 with Dq > 3 * N^2 / 100
    rw [hM] at ⊢
    have hQM : (0 : ℚ) < N * Bq / 2 - (9 * Dq - 3 * N ^ 2 / 20) := by
      have hMlt : 9 * Dq - 3 * N ^ 2 / 20 < 33 * N ^ 2 / 200 := by
        nlinarith only [hDlt]
      have h33 : 33 * N ^ 2 / 200 < N ^ 2 / 5 := by
        have : (33 : ℚ) / 200 < 1 / 5 := by norm_num
        have h1 := mul_lt_mul_of_pos_right this hN
        have hEq : 1 / 5 * N ^ 2 = N ^ 2 / 5 := by ring
        nlinarith only [h1, hEq]
      linarith
    set S : ℚ := Dq - 3 * N ^ 2 / 100 with hSdef
    have hSpos : (0 : ℚ) < S := by rw [hSdef]; linarith
    have hSlt : S < N ^ 2 / 200 := by
      rw [hSdef]
      have h1 : 3 * N ^ 2 / 100 = 6 * N ^ 2 / 200 := by ring
      linarith
    -- exact SOS expansion
    have hid : ((N - Bq) * Bq - (9 * Dq - 3 * N ^ 2 / 20)) * N ^ 2 +
        (N ^ 2 - 25 * (N / 2 - Bq) * Bq - 50 * Dq) * (N * Bq / 2 - (9 * Dq - 3 * N ^ 2 / 20)) =
        (S * N ^ 2 / 2 - 5 * S * T * N / 2 - 50 * S ^ 2) +
        (T * N ^ 3 / 20 - T ^ 2 * N ^ 2 / 2) +
        (9 * T ^ 2 * N ^ 2 / 8 - 225 * T ^ 2 * S) +
        25 * T ^ 3 * N / 2 +
        (500 * (S - 9 * T * N / 100) ^ 2 + 3 * T ^ 2 * N ^ 2 / 40) := by
      rw [hTdef, hSdef]
      ring
    -- signs of the auxiliary blocks
    have hTN : 10 * T * N ≤ N ^ 2 := by
      have h10T : 10 * T ≤ N := by
        have h := hTle
        rw [hTdef] at h
        linarith
      have h1 := mul_le_mul_of_nonneg_right h10T hN.le
      rw [← pow_two N] at h1
      exact h1
    have hSN : 200 * S ≤ N ^ 2 := by nlinarith only [hSlt, hN]
    have hA1 : (0 : ℚ) ≤ S * N ^ 2 / 2 - 5 * S * T * N / 2 - 50 * S ^ 2 := by
      have hfac : (0 : ℚ) ≤ N ^ 2 / 2 - 5 * T * N / 2 - 50 * S := by
        have h5 : 5 * T * N ≤ N ^ 2 / 2 := by linarith
        have h50 : 50 * S ≤ N ^ 2 / 4 := by linarith
        linarith
      have hprod : (0 : ℚ) ≤ S * (N ^ 2 / 2 - 5 * T * N / 2 - 50 * S) :=
        mul_nonneg hSpos.le hfac
      nlinarith only [hprod, hSpos]
    have hA2 : (0 : ℚ) ≤ T * N ^ 3 / 20 - T ^ 2 * N ^ 2 / 2 := by
      have hprod : (0 : ℚ) ≤ T * N ^ 2 * (N - 10 * T) :=
        mul_nonneg (mul_nonneg hT.le (sq_nonneg N)) (by linarith)
      have hEq : T * N ^ 2 * (N - 10 * T) = 20 * (T * N ^ 3 / 20 - T ^ 2 * N ^ 2 / 2) := by ring
      nlinarith only [hprod, hEq]
    have hA3 : (0 : ℚ) ≤ 9 * T ^ 2 * N ^ 2 / 8 - 225 * T ^ 2 * S := by
      have hfac : 225 * S ≤ 9 * N ^ 2 / 8 := by nlinarith only [hSN]
      have hprod : (0 : ℚ) ≤ T ^ 2 * (9 * N ^ 2 / 8 - 225 * S) :=
        mul_nonneg (sq_nonneg T) (by nlinarith only [hfac])
      nlinarith only [hprod]
    have hA4 : (0 : ℚ) ≤ 25 * T ^ 3 * N / 2 := by positivity
    have hA5 : (0 : ℚ) < 500 * (S - 9 * T * N / 100) ^ 2 + 3 * T ^ 2 * N ^ 2 / 40 := by
      have h1 : (0 : ℚ) ≤ 500 * (S - 9 * T * N / 100) ^ 2 := by positivity
      have h2 : (0 : ℚ) < 3 * T ^ 2 * N ^ 2 / 40 := by
        have hT2 : (0 : ℚ) < T ^ 2 := by
          have := mul_pos hT hT
          nlinarith only [this]
        have hprod : (0 : ℚ) < T ^ 2 * N ^ 2 := mul_pos hT2 hNsq
        nlinarith only [hprod]
      linarith
    rw [hid]
    linarith


set_option maxHeartbeats 800000 in
/-- Theorem 2B (Sharp Edge-Dependent Bipartite Deletion Bound), ordered version: if
`20 * e(G) ≥ 3 * n^2`, then for every bipartition with `|B| ≤ |A|`,
`3 * n^2 + 20 * e(G) < 200 * (e(G[A]) + e(G[B]))`. -/
theorem bipartite_del_sharp_ordered {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h20 : 3 * Fintype.card V ^ 2 ≤ 20 * G.edgeSet.ncard)
    (A B : Finset V) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (hle : #B ≤ #A) :
    3 * Fintype.card V ^ 2 + 20 * G.edgeSet.ncard <
      200 * ((G.induce (A : Set V)).edgeSet.ncard + (G.induce (B : Set V)).edgeSet.ncard) := by
  classical
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  set eG := G.edgeSet.ncard with heGdef
  set eA := (G.induce (A : Set V)).edgeSet.ncard with heAdef
  set eB := (G.induce (B : Set V)).edgeSet.ncard with heBdef
  set eAB := ∑ w ∈ B, #(A.filter (G.Adj w)) with heABdef
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hsum : #A + #B = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hk_lo : 2 * k ≤ n := by omega
  have hAk : k ≤ #A := by omega
  -- edge decomposition
  have hdec : eG = eAB + eA + eB := by
    have h2G := two_mul_edgeSet_ncard G
    rw [← hcov] at h2G
    have h2A := two_mul_induce_edgeSet_ncard G A
    have h2B := two_mul_induce_edgeSet_ncard G B
    have hsumAB := sum_adj_union G hdisj
    rw [← heAdef] at h2A
    rw [← heBdef] at h2B
    rw [← heABdef] at hsumAB
    rw [← h2A, ← h2B] at hsumAB
    rw [← h2G] at hsumAB
    rw [← heGdef] at hsumAB
    omega
  by_contra hcon
  push Not at hcon
  have h5e : 5 * eG < n ^ 2 := five_mul_edges_lt_sq G hTF hH
  have hDlt7 : (eA : ℚ) + (eB : ℚ) < 7 * (n : ℚ) ^ 2 / 200 := by
    have h1 : 200 * ((eA : ℚ) + (eB : ℚ)) ≤ 3 * (n : ℚ) ^ 2 + 20 * (eG : ℚ) := by
      exact_mod_cast hcon
    have h2 : 5 * (eG : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast h5e
    linarith
  by_cases hb0 : #B = 0
  · -- degenerate case: B is empty, so D = e(G) and 20 * e(G) ≥ 3 * n^2 is impossible
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hb0
    have hAuniv : A = Finset.univ := by rw [← hcov, hBempty, Finset.union_empty]
    have hDeq : eA + eB = eG := by
      have hB0 : eB = 0 := by
        have h := two_mul_induce_edgeSet_ncard G B
        rw [← heBdef] at h
        rw [hBempty] at h
        simp at h
        omega
      have hAeG : eA = eG := by
        have hAe : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = eA := by
          rw [← hAuniv, heAdef]
        have h1 := two_mul_induce_edgeSet_ncard G (Finset.univ : Finset V)
        have h2 := two_mul_edgeSet_ncard G
        omega
      omega
    omega
  · have hb1 : 1 ≤ #B := by omega
    obtain ⟨hpart1, h2A⟩ := bipartition_coupling G hTF hH A B hdisj hcov hAk hb1
    rw [← hn] at hpart1 h2A
    -- basic rational facts
    have hNpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hNsq : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have hEA0 : (0 : ℚ) ≤ (eA : ℚ) := by exact_mod_cast (Nat.zero_le _)
    have hEB0 : (0 : ℚ) ≤ (eB : ℚ) := by exact_mod_cast (Nat.zero_le _)
    have hD0 : (0 : ℚ) ≤ (eA : ℚ) + (eB : ℚ) := by linarith
    have hEqDec : (eG : ℚ) = (eAB : ℚ) + ((eA : ℚ) + (eB : ℚ)) := by
      have hc : (eG : ℚ) = ((eAB + eA + eB : ℕ) : ℚ) := by exact_mod_cast hdec
      rw [Nat.cast_add, Nat.cast_add] at hc
      linarith
    have hkle : (k : ℚ) ≤ (n : ℚ) / 2 := by
      have hq : (2 : ℚ) * (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk_lo
      linarith
    have hAB : (n : ℚ) / 2 ≤ (#A : ℚ) := by
      have hq : (n : ℚ) ≤ 2 * (#A : ℚ) := by exact_mod_cast (show n ≤ 2 * #A by omega)
      linarith
    have hsumq : (#A : ℚ) + (#B : ℚ) = (n : ℚ) := by exact_mod_cast hsum
    have hleq : (#B : ℚ) ≤ (#A : ℚ) := by exact_mod_cast hle
    have hBqle : (#B : ℚ) ≤ (n : ℚ) / 2 := by linarith
    have heABlt : (eAB : ℚ) < 2 * (n : ℚ) * (#B : ℚ) / 5 := by
      have h1 : 5 * (eAB : ℚ) < 2 * (n : ℚ) * (#B : ℚ) := by exact_mod_cast hpart1
      linarith
    -- side bounds on eAB
    have heABle : eAB ≤ #A * #B := by
      calc eAB = ∑ w ∈ B, #(A.filter (G.Adj w)) := rfl
        _ ≤ ∑ _w ∈ B, #A :=
            Finset.sum_le_sum (fun w _ => Finset.card_le_card (Finset.filter_subset _ _))
        _ = #A * #B := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h2n5k : 2 * n ≤ 5 * k := by omega
    have heABkle : eAB ≤ k * #B := by
      have h3 : 2 * n * #B ≤ 5 * k * #B := Nat.mul_le_mul_right #B h2n5k
      have hEq : 5 * (k * #B) = 5 * k * #B := by ring
      have h5 := hpart1
      rw [heABdef]
      omega
    -- the M-shifted bipartite bound on eA
    have hA50 : (n : ℚ) ^ 2 < 50 * (eA : ℚ) := by
      have h := hH (A : Set V) (by rw [Set.ncard_coe_finset]; omega)
      rw [← heAdef] at h
      exact_mod_cast h
    have hA'M : ∀ M : ℚ, M ≤ (eAB : ℚ) → ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 <
        50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) := by
      intro M hMle
      have hQ1 : ((#A : ℚ) * (#B : ℚ) - (eAB : ℚ)) * ((n : ℚ)) ^ 2 <
          50 * ((k : ℚ) * (#B : ℚ) - (eAB : ℚ)) * (eA : ℚ) := by
        rw [show ((#A : ℚ) * (#B : ℚ) - (eAB : ℚ)) = (((#A * #B - eAB : ℕ) : ℚ)) from by
              rw [Nat.cast_sub heABle]
              push_cast
              ring,
          show ((k : ℚ) * (#B : ℚ) - (eAB : ℚ)) = (((k * #B - eAB : ℕ) : ℚ)) from by
            rw [Nat.cast_sub heABkle]
            push_cast
            ring]
        exact_mod_cast h2A
      have hQ1b : ((#A : ℚ) * (#B : ℚ) - (eAB : ℚ)) * ((n : ℚ)) ^ 2 <
          50 * ((n : ℚ) / 2 * (#B : ℚ) - (eAB : ℚ)) * (eA : ℚ) := by
        have hexp : 50 * ((n : ℚ) / 2 * (#B : ℚ) - (eAB : ℚ)) * (eA : ℚ) -
            50 * ((k : ℚ) * (#B : ℚ) - (eAB : ℚ)) * (eA : ℚ) =
            50 * (((n : ℚ) / 2 - (k : ℚ)) * (#B : ℚ)) * (eA : ℚ) := by ring
        have hfac : (0 : ℚ) ≤ ((n : ℚ) / 2 - (k : ℚ)) * (#B : ℚ) * (eA : ℚ) :=
          mul_nonneg (mul_nonneg (by linarith) (by exact_mod_cast (Nat.zero_le _))) hEA0
        linarith
      have hfac2 : ((eAB : ℚ) - M) * ((n : ℚ)) ^ 2 ≤ ((eAB : ℚ) - M) * (50 * (eA : ℚ)) :=
        mul_le_mul_of_nonneg_left hA50.le (by linarith)
      have hEq1 : ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 =
          ((#A : ℚ) * (#B : ℚ) - (eAB : ℚ)) * ((n : ℚ)) ^ 2 + ((eAB : ℚ) - M) * ((n : ℚ)) ^ 2 := by
        ring
      have hEq2 : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) =
          50 * ((n : ℚ) / 2 * (#B : ℚ) - (eAB : ℚ)) * (eA : ℚ) +
            ((eAB : ℚ) - M) * (50 * (eA : ℚ)) := by ring
      rw [hEq1, hEq2]
      linarith
    have hEq3 : ((n : ℚ) - (#B : ℚ)) * (#B : ℚ) = (#A : ℚ) * (#B : ℚ) := by
      have hNE : (n : ℚ) - (#B : ℚ) = (#A : ℚ) := by linarith
      rw [hNE]
    by_cases hb5 : 5 * #B ≤ 2 * n
    · -- CASE 1: 5 * #B ≤ 2 * n
      have hbq : (#B : ℚ) ≤ 2 * (n : ℚ) / 5 := by
        have hq : 5 * (#B : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast hb5
        linarith
      by_cases hy100 : (eA : ℚ) + (eB : ℚ) ≤ 3 * (n : ℚ) ^ 2 / 100
      · set M : ℚ := 3 * (n : ℚ) ^ 2 / 20 - ((eA : ℚ) + (eB : ℚ)) with hMdef
        have hMle : M ≤ (eAB : ℚ) := by
          have h20q : 3 * (n : ℚ) ^ 2 ≤ 20 * (eG : ℚ) := by exact_mod_cast h20
          linarith
        have hMpos : (0 : ℚ) < M := by linarith
        have hMlt : M < 2 * (n : ℚ) * (#B : ℚ) / 5 := by linarith
        have hF := del_sharp_case1 (N := (n : ℚ)) (Bq := (#B : ℚ)) (Dq := (eA : ℚ) + (eB : ℚ))
          (M := M) hNpos hbq hD0 hDlt7 hMpos hMlt (Or.inl ⟨hy100, rfl⟩)
        have hA'M' := hA'M M hMle
        have hQM : (0 : ℚ) < (n : ℚ) / 2 * (#B : ℚ) - M := by linarith
        -- rewrite F in the (#A * #B) form
        have hEq3 : ((n : ℚ) - (#B : ℚ)) * (#B : ℚ) = (#A : ℚ) * (#B : ℚ) := by
          have hNE : (n : ℚ) - (#B : ℚ) = (#A : ℚ) := by
            have hq : (#A : ℚ) + (#B : ℚ) = (n : ℚ) := by exact_mod_cast hsum
            linarith
          rw [hNE]
        have hF' : (0 : ℚ) ≤ ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 -
            50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) := by
          rw [hEq3] at hF
          have hEq : ((#A : ℚ) * (#B : ℚ) * ((n : ℚ)) ^ 2 - M * ((n : ℚ)) ^ 2 -
              (25 * ((eA : ℚ) + (eB : ℚ)) * (n : ℚ) * (#B : ℚ) -
                50 * ((eA : ℚ) + (eB : ℚ)) * M)) =
              ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 -
                50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) := by
            ring
          rw [hEq] at hF
          exact hF
        have hstep1 : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) <
            50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) := by linarith
        have hDiv : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ) - (eA : ℚ)) < 0 := by
          have hEq : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ) - (eA : ℚ)) =
              50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) -
                50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) := by ring
          rw [hEq]
          linarith
        have hCpos : (0 : ℚ) < 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) := by
          have := mul_pos (show (0 : ℚ) < 50 by norm_num) hQM
          nlinarith only [this]
        have hContra : (eB : ℚ) < 0 := by
          have hD2 : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eB : ℚ) < 0 := by
            have hEq : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eB : ℚ) =
                50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ) - (eA : ℚ)) := by ring
            rw [hEq]
            exact hDiv
          have hZero : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((0 : ℚ)) = 0 := by ring
          have hRHS : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eB : ℚ) <
              50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((0 : ℚ)) := by
            rw [hZero]
            exact hD2
          exact lt_of_mul_lt_mul_left hRHS hCpos.le
        linarith
      · set M : ℚ := 9 * ((eA : ℚ) + (eB : ℚ)) - 3 * (n : ℚ) ^ 2 / 20 with hMdef
        have hMle : M ≤ (eAB : ℚ) := by
          have h20q : 200 * ((eA : ℚ) + (eB : ℚ)) ≤ 3 * (n : ℚ) ^ 2 + 20 * (eG : ℚ) := by
            exact_mod_cast hcon
          linarith
        have hMpos : (0 : ℚ) < M := by linarith
        have hMlt : M < 2 * (n : ℚ) * (#B : ℚ) / 5 := by linarith
        have hF := del_sharp_case1 (N := (n : ℚ)) (Bq := (#B : ℚ)) (Dq := (eA : ℚ) + (eB : ℚ))
          (M := M) hNpos hbq hD0 hDlt7 hMpos hMlt
          (Or.inr ⟨by linarith, rfl⟩)
        have hA'M' := hA'M M hMle
        have hQM : (0 : ℚ) < (n : ℚ) / 2 * (#B : ℚ) - M := by linarith
        have hEq3 : ((n : ℚ) - (#B : ℚ)) * (#B : ℚ) = (#A : ℚ) * (#B : ℚ) := by
          have hNE : (n : ℚ) - (#B : ℚ) = (#A : ℚ) := by
            have hq : (#A : ℚ) + (#B : ℚ) = (n : ℚ) := by exact_mod_cast hsum
            linarith
          rw [hNE]
        have hF' : (0 : ℚ) ≤ ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 -
            50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) := by
          rw [hEq3] at hF
          have hEq : ((#A : ℚ) * (#B : ℚ) * ((n : ℚ)) ^ 2 - M * ((n : ℚ)) ^ 2 -
              (25 * ((eA : ℚ) + (eB : ℚ)) * (n : ℚ) * (#B : ℚ) -
                50 * ((eA : ℚ) + (eB : ℚ)) * M)) =
              ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 -
                50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) := by
            ring
          rw [hEq] at hF
          exact hF
        have hstep1 : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) <
            50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) := by linarith
        have hDiv : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ) - (eA : ℚ)) < 0 := by
          have hEq : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ) - (eA : ℚ)) =
              50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ)) -
                50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) := by ring
          rw [hEq]
          linarith
        have hCpos : (0 : ℚ) < 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) := by
          have := mul_pos (show (0 : ℚ) < 50 by norm_num) hQM
          nlinarith only [this]
        have hContra : (eB : ℚ) < 0 := by
          have hD2 : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eB : ℚ) < 0 := by
            have hEq : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eB : ℚ) =
                50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((eA : ℚ) + (eB : ℚ) - (eA : ℚ)) := by ring
            rw [hEq]
            exact hDiv
          have hZero : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((0 : ℚ)) = 0 := by ring
          have hRHS : 50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eB : ℚ) <
              50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * ((0 : ℚ)) := by
            rw [hZero]
            exact hD2
          exact lt_of_mul_lt_mul_left hRHS hCpos.le
        linarith
    · -- CASE 2: 5 * #B > 2 * n
      have hBqgt : 2 * (n : ℚ) / 5 < (#B : ℚ) := by
        have hq : 2 * (n : ℚ) < 5 * (#B : ℚ) := by exact_mod_cast (show 2 * n < 5 * #B by omega)
        linarith
      -- the (2.5) bound on eB
      have hBbound : ((n : ℚ)) ^ 2 / 50 - ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) / 2 < (eB : ℚ) := by
        have hbbk : #B ≤ k := by omega
        set r := k - #B with hrdef
        have hrq : (r : ℚ) = (k : ℚ) - (#B : ℚ) := by
          rw [hrdef, Nat.cast_sub hbbk]
        have hru : (r : ℚ) ≤ (n : ℚ) / 2 - (#B : ℚ) := by rw [hrq]; linarith
        have hB0 : (0 : ℚ) ≤ (#B : ℚ) := by exact_mod_cast (Nat.zero_le _)
        have hU' : (0 : ℚ) ≤ (n : ℚ) / 2 - (#B : ℚ) := by linarith
        by_cases hr0 : r = 0
        · -- both parts have size k: the sparse-half hypothesis applies to B directly
          have h50B : (n : ℚ) ^ 2 < 50 * (eB : ℚ) := by
            have h := hH (B : Set V) (by rw [Set.ncard_coe_finset]; omega)
            rw [← heBdef] at h
            exact_mod_cast h
          have hnonneg : (0 : ℚ) ≤ ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) / 2 := by
            apply mul_nonneg <;> [linarith; linarith]
          linarith
        · have hr1 : 1 ≤ r := by omega
          have hr1q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr1
          -- split A into A₁ (high B-degree, independent) and A₀
          set A₁ : Finset V := A.filter (fun x => #B < 2 * #(B.filter (G.Adj x))) with hA₁def
          set A₀ : Finset V := A.filter (fun x => 2 * #(B.filter (G.Adj x)) ≤ #B) with hA₀def
          have hA₁_indep : ∀ x ∈ A₁, ∀ y ∈ A₁, ¬ G.Adj x y := by
            intro x hx y hy hxy
            have hx' := Finset.mem_filter.mp hx
            have hy' := Finset.mem_filter.mp hy
            have hd : Disjoint (B.filter (G.Adj x)) (B.filter (G.Adj y)) := by
              rw [Finset.disjoint_left]; intro w hwx hwy
              exact not_adj_of_cliqueFree_three hTF hxy (Finset.mem_filter.mp hwy).2
                (Finset.mem_filter.mp hwx).2
            have hu : #(B.filter (G.Adj x)) + #(B.filter (G.Adj y)) ≤ #B := by
              rw [← Finset.card_union_of_disjoint hd]
              exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
                (Finset.filter_subset _ _))
            omega
          have h5a1 : 5 * #A₁ < 2 * n := by
            have h := five_mul_indep_lt_two_mul_card G hTF hH (A₁ : Set V) (by
              intro x hx y hy _ hxy
              exact hA₁_indep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy)
            rwa [Set.ncard_coe_finset] at h
          have hdisj_10 : Disjoint A₁ A₀ := by
            rw [Finset.disjoint_left]; intro x hx1 hx0
            have h1 := (Finset.mem_filter.mp hx1).2
            have h0 := (Finset.mem_filter.mp hx0).2
            omega
          have hunion_10 : A₁ ∪ A₀ = A := by
            ext x
            simp only [hA₁def, hA₀def, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases h : #B < 2 * #(B.filter (G.Adj x))
              · exact Or.inl ⟨hx, h⟩
              · exact Or.inr ⟨hx, by omega⟩
          have hcard_10 : #A₁ + #A₀ = #A := by
            rw [← Finset.card_union_of_disjoint hdisj_10, hunion_10]
          set a₁ := #A₁ with ha₁def
          set a₀ := #A₀ with ha₀def
          set r₁ := k - a₁ with hr₁def
          have hr₁_ge1 : 1 ≤ r₁ := by omega
          have ha0_ge2 : 2 ≤ a₀ := by omega
          have hdisj_BA0 : Disjoint B A₀ := hdisj.symm.mono_right (Finset.filter_subset _ _)
          -- maximal independent set J of G[A₀]
          classical
          let indepA0 : Finset (Finset V) :=
            A₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
          have hempty_indep : ∀ x ∈ (∅ : Finset V), ∀ y ∈ (∅ : Finset V), ¬ G.Adj x y :=
            fun _ hx => absurd hx (Finset.notMem_empty _)
          have hempty_mem : (∅ : Finset V) ∈ indepA0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A₀),
              hempty_indep⟩
          obtain ⟨J, hJ_mem, hJ_max⟩ :=
            Finset.exists_max_image indepA0 Finset.card ⟨∅, hempty_mem⟩
          have hJ_sub : J ⊆ A₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
          have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
          by_cases hbeta : r ≤ #J
          · -- Subcase 2A: α(G[A₀]) ≥ r: average over independent r-subsets S ⊆ A₀
            obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hbeta
            have hSA0 : S ⊆ A₀ := hSJ.trans hJ_sub
            have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy =>
              hJ_indep x (hSJ hx) y (hSJ hy)
            have hdisj_BS : Disjoint B S := hdisj_BA0.mono_right hSA0
            have hcard_BS : #(B ∪ S) = k := by
              rw [Finset.card_union_of_disjoint hdisj_BS, hScard]; omega
            have h50 := hH ((B ∪ S : Finset V) : Set V)
              (by rw [Set.ncard_coe_finset, hcard_BS]; omega)
            have h2BS := two_mul_induce_edgeSet_ncard G (B ∪ S)
            have h2B := two_mul_induce_edgeSet_ncard G B
            rw [← heBdef] at h2B
            have hsum_BS := sum_adj_union G hdisj_BS
            have hSS0 : ∑ x ∈ S, #(S.filter (G.Adj x)) = 0 := by
              apply Finset.sum_eq_zero; intro x hx
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun y hy => hS_indep x hx y hy
            have hBS_le : 2 * ∑ x ∈ S, #(B.filter (G.Adj x)) ≤ r * #B := by
              calc 2 * ∑ x ∈ S, #(B.filter (G.Adj x))
                  = ∑ x ∈ S, 2 * #(B.filter (G.Adj x)) := Finset.mul_sum _ _ _
                _ ≤ ∑ _x ∈ S, #B :=
                    Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp (hSA0 hx)).2)
                _ = r * #B := by rw [Finset.sum_const, hScard, smul_eq_mul]
            have heB_gt : n ^ 2 < 50 * eB + 25 * r * #B := by
              have hle2 : 2 * (G.induce ((B ∪ S : Finset V) : Set V)).edgeSet.ncard ≤
                  2 * eB + r * #B := by
                rw [h2BS, hsum_BS, hSS0, add_zero]
                omega
              linarith [h50, hle2]
            have heBq : ((n : ℚ)) ^ 2 / 50 - (r : ℚ) * (#B : ℚ) / 2 < (eB : ℚ) := by
              have h1 : (n : ℚ) ^ 2 < 50 * (eB : ℚ) + 25 * (r : ℚ) * (#B : ℚ) := by
                exact_mod_cast heB_gt
              linarith
            have hrb : (r : ℚ) * (#B : ℚ) ≤ ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) :=
              mul_le_mul_of_nonneg_right hru hB0
            linarith
          · -- Subcase 2B: α(G[A₀]) < r
            have hJ_pos : 1 ≤ #J := by
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #A₀)
              have hw_mem : ({w} : Finset V) ∈ indepA0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
                · rw [Finset.singleton_subset_iff]
                  exact hw
                · intro x hx y hy
                  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
                  exact G.loopless.irrefl w
              have hcard : #({w} : Finset V) ≤ #J := hJ_max {w} hw_mem
              rw [Finset.card_singleton] at hcard
              omega
            have hr2 : 2 ≤ r := by omega
            have hr2' : 2 ≤ r := by omega
            -- Step B.1: a₀ * n² < 50 * r₁ * eA
            have h50eA : a₀ * n ^ 2 < 50 * r₁ * eA := by
              have hsc := avg_union_ge_scaled G hdisj_10 hr₁_ge1 (by omega) ha0_ge2 (T := n ^ 2 + 1)
                (fun S' hS' => by
                  have hcard : #(A₁ ∪ S') = k := by
                    rw [Finset.card_union_of_disjoint
                      (hdisj_10.mono_right (Finset.mem_powersetCard.mp hS').1),
                      (Finset.mem_powersetCard.mp hS').2]
                    omega
                  have h50 := hH ((A₁ ∪ S' : Finset V) : Set V) (by
                    rw [Set.ncard_coe_finset, hcard]; omega)
                  omega)
              have hA1_0 : ∑ u ∈ A₁, #(A₁.filter (G.Adj u)) = 0 := by
                apply Finset.sum_eq_zero; intro u hu
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                exact fun v hv => hA₁_indep u hu v hv
              rw [hA1_0, mul_zero, zero_add] at hsc
              have h2A := two_mul_induce_edgeSet_ncard G A
              rw [← heAdef] at h2A
              have hsumA := sum_adj_union_indep G hdisj_10 hA₁_indep
              rw [hunion_10] at hsumA
              have hthis : 2 * r₁ * (∑ w ∈ A₀, #(A₁.filter (G.Adj w))) +
                  r₁ * (∑ u ∈ A₀, #(A₀.filter (G.Adj u))) =
                  r₁ * (2 * eA) := by rw [h2A, hsumA]; ring
              have ha0_pos : 0 < a₀ := by omega
              nlinarith only [hsc, hthis, ha0_pos]
            by_cases h4a0 : 7 * r₁ ≤ 4 * a₀
            · -- Step B.2a: eA > 7n²/200 ≥ D: contradiction
              have h7 : 7 * (a₀ * n ^ 2) < 200 * (a₀ * eA) := by
                have hmul1 := Nat.mul_lt_mul_of_pos_left h50eA (show 0 < 7 by norm_num)
                have hstep := Nat.mul_le_mul_right (50 * eA) h4a0
                have hEq1 : (7 * r₁) * (50 * eA) = 350 * (r₁ * eA) := by ring
                have hEq2 : (4 * a₀) * (50 * eA) = 200 * (a₀ * eA) := by ring
                have hEq4 : 7 * (50 * r₁ * eA) = 350 * (r₁ * eA) := by ring
                omega
              have h7' : a₀ * (7 * n ^ 2) < a₀ * (200 * eA) := by
                rw [show a₀ * (7 * n ^ 2) = 7 * (a₀ * n ^ 2) from by ring,
                  show a₀ * (200 * eA) = 200 * (a₀ * eA) from by ring]
                exact h7
              have h7'' : 7 * n ^ 2 < 200 * eA := lt_of_mul_lt_mul_left h7' (Nat.zero_le a₀)
              have hEA : 7 * (n : ℚ) ^ 2 / 200 < (eA : ℚ) := by
                have hq : (7 : ℚ) * ((n : ℚ)) ^ 2 < 200 * (eA : ℚ) := by exact_mod_cast h7''
                linarith
              linarith
            · -- Step B.2b: 4a₀ < 7r₁: sharp averaging bound on eB
              have hdeg_A0 : ∀ v : V, #(A₀.filter (G.Adj v)) ≤ r - 1 := by
                intro v
                have hmem : A₀.filter (G.Adj v) ∈ indepA0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                    filter_adj_indep hTF A₀ v⟩
                have := hJ_max _ hmem
                omega
              have heA0B : ∑ w ∈ A₀, #(B.filter (G.Adj w)) ≤ #B * (r - 1) := by
                have hswap : ∑ w ∈ A₀, #(B.filter (G.Adj w)) =
                    ∑ v ∈ B, #(A₀.filter (G.Adj v)) := by
                  simp_rw [Finset.card_filter]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro v _
                  apply Finset.sum_congr rfl; intro w _; simp [G.adj_comm]
                rw [hswap]
                calc ∑ v ∈ B, #(A₀.filter (G.Adj v))
                    ≤ ∑ _v ∈ B, (r - 1) := Finset.sum_le_sum (fun v _ => hdeg_A0 v)
                  _ = #B * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
              have hdA0 : ∑ w ∈ A₀, #(A₀.filter (G.Adj w)) ≤ a₀ * (r - 1) := by
                calc ∑ w ∈ A₀, #(A₀.filter (G.Adj w))
                    ≤ ∑ _w ∈ A₀, (r - 1) := Finset.sum_le_sum (fun w _ => hdeg_A0 w)
                  _ = a₀ * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
              have hBavg := avg_union_gt G hdisj_BA0 hr2 (by omega) ha0_ge2 (T := n ^ 2)
                (fun S' hS' => by
                  have hcard : #(B ∪ S') = k := by
                    rw [Finset.card_union_of_disjoint
                      (hdisj_BA0.mono_right (Finset.mem_powersetCard.mp hS').1),
                      (Finset.mem_powersetCard.mp hS').2]
                    omega
                  have h50 := hH ((B ∪ S' : Finset V) : Set V) (by
                    rw [Set.ncard_coe_finset, hcard]; omega)
                  omega)
              have h2B := two_mul_induce_edgeSet_ncard G B
              rw [← heBdef] at h2B
              rw [← h2B] at hBavg
              rw [← ha₀def] at hBavg
              set a₀m1 : ℕ := a₀ - 1 with ha₀m1
              set rm1 : ℕ := r - 1 with hrm1
              have hmB := Nat.mul_le_mul_left (2 * r * a₀m1) heA0B
              have hmA := Nat.mul_le_mul_left (r * rm1) hdA0
              have hbig : n ^ 2 * a₀ * a₀m1 <
                  25 * (a₀ * a₀m1 * (2 * eB) + 2 * r * a₀m1 * (#B * rm1) + r * rm1 * (a₀ * rm1)) := by
                omega
              have hBavg_q : (n : ℚ) ^ 2 * (a₀ : ℚ) * ((a₀m1 : ℕ) : ℚ) <
                  50 * (a₀ : ℚ) * ((a₀m1 : ℕ) : ℚ) * (eB : ℚ) +
                  50 * (r : ℚ) * ((a₀m1 : ℕ) : ℚ) * ((#B : ℚ) * ((rm1 : ℕ) : ℚ)) +
                  25 * (r : ℚ) * ((rm1 : ℕ) : ℚ) * ((a₀ : ℚ) * ((rm1 : ℕ) : ℚ)) := by
                have hq : ((n ^ 2 * a₀ * a₀m1 : ℕ) : ℚ) <
                    ((25 * (a₀ * a₀m1 * (2 * eB) + 2 * r * a₀m1 * (#B * rm1) +
                      r * rm1 * (a₀ * rm1) : ℕ)) : ℚ) := by
                  exact_mod_cast hbig
                push_cast at hq
                
                linarith
              -- divide by a₀(a₀-1) and use 7(r-1) ≤ 3a₀, 7(r-1) ≤ 3(a₀-1)
              have h3a0 : 7 * r + 1 ≤ 3 * a₀ := by omega
              have h7a0 : (7 : ℚ) * ((r - 1 : ℕ) : ℚ) ≤ 3 * (a₀ : ℚ) := by
                exact_mod_cast (show 7 * (r - 1) ≤ 3 * a₀ by omega)
              have h7a0m : (7 : ℚ) * ((r - 1 : ℕ) : ℚ) ≤ 3 * ((a₀ - 1 : ℕ) : ℚ) := by
                exact_mod_cast (show 7 * (r - 1) ≤ 3 * (a₀ - 1) by omega)
              have hterm1 : 50 * (r : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((#B : ℚ) * ((r - 1 : ℕ) : ℚ)) ≤
                  (150 / 7 : ℚ) * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((r : ℚ) * (#B : ℚ)) := by
                have hfac : (0 : ℚ) ≤ (#B : ℚ) * ((a₀ - 1 : ℕ) : ℚ) := by
                  apply mul_nonneg <;> exact_mod_cast (Nat.zero_le _)
                have hmul := mul_le_mul_of_nonneg_right h7a0 hfac
                have hfac50 : (0 : ℚ) ≤ 50 * (r : ℚ) / 7 :=
                  div_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast (Nat.zero_le r)))
                    (by norm_num)
                have hmul50 := mul_le_mul_of_nonneg_right hmul hfac50
                have hEqL : 50 * (r : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((#B : ℚ) * ((r - 1 : ℕ) : ℚ)) =
                    (7 * ((r - 1 : ℕ) : ℚ) * ((#B : ℚ) * ((a₀ - 1 : ℕ) : ℚ))) * (50 * (r : ℚ) / 7) := by
                  ring
                have hEqR : (150 / 7 : ℚ) * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((r : ℚ) * (#B : ℚ)) =
                    (3 * (a₀ : ℚ) * ((#B : ℚ) * ((a₀ - 1 : ℕ) : ℚ))) * (50 * (r : ℚ) / 7) := by
                  ring
                rw [hEqL, hEqR]
                exact hmul50
              have hterm2 : 25 * (r : ℚ) * ((r - 1 : ℕ) : ℚ) * ((a₀ : ℚ) * ((r - 1 : ℕ) : ℚ)) ≤
                  (75 / 7 : ℚ) * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((r : ℚ)) ^ 2 := by
                have hstep : (7 : ℚ) * ((r - 1 : ℕ) : ℚ) * ((r - 1 : ℕ) : ℚ) ≤
                    3 * (r : ℚ) * ((a₀ - 1 : ℕ) : ℚ) := by
                  have hmul := mul_le_mul_of_nonneg_right h7a0m
                    (show (0 : ℚ) ≤ ((r - 1 : ℕ) : ℚ) by exact_mod_cast (Nat.zero_le _))
                  have hle : ((r - 1 : ℕ) : ℚ) ≤ (r : ℚ) := by
                    exact_mod_cast (show r - 1 ≤ r by omega)
                  have hmul2 := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hle (show (0 : ℚ) ≤ 3 by norm_num))
                    (show (0 : ℚ) ≤ ((a₀ - 1 : ℕ) : ℚ) by exact_mod_cast (Nat.zero_le _))
                  nlinarith only [hmul, hmul2]
                have hfac2 : (0 : ℚ) ≤ 25 * (r : ℚ) * (a₀ : ℚ) / 7 := by
                  have h1 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (Nat.zero_le r)
                  have h2 : (0 : ℚ) ≤ (a₀ : ℚ) := by exact_mod_cast (Nat.zero_le a₀)
                  have h4 : (0 : ℚ) ≤ (r : ℚ) * (a₀ : ℚ) := mul_nonneg h1 h2
                  have h5 : (0 : ℚ) ≤ 25 * ((r : ℚ) * (a₀ : ℚ)) := mul_nonneg (by norm_num) h4
                  have hEq : 25 * ((r : ℚ) * (a₀ : ℚ)) = 25 * (r : ℚ) * (a₀ : ℚ) := by ring
                  rw [← hEq]
                  exact div_nonneg h5 (by norm_num)
                have hmul3 := mul_le_mul_of_nonneg_right hstep hfac2
                have hEqL2 : 25 * (r : ℚ) * ((r - 1 : ℕ) : ℚ) * ((a₀ : ℚ) * ((r - 1 : ℕ) : ℚ)) =
                    (7 * ((r - 1 : ℕ) : ℚ) * ((r - 1 : ℕ) : ℚ)) * (25 * (r : ℚ) * (a₀ : ℚ) / 7) := by
                  ring
                have hEqR2 : (75 / 7 : ℚ) * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((r : ℚ)) ^ 2 =
                    (3 * (r : ℚ) * ((a₀ - 1 : ℕ) : ℚ)) * (25 * (r : ℚ) * (a₀ : ℚ) / 7) := by
                  ring
                rw [hEqL2, hEqR2]
                exact hmul3
              have hprodpos : (0 : ℚ) < (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) := by
                have h1 : (0 : ℚ) < (a₀ : ℚ) := by exact_mod_cast (by omega : 0 < a₀)
                have h2 : (0 : ℚ) < ((a₀ - 1 : ℕ) : ℚ) := by
                  exact_mod_cast (by omega : 0 < a₀ - 1)
                exact mul_pos h1 h2
              have hcomb : ((n : ℚ)) ^ 2 < 50 * (eB : ℚ) +
                  (150 / 7 : ℚ) * (r : ℚ) * (#B : ℚ) + (75 / 7 : ℚ) * (r : ℚ) ^ 2 := by
                have hgoal2 : (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((n : ℚ)) ^ 2 <
                    (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) *
                      (50 * (eB : ℚ) + (150 / 7 : ℚ) * (r : ℚ) * (#B : ℚ) +
                        (75 / 7 : ℚ) * (r : ℚ) ^ 2) := by
                  have hEq : (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) *
                      (50 * (eB : ℚ) + (150 / 7 : ℚ) * (r : ℚ) * (#B : ℚ) +
                        (75 / 7 : ℚ) * (r : ℚ) ^ 2) =
                      50 * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * (eB : ℚ) +
                      (150 / 7 : ℚ) * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((r : ℚ) * (#B : ℚ)) +
                      (75 / 7 : ℚ) * (a₀ : ℚ) * ((a₀ - 1 : ℕ) : ℚ) * ((r : ℚ)) ^ 2 := by
                    ring
                  rw [hEq]
                  linarith
                exact lt_of_mul_lt_mul_left hgoal2 hprodpos.le
              -- combine into the (2.5) form
              have heBq : ((n : ℚ)) ^ 2 / 50 -
                  (3 / 14 : ℚ) * ((r : ℚ) * (2 * (#B : ℚ) + (r : ℚ))) < (eB : ℚ) := by
                have hEq : (3 / 14 : ℚ) * ((r : ℚ) * (2 * (#B : ℚ) + (r : ℚ))) =
                    (3 / 7 : ℚ) * ((r : ℚ) * (#B : ℚ)) + (3 / 14 : ℚ) * ((r : ℚ)) ^ 2 := by
                  ring
                rw [hEq]
                linarith
              have hX' : 2 * (#B : ℚ) + (r : ℚ) ≤ (n : ℚ) - ((n : ℚ) / 2 - (#B : ℚ)) := by
                rw [hrq]
                linarith
              have hY : (0 : ℚ) ≤ 2 * (#B : ℚ) + (r : ℚ) := by linarith
              have hprod_le : (r : ℚ) * (2 * (#B : ℚ) + (r : ℚ)) ≤
                  ((n : ℚ) / 2 - (#B : ℚ)) * ((n : ℚ) - ((n : ℚ) / 2 - (#B : ℚ))) := by
                have hstep1 : (r : ℚ) * (2 * (#B : ℚ) + (r : ℚ)) ≤
                    ((n : ℚ) / 2 - (#B : ℚ)) * (2 * (#B : ℚ) + (r : ℚ)) :=
                  mul_le_mul_of_nonneg_right hru hY
                have hstep2 : ((n : ℚ) / 2 - (#B : ℚ)) * (2 * (#B : ℚ) + (r : ℚ)) ≤
                    ((n : ℚ) / 2 - (#B : ℚ)) * ((n : ℚ) - ((n : ℚ) / 2 - (#B : ℚ))) :=
                  mul_le_mul_of_nonneg_left hX' hU'
                exact hstep1.trans hstep2
              have hu'fac : (3 / 14 : ℚ) *
                  (((n : ℚ) / 2 - (#B : ℚ)) * ((n : ℚ) - ((n : ℚ) / 2 - (#B : ℚ)))) <
                  ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) / 2 := by
                have hEq : ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) / 2 -
                    (3 / 14 : ℚ) * (((n : ℚ) / 2 - (#B : ℚ)) *
                      ((n : ℚ) - ((n : ℚ) / 2 - (#B : ℚ)))) =
                    (((n : ℚ) / 2 - (#B : ℚ)) *
                      ((n : ℚ) - 8 * ((n : ℚ) / 2 - (#B : ℚ)))) / 28 := by
                  ring
                have hpos : (0 : ℚ) < ((n : ℚ) / 2 - (#B : ℚ)) *
                    ((n : ℚ) - 8 * ((n : ℚ) / 2 - (#B : ℚ))) := by
                  apply mul_pos <;> linarith
                linarith
              have hu'b : (3 / 14 : ℚ) * ((r : ℚ) * (2 * (#B : ℚ) + (r : ℚ))) <
                  ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) / 2 := by
                have h1 := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℚ) ≤ 3 / 14 by norm_num)
                linarith
              linarith
      -- the QU contradiction
      have hBposq : (0 : ℚ) < (#B : ℚ) := by exact_mod_cast hb1
      have hQMpos : ∀ M : ℚ, M ≤ (eAB : ℚ) → (0 : ℚ) < (n : ℚ) * (#B : ℚ) / 2 - M := by
        intro M hMle
        have hEq : (n : ℚ) * (#B : ℚ) / 2 - 2 * (n : ℚ) * (#B : ℚ) / 5 =
            (n : ℚ) * (#B : ℚ) / 10 := by ring
        have hpos : (0 : ℚ) < (n : ℚ) * (#B : ℚ) / 10 := by
          have hnb : (0 : ℚ) < (n : ℚ) * (#B : ℚ) := mul_pos hNpos hBposq
          nlinarith only [hnb]
        have hlt : 2 * (n : ℚ) * (#B : ℚ) / 5 < (n : ℚ) * (#B : ℚ) / 2 := by
          linarith
        linarith
      have hQUlt : ∀ M : ℚ, M ≤ (eAB : ℚ) →
          (((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 +
            (((n : ℚ)) ^ 2 - 25 * ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) -
              50 * ((eA : ℚ) + (eB : ℚ))) * ((n : ℚ) * (#B : ℚ) / 2 - M) < 0) := by
        intro M hMle
        have hA'M' := hA'M M hMle
        have hQM := hQMpos M hMle
        have hstep1 : ((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 <
            50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * (eA : ℚ) := by
          have hEq : 50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * (eA : ℚ) =
              50 * ((n : ℚ) / 2 * (#B : ℚ) - M) * (eA : ℚ) := by ring
          rw [hEq]
          exact hA'M'
        have hstep2 : (((n : ℚ)) ^ 2 - 25 * ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ)) *
            ((n : ℚ) * (#B : ℚ) / 2 - M) <
            50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * (eB : ℚ) := by
          have hpos : (0 : ℚ) < 50 * ((n : ℚ) * (#B : ℚ) / 2 - M) := by
            have := mul_pos (show (0 : ℚ) < 50 by norm_num) hQM
            nlinarith only [this]
          have hmul := mul_lt_mul_of_pos_left hBbound hpos
          have hEq : 50 * ((n : ℚ) * (#B : ℚ) / 2 - M) *
              (((n : ℚ)) ^ 2 / 50 - ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) / 2) =
              (((n : ℚ)) ^ 2 - 25 * ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ)) *
                ((n : ℚ) * (#B : ℚ) / 2 - M) := by ring
          rw [← hEq]
          exact hmul
        have hEq2 : (((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 +
            (((n : ℚ)) ^ 2 - 25 * ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ) -
              50 * ((eA : ℚ) + (eB : ℚ))) * ((n : ℚ) * (#B : ℚ) / 2 - M)) =
            (((#A : ℚ) * (#B : ℚ) - M) * ((n : ℚ)) ^ 2 +
              (((n : ℚ)) ^ 2 - 25 * ((n : ℚ) / 2 - (#B : ℚ)) * (#B : ℚ)) *
                ((n : ℚ) * (#B : ℚ) / 2 - M)) -
            50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * ((eA : ℚ) + (eB : ℚ)) := by ring
        have hEq4 : 50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * ((eA : ℚ) + (eB : ℚ)) =
            50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * (eA : ℚ) +
            50 * ((n : ℚ) * (#B : ℚ) / 2 - M) * (eB : ℚ) := by ring
        rw [hEq2]
        linarith
      have hEq3 : ((n : ℚ) - (#B : ℚ)) * (#B : ℚ) = (#A : ℚ) * (#B : ℚ) := by
        have hNE : (n : ℚ) - (#B : ℚ) = (#A : ℚ) := by
          have hq : (#A : ℚ) + (#B : ℚ) = (n : ℚ) := by exact_mod_cast hsum
          linarith
        rw [hNE]
      by_cases hy100 : (eA : ℚ) + (eB : ℚ) ≤ 3 * (n : ℚ) ^ 2 / 100
      · -- Branch 1: m₀ = 3/25
        have hMle : 3 * (n : ℚ) ^ 2 / 25 ≤ (eAB : ℚ) := by
          have h20q : 3 * (n : ℚ) ^ 2 ≤ 20 * (eG : ℚ) := by exact_mod_cast h20
          linarith
        have hQ := del_sharp_case2 (N := (n : ℚ)) (Bq := (#B : ℚ)) (Dq := (eA : ℚ) + (eB : ℚ))
          (M := 3 * (n : ℚ) ^ 2 / 25) hNpos
          (show (0 : ℚ) < (#B : ℚ) - 2 * (n : ℚ) / 5 by linarith)
          (show (#B : ℚ) - 2 * (n : ℚ) / 5 ≤ (n : ℚ) / 10 by linarith) hDlt7
          (Or.inl ⟨hy100, rfl⟩)
        have hQlt := hQUlt (3 * (n : ℚ) ^ 2 / 25) hMle
        rw [hEq3] at hQ
        linarith
      · -- Branch 2: m₀ = 9y - 3/20
        have hMle : 9 * ((eA : ℚ) + (eB : ℚ)) - 3 * (n : ℚ) ^ 2 / 20 ≤ (eAB : ℚ) := by
          have hconq : 200 * ((eA : ℚ) + (eB : ℚ)) ≤ 3 * (n : ℚ) ^ 2 + 20 * (eG : ℚ) := by
            exact_mod_cast hcon
          linarith
        have hQ := del_sharp_case2 (N := (n : ℚ)) (Bq := (#B : ℚ)) (Dq := (eA : ℚ) + (eB : ℚ))
          (M := 9 * ((eA : ℚ) + (eB : ℚ)) - 3 * (n : ℚ) ^ 2 / 20) hNpos
          (show (0 : ℚ) < (#B : ℚ) - 2 * (n : ℚ) / 5 by linarith)
          (show (#B : ℚ) - 2 * (n : ℚ) / 5 ≤ (n : ℚ) / 10 by linarith) hDlt7
          (Or.inr ⟨by linarith, rfl⟩)
        have hQlt := hQUlt (9 * ((eA : ℚ) + (eB : ℚ)) - 3 * (n : ℚ) ^ 2 / 20) hMle
        rw [hEq3] at hQ
        linarith

section EdgeNeighborhood

/-- Theorem 1 (Asymmetric Edge-Neighborhood Half), integer form: for every edge `u ~ w`,
`25 * e(N(u), N(w)) + 2 * n^2 < 25 * e(G)`. -/
theorem edge_neighborhood_quarter {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {u w : V} (huw : G.Adj u w) :
    25 * (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard +
      2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  set Nu := G.neighborFinset u with hNu
  set Nw := G.neighborFinset w with hNw
  have hn12 : 12 ≤ n := twelve_le_card G hTF hH
  have hNu_indep : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := by
    intro x hx y hy
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_neighborFinset.mp hx)
      (Finset.mem_neighborFinset.mp hy) huw
  have hNw_indep : ∀ x ∈ Nw, ∀ y ∈ Nw, ¬ G.Adj x y := by
    intro x hx y hy
    exact not_adj_of_cliqueFree_three hTF huw (Finset.mem_neighborFinset.mp hx)
      (Finset.mem_neighborFinset.mp hy)
  have hdisj_uw : Disjoint Nu Nw := by
    rw [Finset.disjoint_left]; intro x hx hy
    exact hNu_indep x hx y hy huw
  have hU5 : 5 * #Nu < 2 * n := by
    have h := five_mul_deg_lt_two_mul_card G hTF hH u
    rwa [SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card', ← hNu] at h
  have hW5 : 5 * #Nw < 2 * n := by
    have h := five_mul_deg_lt_two_mul_card G hTF hH w
    rwa [SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card', ← hNw] at h
  have hUk : #Nu < k := by omega
  have hWk : #Nw < k := by omega
  -- the rest R := V \ (N(u) ∪ N(w))
  set R := Finset.univ \ (Nu ∪ Nw) with hRdef
  have hRcard : #R = n - #Nu - #Nw := by
    rw [hRdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj_uw,
      Finset.card_univ, hn]
  have hr3 : 3 ≤ #R := by omega
  -- decomposition of e(G)
  set eNW := ∑ x ∈ Nu, #(Nw.filter (G.Adj x)) with heNWdef
  set eNR := ∑ x ∈ R, #(Nu.filter (G.Adj x)) with heNRdef
  set eWR := ∑ x ∈ R, #(Nw.filter (G.Adj x)) with heWRdef
  set eR := (G.induce (R : Set V)).edgeSet.ncard with heRdef
  have hcov3 : Nu ∪ Nw ∪ R = Finset.univ := by
    ext x
    simp only [hRdef, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ Nu ∨ x ∈ Nw
    · rcases hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
  have hdisj_uR : Disjoint Nu R := by
    rw [Finset.disjoint_left, hRdef, Finset.mem_sdiff]
    intro x hx hmem
    exact hx (Or.inl hmem)
  have hdisj_wR : Disjoint Nw R := by
    rw [Finset.disjoint_left, hRdef, Finset.mem_sdiff]
    intro x hx hmem
    exact hx (Or.inr hmem)
  have hdecomp : G.edgeSet.ncard = eNW + eNR + eWR + eR := by
    have h2G := two_mul_edgeSet_ncard G
    rw [hcov3] at h2G
    have h2NR := two_mul_induce_edgeSet_ncard G (Nw ∪ R)
    have h2uNwR := two_mul_induce_edgeSet_ncard G (Nu ∪ (Nw ∪ R))
    have hsum1 := sum_adj_union G hdisj_uw
    have hsum2 := sum_adj_union G (Finset.disjoint_union_left.mpr ⟨hdisj_uw, hdisj_uw.symm⟩)
    -- Σ over Nu ∪ (Nw ∪ R) = Σ_{Nu}(Nu∪Nw∪R-filter) + 2 Σ_{Nw∪R}... hmm — sum_adj_union (J := Nu, S := Nw ∪ R)
    have hsum3 := sum_adj_union G (Finset.disjoint_union_right.mpr ⟨hdisj_uR, hdisj_wR⟩)
    -- hsum3 : Σ_{Nw ∪ R} #((Nw∪R).filter) = Σ_{Nw}(Nw-filter) + 2 Σ_{R}(Nw-filter) + Σ_{R}(R-filter)
    have hNu0 : ∑ x ∈ Nu, #(Nu.filter (G.Adj x)) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun y hy => hNu_indep x hx y hy
    have hNw0 : ∑ x ∈ Nw, #(Nw.filter (G.Adj x)) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun y hy => hNw_indep x hx y hy
    have hsplit : ∀ x, #((Nw ∪ R).filter (G.Adj x)) = #(Nw.filter (G.Adj x)) + #(R.filter (G.Adj x)) := by
      intro x
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj_wR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hsplit2 : ∀ x, #((Nu ∪ (Nw ∪ R)).filter (G.Adj x)) =
        #(Nu.filter (G.Adj x)) + #((Nw ∪ R).filter (G.Adj x)) := by
      intro x
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        ((Finset.disjoint_union_left.mpr ⟨hdisj_uw, hdisj_uw.symm⟩).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    sorry
  sorry
end BipartitionCoupling
