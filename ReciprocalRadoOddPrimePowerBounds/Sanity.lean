/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReciprocalRadoOddPrimePowerBounds

/-!
# Sanity checks for the frozen definitions and theorems in `Challenge.lean`

Kernel-checked affirmative and negative tests for every definition in `Challenge.lean`,
plus hypothesis-satisfiability witnesses for all 10 theorems in `Challenge.lean`.
For Propositions 6 and 7, the witnesses use a colouring `c` with a kernel proof
of `¬ HasMonoSolution 7 147 c`. Zero `sorry`, zero `native_decide`.

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ReciprocalRadoOddPrimePowerBounds.Sanity

open ReciprocalRadoOddPrimePowerBounds
open scoped BigOperators

/-! ### `IsSolution` affirmative and negative tests -/

/-- The hand example at `k = 7`: `1/21 = 2/140 + 5/150`, written with
multiplicities as seven reciprocals. -/
theorem isSolution_k7 :
    IsSolution 7 150 21 ![140, 140, 150, 150, 150, 150, 150] := by
  refine ⟨by norm_num, fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · norm_num [Fin.sum_univ_succ]

/-- The `k = 11` closing identity of Part C′:
`1/22 = 2/264 + 2/198 + 4/360 + 3/180` on `[1, 363]`. -/
theorem isSolution_k11_close :
    IsSolution 11 363 22
      ![264, 264, 198, 198, 360, 360, 360, 360, 180, 180, 180] := by
  refine ⟨by norm_num, fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · norm_num [Fin.sum_univ_succ]

/-- A wrong identity is rejected: `1/22 ≠ 3/264 + 1/198 + 4/360 + 3/180`. -/
theorem not_isSolution_k11_planted :
    ¬ IsSolution 11 363 22
      ![264, 264, 264, 198, 360, 360, 360, 360, 180, 180, 180] := by
  rintro ⟨-, -, h⟩
  norm_num [Fin.sum_univ_succ] at h

/-! ### `HasMonoSolution`, `Forces`, and `IsF2` affirmative and negative tests -/

/-- Every constant colouring has a monochromatic solution on `[1, 150]` at `k = 7`. -/
theorem hasMono_k7_const (b : Bool) :
    HasMonoSolution 7 150 (fun _ => b) :=
  ⟨21, _, isSolution_k7, fun _ => rfl⟩

/-- At `k = 2`, colouring `2` apart from everything else avoids monochromatic
solutions on `[1, 5]`. -/
theorem not_hasMono_k2_N5 : ¬ HasMonoSolution 2 5 (fun n => decide (n = 2)) := by
  rintro ⟨y, x, ⟨⟨hy1, hy2⟩, hx, heq⟩, hc⟩
  have h0 := hx 0
  have h1 := hx 1
  have c0 := hc 0
  have c1 := hc 1
  rw [Fin.sum_univ_two] at heq
  generalize x 0 = a at h0 c0 heq
  generalize x 1 = b at h1 c1 heq
  obtain ⟨ha1, ha2⟩ := h0
  obtain ⟨hb1, hb2⟩ := h1
  interval_cases y <;> interval_cases a <;> interval_cases b <;>
    revert heq c0 c1 <;> norm_num

/-- `Forces 2 5` fails. -/
theorem not_forces_k2_N5 : ¬ Forces 2 5 :=
  fun h => not_hasMono_k2_N5 (h _)

/-- Affirmative test for `Forces`: `Forces 1 1` holds (`1/1 = 1/1`). -/
theorem forces_k1_N1 : Forces 1 1 := by
  intro c
  refine ⟨1, fun _ => 1, ⟨⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩, fun _ => rfl⟩
  norm_num

/-- Affirmative test for `IsF2`: `f_2(1) = 1`. -/
theorem isF2_k1 : IsF2 1 1 := by
  refine ⟨forces_k1_N1, fun m hm hF => ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨y, _, ⟨⟨hy1, hy0⟩, -, -⟩, -⟩ := hF (fun _ => false)
  omega

/-- Negative test for `IsF2`: `2` is not the least forcing board for `k = 1`. -/
theorem not_isF2_k1_N2 : ¬ IsF2 1 2 :=
  fun h => h.2 1 (by decide) forces_k1_N1

/-- Negative test for `IsF2`: `5` does not force `k = 2`. -/
theorem not_isF2_k2_N5 : ¬ IsF2 2 5 :=
  fun h => not_forces_k2_N5 h.1

/-! ### `IsRedTailWitness`, `HasRedTailWitness`, and `IsEStar` tests -/

/-- Affirmative test for `IsRedTailWitness`: at `k = 7`, `1/21 = 2/140 + 5/150`
is a red-tail witness at offset `e = 3`. -/
theorem isRedTailWitness_k7_e3 :
    IsRedTailWitness 7 3 ![140, 140, 150, 150, 150, 150, 150] := by
  refine ⟨by decide, fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ]

/-- Negative test for `IsRedTailWitness`: `150` exceeds `3 * 7^2 + 2 = 149`. -/
theorem not_isRedTailWitness_k7_e2 :
    ¬ IsRedTailWitness 7 2 ![140, 140, 150, 150, 150, 150, 150] := by
  rintro ⟨-, hrange, -⟩
  have h2 := hrange 2
  norm_num at h2

/-- Negative test for `IsRedTailWitness`: `3k² = 147` is forbidden as a denominator. -/
theorem not_isRedTailWitness_hits_3k2 :
    ¬ IsRedTailWitness 7 3 ![147, 147, 147, 147, 147, 147, 147] := by
  rintro ⟨-, hrange, -⟩
  have h0 := hrange 0
  norm_num at h0

/-- Affirmative test for `HasRedTailWitness`: `HasRedTailWitness 7 3`. -/
theorem hasRedTailWitness_k7_e3 : HasRedTailWitness 7 3 :=
  ⟨_, isRedTailWitness_k7_e3⟩

/-- Negative test for `HasRedTailWitness`: no offset-0 witness at `k = 3`. -/
theorem not_hasRedTailWitness_k3_e0 : ¬ HasRedTailWitness 3 0 := by
  rintro ⟨x, -, hrange, heq⟩
  have hlt : ∀ i : Fin 3, (1 : ℚ) / 27 < (1 : ℚ) / (x i : ℚ) := by
    intro i
    obtain ⟨hlo, hhi, hne⟩ := hrange i
    have hxi_lt : x i < 27 := by omega
    have hxi_pos : (0 : ℚ) < (x i : ℚ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hxi_pos]
    have : (x i : ℚ) < 27 := by exact_mod_cast hxi_lt
    linarith
  have hsum : ∑ _i : Fin 3, (1 : ℚ) / 27 < ∑ i : Fin 3, (1 : ℚ) / (x i : ℚ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at heq hsum
  linarith

/-- Negative test for `HasRedTailWitness`: no offset `e ≤ 2` witness at `k = 3`. -/
theorem not_hasRedTailWitness_k3_le2 (e : ℕ) (he : e ≤ 2) :
    ¬ HasRedTailWitness 3 e := by
  rintro ⟨x, -, hrange, heq⟩
  have h0 := hrange 0
  have h1 := hrange 1
  have h2 := hrange 2
  rw [Fin.sum_univ_three] at heq
  generalize x 0 = a at h0 heq
  generalize x 1 = b at h1 heq
  generalize x 2 = c at h2 heq
  have ha_lo : 10 ≤ a := by omega
  have ha_hi : a ≤ 29 := by omega
  have ha_ne : a ≠ 27 := h0.2.2
  have hb_lo : 10 ≤ b := by omega
  have hb_hi : b ≤ 29 := by omega
  have hb_ne : b ≠ 27 := h1.2.2
  have hc_lo : 10 ≤ c := by omega
  have hc_hi : c ≤ 29 := by omega
  have hc_ne : c ≠ 27 := h2.2.2
  have no_pair18 : ∀ u v : ℕ, 10 ≤ u → u ≤ 29 → 10 ≤ v → v ≤ 29 →
      (1 : ℚ) / 18 ≠ (1 : ℚ) / u + (1 : ℚ) / v := by
    intro u v hu1 hu2 hv1 hv2 h18
    have hu_pos : (0 : ℚ) < u := by positivity
    have hv_pos : (0 : ℚ) < v := by positivity
    have hmul : (u : ℚ) * v = 18 * ((u : ℚ) + v) := by
      have := congr_arg (fun t : ℚ => t * (18 * (u : ℚ) * v)) h18
      field_simp at this
      linarith
    have hnat : u * v = 18 * (u + v) := by exact_mod_cast hmul
    by_cases hu : u ≤ 18 <;> by_cases hv : v ≤ 18 <;> nlinarith
  have h9 : (1 : ℚ) / (3 * (3 : ℕ)) = 1 / 9 := by norm_num
  have h18c : (1 : ℚ) / ((18 : ℕ) : ℚ) = 1 / 18 := by norm_num
  by_cases ha18 : a = 18
  · subst ha18
    apply no_pair18 b c hb_lo hb_hi hc_lo hc_hi
    rw [h9, h18c] at heq
    linarith
  by_cases hb18 : b = 18
  · subst hb18
    apply no_pair18 a c ha_lo ha_hi hc_lo hc_hi
    rw [h9, h18c] at heq
    linarith
  by_cases hc18 : c = 18
  · subst hc18
    apply no_pair18 a b ha_lo ha_hi hb_lo hb_hi
    rw [h9, h18c] at heq
    linarith
  -- None of a, b, c is 18 or 27, so each divides 3 * M with 3 ∤ M.
  let M : ℕ := 16 * 25 * 7 * 11 * 13 * 17 * 19 * 23 * 29
  have hdvd : ∀ d : ℕ, 10 ≤ d → d ≤ 29 → d ≠ 18 → d ≠ 27 → d ∣ 3 * M := by
    intro d hd1 hd2 hd18 hd27
    interval_cases d <;> first | contradiction | decide
  have hda : a ∣ 3 * M := hdvd a ha_lo ha_hi ha18 ha_ne
  have hdb : b ∣ 3 * M := hdvd b hb_lo hb_hi hb18 hb_ne
  have hdc : c ∣ 3 * M := hdvd c hc_lo hc_hi hc18 hc_ne
  have hq : ∀ d : ℕ, 1 ≤ d → d ∣ 3 * M →
      (3 * M : ℚ) / (d : ℚ) = ((3 * M / d : ℕ) : ℚ) := by
    intro d hd1 hd
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hd0]
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hscaled := congr_arg (fun t : ℚ => (3 * M : ℚ) * t) heq
  have hL : (3 * M : ℚ) * ((1 : ℚ) / (3 * (3 : ℕ))) = (M : ℚ) / 3 := by
    push_cast; ring
  have hR : (3 * M : ℚ) * ((1 : ℚ) / a + (1 : ℚ) / b + (1 : ℚ) / c) =
      ((3 * M / a + 3 * M / b + 3 * M / c : ℕ) : ℚ) := by
    rw [mul_add, mul_add, mul_one_div, mul_one_div, mul_one_div,
      hq a (by omega) hda, hq b (by omega) hdb, hq c (by omega) hdc]
    push_cast; ring
  rw [hL, hR] at hscaled
  have hM3 : (M : ℚ) = ((3 * (3 * M / a + 3 * M / b + 3 * M / c) : ℕ) : ℚ) := by
    push_cast at hscaled ⊢
    linarith
  have hMnat : M = 3 * (3 * M / a + 3 * M / b + 3 * M / c) := by exact_mod_cast hM3
  have h3dvd : 3 ∣ M := ⟨_, hMnat⟩
  have h3ndvd : ¬ (3 ∣ M) := by decide
  exact h3ndvd h3dvd

/-- Affirmative test for `IsEStar`: `e*(3) = 3` (no witness at offsets `1` or `2`). -/
theorem isEStar_k3_e3 : IsEStar 3 3 :=
  Or.inr ⟨rfl, fun e' _ he' => not_hasRedTailWitness_k3_le2 e' (by omega)⟩

/-- Negative test for `IsEStar`: `e*(7) ≠ 4` because offset `3` already has a witness. -/
theorem not_isEStar_k7_e4 : ¬ IsEStar 7 4 := by
  rintro (⟨-, -, -, hmin⟩ | ⟨h47, -⟩)
  · exact hmin 3 (by decide) (by decide) hasRedTailWitness_k7_e3
  · omega

/-- Negative test for `IsEStar`: `e*(3) ≠ 2` because offset `2` has no witness. -/
theorem not_isEStar_k3_e2 : ¬ IsEStar 3 2 := by
  rintro (⟨-, -, hw, -⟩ | ⟨h23, -⟩)
  · exact not_hasRedTailWitness_k3_le2 2 le_rfl hw
  · omega

/-! ### An avoiding colouring for the hypotheses of Propositions 6 and 7 at k = 7 and N = 147 -/

/-- At `k = 7`, the colouring `B = [3, 20] ∪ {147}`, `R = {1, 2} ∪ [21, 146]` has
no monochromatic solution on `[1, 147]`. -/
theorem not_hasMono_k7_N147 :
    ¬ HasMonoSolution 7 147 (fun n => decide ((3 ≤ n ∧ n ≤ 20) ∨ n = 147)) := by
  rintro ⟨y, x, ⟨⟨hy1, hyN⟩, hx, heq⟩, hc⟩
  -- Every denominator x i strictly exceeds y.
  have hgt : ∀ i : Fin 7, y < x i := by
    intro i
    let j : Fin 7 := if i = 0 then 1 else 0
    have hij : j ≠ i := by
      dsimp only [j]
      split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin 7)), (0 : ℚ) ≤ (1 : ℚ) / (x t : ℚ) :=
      fun t _ => by positivity
    have hpair : (1 : ℚ) / (x i : ℚ) + (1 : ℚ) / (x j : ℚ) ≤
        ∑ t : Fin 7, (1 : ℚ) / (x t : ℚ) := by
      have hsub : ({i, j} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hnonneg t (Finset.mem_univ t))
      rw [Finset.sum_pair hij.symm] at hle
      exact hle
    have hxj_pos : (0 : ℚ) < (1 : ℚ) / (x j : ℚ) := by
      have := (hx j).1; positivity
    have hltq : (1 : ℚ) / (x i : ℚ) < (1 : ℚ) / (y : ℚ) := by linarith
    have hy_pos : (0 : ℚ) < (y : ℚ) := by positivity
    have hxi_pos : (0 : ℚ) < (x i : ℚ) := by have := (hx i).1; positivity
    rw [div_lt_div_iff₀ hxi_pos hy_pos] at hltq
    have : (y : ℚ) < (x i : ℚ) := by linarith
    exact_mod_cast this
  cases hcy : decide ((3 ≤ y ∧ y ≤ 20) ∨ y = 147)
  · -- Red case: y, x i ∈ {1, 2} ∪ [21, 146]
    have hy_red : y = 1 ∨ y = 2 ∨ (21 ≤ y ∧ y ≤ 146) := by
      have h1 : ¬ ((3 ≤ y ∧ y ≤ 20) ∨ y = 147) := by simpa using hcy
      omega
    have hx_red : ∀ i : Fin 7, x i = 1 ∨ x i = 2 ∨ (21 ≤ x i ∧ x i ≤ 146) := by
      intro i
      have hi := hx i
      have hci : decide ((3 ≤ x i ∧ x i ≤ 20) ∨ x i = 147) = false := (hc i).trans hcy
      have h1 : ¬ ((3 ≤ x i ∧ x i ≤ 20) ∨ x i = 147) := by simpa using hci
      omega
    rcases hy_red with rfl | rfl | ⟨hy21, _⟩
    · -- y = 1
      let S2 : Finset (Fin 7) := Finset.univ.filter (fun i => x i = 2)
      by_cases hcard : 2 ≤ S2.card
      · obtain ⟨i1, hi1, i2, hi2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
        have hx1 : x i1 = 2 := (Finset.mem_filter.mp hi1).2
        have hx2 : x i2 = 2 := (Finset.mem_filter.mp hi2).2
        have hlt_univ : ({i1, i2} : Finset (Fin 7)).card < (Finset.univ : Finset (Fin 7)).card := by
          rw [Finset.card_pair hne12, Finset.card_univ, Fintype.card_fin]; decide
        obtain ⟨i3, _, hi3_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
        have hne13 : i1 ≠ i3 := fun h => hi3_not (by simp [h])
        have hne23 : i2 ≠ i3 := fun h => hi3_not (by simp [h])
        have htri : (1 : ℚ) / (x i1 : ℚ) + (1 : ℚ) / (x i2 : ℚ) + (1 : ℚ) / (x i3 : ℚ) ≤
            ∑ t : Fin 7, (1 : ℚ) / (x t : ℚ) := by
          have hsub : ({i1, i2, i3} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun t : Fin 7 => (1 : ℚ) / (x t : ℚ)) hsub (fun t _ _ => by positivity)
          rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23] at hle
          linarith
        have hx3_pos : (0 : ℚ) < (1 : ℚ) / (x i3 : ℚ) := by have := (hx i3).1; positivity
        rw [hx1, hx2] at htri
        rw [Nat.cast_one, div_one] at heq
        have hhalf : (1 : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
        rw [hhalf] at htri
        linarith
      · have hsplit : ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) =
            (∑ i ∈ S2, (1 : ℚ) / (x i : ℚ)) + ∑ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ) :=
          (Finset.sum_add_sum_compl S2 _).symm
        have hS2 : ∑ i ∈ S2, (1 : ℚ) / (x i : ℚ) ≤ 1 / 2 := by
          calc ∑ i ∈ S2, (1 : ℚ) / (x i : ℚ)
              = ∑ _i ∈ S2, (1 : ℚ) / 2 := Finset.sum_congr rfl (fun i hi => by
                  rw [(Finset.mem_filter.mp hi).2]; norm_num)
            _ = (S2.card : ℚ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * (1 / 2) := by
                have : (S2.card : ℚ) ≤ 1 := by exact_mod_cast (by omega : S2.card ≤ 1)
                linarith
            _ = 1 / 2 := by ring
        have hSc : ∑ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ) ≤ 7 * (1 / 21) := by
          have hbound : ∀ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ) ≤ 1 / 21 := by
            intro i hi
            have hne2 : x i ≠ 2 := by
              intro h2
              exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
            have hgt1 : 1 < x i := hgt i
            have h21 : 21 ≤ x i := by rcases hx_red i with h | h | ⟨h, _⟩ <;> omega
            have hxi_pos : (0 : ℚ) < (x i : ℚ) := by positivity
            rw [div_le_div_iff₀ hxi_pos (by positivity)]
            have : (21 : ℚ) ≤ (x i : ℚ) := by exact_mod_cast h21
            linarith
          calc ∑ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ)
              ≤ ∑ _i ∈ S2ᶜ, (1 : ℚ) / 21 := Finset.sum_le_sum hbound
            _ = (S2ᶜ.card : ℚ) * (1 / 21) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 7 * (1 / 21) := by
                have hc7 : S2ᶜ.card ≤ 7 := by
                  simpa using Finset.card_le_univ S2ᶜ
                have : (S2ᶜ.card : ℚ) ≤ 7 := by exact_mod_cast hc7
                linarith
        rw [Nat.cast_one, div_one] at heq
        linarith
    · -- y = 2
      have hbound : ∀ i : Fin 7, (1 : ℚ) / (x i : ℚ) ≤ 1 / 21 := by
        intro i
        have hgt2 : 2 < x i := hgt i
        have h21 : 21 ≤ x i := by rcases hx_red i with h | h | ⟨h, _⟩ <;> omega
        have hxi_pos : (0 : ℚ) < (x i : ℚ) := by positivity
        rw [div_le_div_iff₀ hxi_pos (by positivity)]
        have : (21 : ℚ) ≤ (x i : ℚ) := by exact_mod_cast h21
        linarith
      have hsum : ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) ≤ 7 * (1 / 21) := by
        calc ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ)
            ≤ ∑ _i : Fin 7, (1 : ℚ) / 21 := Finset.sum_le_sum (fun i _ => hbound i)
          _ = 7 * (1 / 21) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
      rw [Nat.cast_ofNat] at heq
      linarith
    · -- 21 ≤ y
      have hbound : ∀ i : Fin 7, (1 : ℚ) / 146 ≤ (1 : ℚ) / (x i : ℚ) := by
        intro i
        have hle146 : x i ≤ 146 := by rcases hx_red i with h | h | ⟨_, h⟩ <;> omega
        have hxi_pos : (0 : ℚ) < (x i : ℚ) := by have := (hx i).1; positivity
        rw [div_le_div_iff₀ (by positivity) hxi_pos]
        have : (x i : ℚ) ≤ 146 := by exact_mod_cast hle146
        linarith
      have hsum : (7 : ℚ) * (1 / 146) ≤ ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) := by
        calc (7 : ℚ) * (1 / 146)
            = ∑ _i : Fin 7, (1 : ℚ) / 146 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
          _ ≤ ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) := Finset.sum_le_sum (fun i _ => hbound i)
      have hy_le : (1 : ℚ) / (y : ℚ) ≤ 1 / 21 := by
        have hy_pos : (0 : ℚ) < (y : ℚ) := by positivity
        rw [div_le_div_iff₀ hy_pos (by positivity)]
        have : (21 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy21
        linarith
      linarith
  · -- Blue case: y, x i ∈ [3, 20] ∪ {147}
    have hy_blue : (3 ≤ y ∧ y ≤ 20) ∨ y = 147 := by simpa using hcy
    have hx_blue : ∀ i : Fin 7, (3 ≤ x i ∧ x i ≤ 20) ∨ x i = 147 := by
      intro i
      have hci : decide ((3 ≤ x i ∧ x i ≤ 20) ∨ x i = 147) = true := (hc i).trans hcy
      simpa using hci
    have hy_not147 : y ≠ 147 := by
      have h0 := hgt 0
      have h0N := (hx 0).2
      omega
    obtain ⟨hy3, hy20⟩ : 3 ≤ y ∧ y ≤ 20 := hy_blue.resolve_right hy_not147
    let S : Finset (Fin 7) := Finset.univ.filter (fun i => x i = 147)
    by_cases hS0 : S.card = 0
    · have hall : ∀ i : Fin 7, x i ≤ 20 := by
        intro i
        have hne : x i ≠ 147 := by
          intro h147
          have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h147⟩
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        exact (hx_blue i).resolve_right hne |>.2
      have hsum : (7 : ℚ) * (1 / 20) ≤ ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) := by
        calc (7 : ℚ) * (1 / 20)
            = ∑ _i : Fin 7, (1 : ℚ) / 20 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
          _ ≤ ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) := Finset.sum_le_sum (fun i _ => by
                have hxi_pos : (0 : ℚ) < (x i : ℚ) := by have := (hx i).1; positivity
                rw [div_le_div_iff₀ (by positivity) hxi_pos]
                have : (x i : ℚ) ≤ 20 := by exact_mod_cast hall i
                linarith)
      have hy_le : (1 : ℚ) / (y : ℚ) ≤ 1 / 3 := by
        have hy_pos : (0 : ℚ) < (y : ℚ) := by positivity
        rw [div_le_div_iff₀ hy_pos (by positivity)]
        have : (3 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy3
        linarith
      linarith
    by_cases hS7 : S.card = 7
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS7)
      have hall : ∀ i : Fin 7, x i = 147 := fun i => by
        have hiS : i ∈ S := hSuniv ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hiS).2
      have hsum : ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) = 1 / 21 := by
        calc ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ)
            = ∑ _i : Fin 7, (1 : ℚ) / 147 := Finset.sum_congr rfl (fun i _ => by rw [hall i]; norm_num)
          _ = 1 / 21 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
      rw [hsum] at heq
      have hy_pos : (0 : ℚ) < (y : ℚ) := by positivity
      rw [div_eq_div_iff hy_pos.ne' (by norm_num)] at heq
      have : y = 21 := by exact_mod_cast (by linarith : (y : ℚ) = 21)
      omega
    -- Now 1 ≤ S.card < 7. Multiply by 3 * 7 * L' to clear denominators up to 20.
    -- The terms with denominator 147 contribute S.card * L' / 7, with 7 ∤ L'.
    have hS_lt : S.card < 7 := by
      have hle : S.card ≤ 7 := by simpa using Finset.card_le_univ S
      omega
    have hS_pos : 1 ≤ S.card := by omega
    let L' : ℕ := 16 * 9 * 5 * 11 * 13 * 17 * 19
    have hdvd : ∀ d : ℕ, 1 ≤ d → d ≤ 20 → d ∣ 7 * L' := by
      intro d hd1 hd2
      interval_cases d <;> decide
    have hq_div : ∀ d : ℕ, 1 ≤ d → d ≤ 20 →
        (3 * 7 * L' : ℚ) / (d : ℚ) = ((3 * (7 * L' / d) : ℕ) : ℚ) := by
      intro d hd1 hd2
      have hd : d ∣ 7 * L' := hdvd d hd1 hd2
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hd0]
      have hnat : 3 * (7 * L' / d) * d = 3 * 7 * L' := by
        rw [mul_assoc, Nat.div_mul_cancel hd]; ring
      exact_mod_cast hnat.symm
    have hsplit : ∑ i : Fin 7, (1 : ℚ) / (x i : ℚ) =
        (∑ i ∈ S, (1 : ℚ) / (x i : ℚ)) + ∑ i ∈ Sᶜ, (1 : ℚ) / (x i : ℚ) :=
      (Finset.sum_add_sum_compl S _).symm
    have hS_sum : ∑ i ∈ S, (1 : ℚ) / (x i : ℚ) = (S.card : ℚ) / 147 := by
      calc ∑ i ∈ S, (1 : ℚ) / (x i : ℚ)
          = ∑ _i ∈ S, (1 : ℚ) / 147 := Finset.sum_congr rfl (fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]; norm_num)
        _ = (S.card : ℚ) / 147 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hscaled := congr_arg (fun t : ℚ => (3 * 7 * L' : ℚ) * t) heq
    rw [hsplit, hS_sum, mul_add, mul_one_div, Finset.mul_sum] at hscaled
    have hLy : (3 * 7 * L' : ℚ) / (y : ℚ) = ((3 * (7 * L' / y) : ℕ) : ℚ) :=
      hq_div y (by omega) hy20
    have hSc_eq : ∑ i ∈ Sᶜ, (3 * 7 * L' : ℚ) * ((1 : ℚ) / (x i : ℚ)) =
        ((∑ i ∈ Sᶜ, 3 * (7 * L' / x i) : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : x i ≠ 147 := fun h147 =>
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h147⟩)
      have hxi20 := (hx_blue i).resolve_right hne
      rw [mul_one_div, hq_div (x i) (by omega) hxi20.2]
    have hS_term : (3 * 7 * L' : ℚ) * ((S.card : ℚ) / 147) = ((S.card * L' : ℕ) : ℚ) / 7 := by
      push_cast; ring
    rw [hLy, hSc_eq, hS_term] at hscaled
    have hmul7 : ((3 * (7 * L' / y) * 7 : ℕ) : ℚ) =
        ((S.card * L' + (∑ i ∈ Sᶜ, 3 * (7 * L' / x i)) * 7 : ℕ) : ℚ) := by
      have h1 := congr_arg (fun t : ℚ => t * 7) hscaled
      push_cast at h1 ⊢
      linarith
    have hnat : 3 * (7 * L' / y) * 7 = S.card * L' + (∑ i ∈ Sᶜ, 3 * (7 * L' / x i)) * 7 := by
      exact_mod_cast hmul7
    have hmod : (S.card * L') % 7 = 0 := by omega
    have hL'mod : L' % 7 = 4 := by decide
    rw [Nat.mul_mod, hL'mod] at hmod
    omega

/-- `Forces 7 147` fails (concrete negative test at `k = 7, N = 3 * 7^2`). -/
theorem not_forces_k7_N147 : ¬ Forces 7 147 :=
  fun h => not_hasMono_k7_N147 (h _)

/-! ### Hypothesis-satisfiability witnesses for all 10 theorems in `Challenge.lean` -/

theorem odd_upper_nonvacuous :
    ∃ (k : ℕ) (_ : Odd k) (_ : 7 ≤ k) (c : ℕ → Bool), True :=
  ⟨7, ⟨3, rfl⟩, le_rfl, fun _ => false, trivial⟩

theorem f2_upper_nonvacuous :
    ∃ (k : ℕ) (_ : Odd k) (_ : 7 ≤ k) (n : ℕ) (_ : 3 * k ^ 2 + 3 * k ≤ n) (c : ℕ → Bool), True :=
  ⟨7, ⟨3, rfl⟩, le_rfl, 168, by decide, fun _ => false, trivial⟩

theorem prop2_board_nonvacuous :
    ∃ (k N : ℕ) (_ : Odd k) (_ : 7 ≤ k) (_ : 3 * k ^ 2 ≤ N)
      (c : ℕ → Bool) (_ : ¬ HasMonoSolution k N c), True :=
  ⟨7, 147, ⟨3, rfl⟩, le_rfl, by decide,
    fun n => decide ((3 ≤ n ∧ n ≤ 20) ∨ n = 147), not_hasMono_k7_N147, trivial⟩

theorem remark26_forced_colours_nonvacuous :
    ∃ (k N : ℕ) (_ : Odd k) (_ : 7 ≤ k) (_ : 3 * k ^ 2 ≤ N)
      (c : ℕ → Bool) (_ : ¬ HasMonoSolution k N c), True :=
  prop2_board_nonvacuous

theorem lower_general_nonvacuous :
    ∃ (k n : ℕ) (_ : 3 ≤ k) (_ : n < 3 * k ^ 2), True :=
  ⟨3, 26, le_rfl, by decide, trivial⟩

theorem lower_odd_prime_power_nonvacuous :
    ∃ (k n : ℕ) (_ : Odd k) (_ : IsPrimePow k) (_ : n ≤ 3 * k ^ 2), True :=
  ⟨7, 147, ⟨3, rfl⟩, (by decide : Nat.Prime 7).isPrimePow, by decide, trivial⟩

theorem lower_red_tail_nonvacuous :
    ∃ (k : ℕ) (_ : Odd k) (_ : IsPrimePow k), True :=
  ⟨7, ⟨3, rfl⟩, (by decide : Nat.Prime 7).isPrimePow, trivial⟩

theorem cor3_odd_nonvacuous :
    ∃ (k : ℕ) (_ : Odd k) (_ : 7 ≤ k), True :=
  ⟨7, ⟨3, rfl⟩, le_rfl, trivial⟩

theorem cor3_odd_prime_power_nonvacuous :
    ∃ (k : ℕ) (_ : Odd k) (_ : IsPrimePow k) (_ : 7 ≤ k), True :=
  ⟨7, ⟨3, rfl⟩, (by decide : Nat.Prime 7).isPrimePow, le_rfl, trivial⟩

theorem cor3_red_tail_nonvacuous :
    ∃ (k : ℕ) (_ : Odd k) (_ : IsPrimePow k) (_ : 7 ≤ k), True :=
  cor3_odd_prime_power_nonvacuous

end ReciprocalRadoOddPrimePowerBounds.Sanity
