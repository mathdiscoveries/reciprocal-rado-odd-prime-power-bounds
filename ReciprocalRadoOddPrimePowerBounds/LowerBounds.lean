/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReciprocalRadoOddPrimePowerBounds.Defs

/-!
# Pure-kernel lower bounds for `ReciprocalRadoOddPrimePowerBounds`

Elementary, self-contained pure-kernel proofs of all three Section 4 lower bounds
(Proposition 9, Theorem 10, and Theorem 12) with zero external citations:
* `lower_general_proof`: `¬ Forces k n` for `3 ≤ k` and `n < 3k²`
  (Gaiser–Ramezanpour, arXiv:2607.04373v1, Theorem 1.1(ii)).
* `lower_odd_prime_power_proof`: `¬ Forces k n` for odd prime power `k` and `n ≤ 3k²`
  (Gaiser–Ramezanpour, Theorem 3.1).
* `lower_red_tail_proof`: `∃ e, IsEStar k e ∧ ∀ n < 3k² + e, ¬ Forces k n` for every
  odd prime power `k` (Theorem 12).

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ReciprocalRadoOddPrimePowerBounds.LowerBounds

open ReciprocalRadoOddPrimePowerBounds
open scoped BigOperators

/-! ### Elementary list-LCM and prime-power helpers -/

private def listLcm : List ℕ → ℕ
  | [] => 1
  | a :: l => Nat.lcm a (listLcm l)

private theorem listLcm_pos : ∀ l : List ℕ, (∀ d ∈ l, 0 < d) → 0 < listLcm l
  | [], _ => Nat.one_pos
  | a :: l, h =>
    Nat.lcm_pos (h a (List.mem_cons_self ..))
      (listLcm_pos l (fun d hd => h d (List.mem_cons_of_mem a hd)))

private theorem dvd_listLcm : ∀ {l : List ℕ} {d : ℕ}, d ∈ l → d ∣ listLcm l
  | [], _, h => absurd h List.not_mem_nil
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (dvd_listLcm h') (Nat.dvd_lcm_right _ _)

private theorem factorization_listLcm_le :
    ∀ (l : List ℕ) (p m : ℕ),
      (∀ d ∈ l, 0 < d ∧ d.factorization p ≤ m) →
      (listLcm l).factorization p ≤ m
  | [], _, _, _ => by simp [listLcm]
  | a :: l, p, m, h => by
    have ha := h a (List.mem_cons_self ..)
    have hl_pos : 0 < listLcm l :=
      listLcm_pos l (fun d hd => (h d (List.mem_cons_of_mem a hd)).1)
    have hl_fac : (listLcm l).factorization p ≤ m :=
      factorization_listLcm_le l p m (fun d hd => h d (List.mem_cons_of_mem a hd))
    simp only [listLcm]
    rw [Nat.factorization_lcm ha.1.ne' hl_pos.ne']
    exact max_le ha.2 hl_fac

private theorem factorization_le_of_lt_pow {d p m : ℕ} (hp : Nat.Prime p)
    (hd : 0 < d) (hlt : d < p ^ (m + 1)) : d.factorization p ≤ m := by
  by_contra hgt
  have hle : m + 1 ≤ d.factorization p := by omega
  have hdvd : p ^ (m + 1) ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr hle
  have hle_d : p ^ (m + 1) ≤ d := Nat.le_of_dvd hd hdvd
  omega

private theorem odd_prime_ge_three {p m k : ℕ} (hp : Nat.Prime p) (hm : 0 < m)
    (hpm : p ^ m = k) (hk : Odd k) : 3 ≤ p := by
  by_contra hlt
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have h2dvd : 2 ∣ k := hpm ▸ dvd_pow_self 2 hm.ne'
  obtain ⟨t, ht⟩ := hk
  obtain ⟨u, hu⟩ := h2dvd
  omega

/-! ### Solution size lemmas -/

/-- In any solution with `k ≥ 2`, every denominator `x i` strictly exceeds `y`. -/
private theorem lt_x_of_isSolution {k N y : ℕ} {x : Fin k → ℕ}
    (hk : 2 ≤ k) (hs : IsSolution k N y x) (i : Fin k) : y < x i := by
  obtain ⟨⟨hy1, _⟩, hx, heq⟩ := hs
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let j : Fin k := if i = i0 then i1 else i0
  have hij : j ≠ i := by
    dsimp only [j]
    split_ifs with h
    · subst h
      intro heq'
      have : (1 : ℕ) = 0 := congr_arg Fin.val heq'
      omega
    · exact Ne.symm h
  have hpair : (1 : ℚ) / (x i : ℚ) + (1 : ℚ) / (x j : ℚ) ≤
      ∑ t : Fin k, (1 : ℚ) / (x t : ℚ) := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun t : Fin k => (1 : ℚ) / (x t : ℚ)) hsub (fun t _ _ => by positivity)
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

/-- If every `x_i ≤ M` in a solution of `1/y = ∑ 1/x_i`, then `k * y ≤ M`. -/
private theorem mul_le_of_isSolution_le {k N y M : ℕ} {x : Fin k → ℕ}
    (hM : 1 ≤ M) (hs : IsSolution k N y x) (hle : ∀ i, x i ≤ M) : k * y ≤ M := by
  obtain ⟨⟨hy1, _⟩, hx, heq⟩ := hs
  have hM_pos : (0 : ℚ) < (M : ℚ) := by positivity
  have hy_pos : (0 : ℚ) < (y : ℚ) := by positivity
  have hsum : (k : ℚ) / (M : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) := by
    calc (k : ℚ) / (M : ℚ)
        = ∑ _i : Fin k, (1 : ℚ) / (M : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) := Finset.sum_le_sum (fun i _ => by
            have hxi_pos : (0 : ℚ) < (x i : ℚ) := by have := (hx i).1; positivity
            rw [div_le_div_iff₀ hM_pos hxi_pos]
            have : (x i : ℚ) ≤ (M : ℚ) := by exact_mod_cast hle i
            linarith)
  rw [← heq] at hsum
  rw [div_le_div_iff₀ hM_pos hy_pos] at hsum
  have hq : ((k * y : ℕ) : ℚ) ≤ (M : ℚ) := by push_cast; linarith
  exact_mod_cast hq

/-! ### Shared red-class contradiction for `y ∈ {1, 2}` and blue-class `< 3k` contradiction -/

/-- No solution has `y ∈ [3, 3k - 1]` and every `x_i ∈ [3, 3k - 1]`. -/
private theorem no_solution_in_small_interval {k N y : ℕ} {x : Fin k → ℕ}
    (hk : 3 ≤ k) (hs : IsSolution k N y x)
    (hy3 : 3 ≤ y) (hx_le : ∀ i, x i ≤ 3 * k - 1) : False := by
  have hle := mul_le_of_isSolution_le (by omega) hs hx_le
  have h3k : 3 * k ≤ k * y := by nlinarith
  omega

/-- No solution with `k ≥ 3` has `y = 1` and every `x_i ∈ {1, 2} ∪ [3k, ∞)`. -/
private theorem no_solution_y_eq_one {k N : ℕ} {x : Fin k → ℕ}
    (hk : 3 ≤ k) (hs : IsSolution k N 1 x)
    (hx_red : ∀ i, x i = 1 ∨ x i = 2 ∨ 3 * k ≤ x i) : False := by
  have hgt := lt_x_of_isSolution (by omega) hs
  obtain ⟨_, hx, heq⟩ := hs
  let S2 : Finset (Fin k) := Finset.univ.filter (fun i => x i = 2)
  by_cases hcard : 2 ≤ S2.card
  · obtain ⟨i1, hi1, i2, hi2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
    have hx1 : x i1 = 2 := (Finset.mem_filter.mp hi1).2
    have hx2 : x i2 = 2 := (Finset.mem_filter.mp hi2).2
    have hlt_univ : ({i1, i2} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_pair hne12, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i3, _, hi3_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hne13 : i1 ≠ i3 := fun h => hi3_not (by simp [h])
    have hne23 : i2 ≠ i3 := fun h => hi3_not (by simp [h])
    have htri : (1 : ℚ) / (x i1 : ℚ) + (1 : ℚ) / (x i2 : ℚ) + (1 : ℚ) / (x i3 : ℚ) ≤
        ∑ t : Fin k, (1 : ℚ) / (x t : ℚ) := by
      have hsub : ({i1, i2, i3} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun t : Fin k => (1 : ℚ) / (x t : ℚ)) hsub (fun t _ _ => by positivity)
      rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23] at hle
      linarith
    have hx3_pos : (0 : ℚ) < (1 : ℚ) / (x i3 : ℚ) := by have := (hx i3).1; positivity
    rw [hx1, hx2] at htri
    rw [Nat.cast_one, div_one] at heq
    have hhalf : (1 : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
    rw [hhalf] at htri
    linarith
  · have hsplit : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) =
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
    have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
    have hSc : ∑ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ) ≤ 1 / 3 := by
      have hbound : ∀ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ) ≤ 1 / (3 * (k : ℚ)) := by
        intro i hi
        have hne2 : x i ≠ 2 := fun h2 =>
          (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
        have hgt1 : 1 < x i := hgt i
        have h3k : 3 * k ≤ x i := by rcases hx_red i with h | h | h <;> omega
        have hxi_pos : (0 : ℚ) < (x i : ℚ) := by positivity
        rw [div_le_div_iff₀ hxi_pos (by positivity)]
        have : (3 * (k : ℚ)) ≤ (x i : ℚ) := by exact_mod_cast h3k
        linarith
      calc ∑ i ∈ S2ᶜ, (1 : ℚ) / (x i : ℚ)
          ≤ ∑ _i ∈ S2ᶜ, (1 : ℚ) / (3 * (k : ℚ)) := Finset.sum_le_sum hbound
        _ = (S2ᶜ.card : ℚ) * (1 / (3 * (k : ℚ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℚ) * (1 / (3 * (k : ℚ))) := by
            have hle : S2ᶜ.card ≤ k := by simpa using Finset.card_le_univ S2ᶜ
            have hq : (S2ᶜ.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle
            exact mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 1 / 3 := by field_simp
    rw [Nat.cast_one, div_one] at heq
    linarith

/-- No solution with `k ≥ 3` has `y = 2` and every `x_i ∈ {1, 2} ∪ [3k, ∞)`. -/
private theorem no_solution_y_eq_two {k N : ℕ} {x : Fin k → ℕ}
    (hk : 3 ≤ k) (hs : IsSolution k N 2 x)
    (hx_red : ∀ i, x i = 1 ∨ x i = 2 ∨ 3 * k ≤ x i) : False := by
  have hgt := lt_x_of_isSolution (by omega) hs
  obtain ⟨_, _, heq⟩ := hs
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  have hbound : ∀ i : Fin k, (1 : ℚ) / (x i : ℚ) ≤ 1 / (3 * (k : ℚ)) := by
    intro i
    have hgt2 : 2 < x i := hgt i
    have h3k : 3 * k ≤ x i := by rcases hx_red i with h | h | h <;> omega
    have hxi_pos : (0 : ℚ) < (x i : ℚ) := by positivity
    rw [div_le_div_iff₀ hxi_pos (by positivity)]
    have : (3 * (k : ℚ)) ≤ (x i : ℚ) := by exact_mod_cast h3k
    linarith
  have hsum : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) ≤ 1 / 3 := by
    calc ∑ i : Fin k, (1 : ℚ) / (x i : ℚ)
        ≤ ∑ _i : Fin k, (1 : ℚ) / (3 * (k : ℚ)) := Finset.sum_le_sum (fun i _ => hbound i)
      _ = (k : ℚ) * (1 / (3 * (k : ℚ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / 3 := by field_simp
  rw [Nat.cast_ofNat] at heq
  linarith

/-! ### 1. General lower bound `f_2(k) ≥ 3k²` (`k ≥ 3`) -/

/-- **General lower bound** (Gaiser–Ramezanpour Thm 1.1(ii)): for `k ≥ 3` and `n < 3k²`,
the colouring `B = [3, 3k - 1]`, `R = {1, 2} ∪ [3k, n]` has no monochromatic solution. -/
theorem lower_general_proof (k n : ℕ) (h3 : 3 ≤ k) (hn : n < 3 * k ^ 2) :
    ¬ Forces k n := by
  intro hF
  obtain ⟨y, x, hs, hc⟩ := hF (fun m => decide (3 ≤ m ∧ m ≤ 3 * k - 1))
  cases hcy : decide (3 ≤ y ∧ y ≤ 3 * k - 1)
  · -- Red case
    have hy_red : y = 1 ∨ y = 2 ∨ 3 * k ≤ y := by
      have h1 : ¬ (3 ≤ y ∧ y ≤ 3 * k - 1) := by simpa using hcy
      have hy1 := hs.1.1
      omega
    have hx_red : ∀ i : Fin k, x i = 1 ∨ x i = 2 ∨ 3 * k ≤ x i := by
      intro i
      have hci : decide (3 ≤ x i ∧ x i ≤ 3 * k - 1) = false := (hc i).trans hcy
      have h1 : ¬ (3 ≤ x i ∧ x i ≤ 3 * k - 1) := by simpa using hci
      have hxi1 := (hs.2.1 i).1
      omega
    rcases hy_red with rfl | rfl | hy3k
    · exact no_solution_y_eq_one h3 hs hx_red
    · exact no_solution_y_eq_two h3 hs hx_red
    · have hle := mul_le_of_isSolution_le (by have := hs.1.1; have := hs.1.2; omega) hs
        (fun i => (hs.2.1 i).2)
      nlinarith
  · -- Blue case
    have hy_blue : 3 ≤ y ∧ y ≤ 3 * k - 1 := by simpa using hcy
    have hx_le : ∀ i : Fin k, x i ≤ 3 * k - 1 := by
      intro i
      have hci : decide (3 ≤ x i ∧ x i ≤ 3 * k - 1) = true := (hc i).trans hcy
      exact (by simpa using hci : 3 ≤ x i ∧ x i ≤ 3 * k - 1).2
    exact no_solution_in_small_interval h3 hs hy_blue.1 hx_le

/-! ### 2. Odd prime-power blue-class lemma (`B = [3, 3k - 1] ∪ {3k²}`) -/

/-- **Lemma 1.2 (blue)** (Gaiser–Ramezanpour Thm 3.1): for any odd prime power `k`,
the set `B = [3, 3k - 1] ∪ {3k²}` contains no solution of `1/y = ∑ 1/x_i`. -/
private theorem no_blue_solution_odd_prime_power {k N y : ℕ} {x : Fin k → ℕ}
    (hk : Odd k) (hp : IsPrimePow k) (hs : IsSolution k N y x)
    (hy_blue : (3 ≤ y ∧ y ≤ 3 * k - 1) ∨ y = 3 * k ^ 2)
    (hx_blue : ∀ i : Fin k, (3 ≤ x i ∧ x i ≤ 3 * k - 1) ∨ x i = 3 * k ^ 2) : False := by
  obtain ⟨p, m, hp_prime, hm_pos, hpm⟩ := (isPrimePow_nat_iff k).mp hp
  have hp3 : 3 ≤ p := odd_prime_ge_three hp_prime hm_pos hpm hk
  have hk3 : 3 ≤ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp_prime.pos hm_pos
      _ = k := hpm
  have hgt := lt_x_of_isSolution (by omega) hs
  have hy_ne : y ≠ 3 * k ^ 2 := by
    have h0 := hgt ⟨0, by omega⟩
    have h3k_le : 3 * k ≤ 3 * k ^ 2 := by nlinarith
    have h0le : x ⟨0, by omega⟩ ≤ 3 * k ^ 2 := by
      rcases hx_blue ⟨0, by omega⟩ with ⟨_, h⟩ | h <;> omega
    omega
  obtain ⟨hy3, hy_hi⟩ : 3 ≤ y ∧ y ≤ 3 * k - 1 := hy_blue.resolve_right hy_ne
  let S : Finset (Fin k) := Finset.univ.filter (fun i => x i = 3 * k ^ 2)
  by_cases hS0 : S.card = 0
  · have hx_le : ∀ i : Fin k, x i ≤ 3 * k - 1 := by
      intro i
      have hne : x i ≠ 3 * k ^ 2 := by
        intro h3k2
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3k2⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      exact (hx_blue i).resolve_right hne |>.2
    exact no_solution_in_small_interval hk3 hs hy3 hx_le
  by_cases hSk : S.card = k
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hSk)
    have hall : ∀ i : Fin k, x i = 3 * k ^ 2 := fun i => by
      have hiS : i ∈ S := hSuniv ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hiS).2
    have hsum : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / (3 * (k : ℚ)) := by
      calc ∑ i : Fin k, (1 : ℚ) / (x i : ℚ)
          = ∑ _i : Fin k, (1 : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ) :=
              Finset.sum_congr rfl (fun i _ => by rw [hall i])
        _ = (k : ℚ) * (1 / ((3 * k ^ 2 : ℕ) : ℚ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / (3 * (k : ℚ)) := by
              have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
              push_cast; field_simp
    have heq := hs.2.2
    rw [hsum] at heq
    have hy_pos : (0 : ℚ) < (y : ℚ) := by positivity
    have h3k_pos : (0 : ℚ) < 3 * (k : ℚ) := by positivity
    rw [div_eq_div_iff hy_pos.ne' h3k_pos.ne'] at heq
    have hyq : (y : ℚ) = ((3 * k : ℕ) : ℚ) := by push_cast; linarith
    have : y = 3 * k := by exact_mod_cast hyq
    omega
  -- Now 1 ≤ S.card < k. Use L = listLcm (y :: Sᶜ.toList.map x).
  have hS_lt : S.card < k := by
    have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
    omega
  have hS_pos : 0 < S.card := by omega
  have h3k_le_pm1 : 3 * k ≤ p ^ (m + 1) := by
    rw [pow_succ', hpm]
    exact Nat.mul_le_mul_right k hp3
  let elems : List ℕ := y :: Sᶜ.toList.map x
  have helems : ∀ d ∈ elems, 0 < d ∧ d < p ^ (m + 1) := by
    intro d hd
    simp only [elems, List.mem_cons, List.mem_map, Finset.mem_toList] at hd
    rcases hd with rfl | ⟨i, hi, rfl⟩
    · exact ⟨by omega, by omega⟩
    · have hne : x i ≠ 3 * k ^ 2 := fun h3k2 =>
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3k2⟩)
      obtain ⟨h1, h2⟩ := (hx_blue i).resolve_right hne
      exact ⟨by omega, by omega⟩
  let L : ℕ := listLcm elems
  have hL_pos : 0 < L := listLcm_pos elems (fun d hd => (helems d hd).1)
  have hL_fac : L.factorization p ≤ m :=
    factorization_listLcm_le elems p m (fun d hd =>
      ⟨(helems d hd).1, factorization_le_of_lt_pow hp_prime (helems d hd).1 (helems d hd).2⟩)
  let e : ℕ := L.factorization p
  let L' : ℕ := L / p ^ e
  have hpe_dvd : p ^ e ∣ L := Nat.ordProj_dvd L p
  have hL_eq : L = p ^ e * L' := (Nat.mul_div_cancel' hpe_dvd).symm
  have hnot_dvd : ¬ (p ∣ L') := by
    intro hpL'
    obtain ⟨q, hq⟩ := hpL'
    have hdvd1 : p ^ (e + 1) ∣ L := ⟨q, by rw [hL_eq, hq, pow_succ]; ring⟩
    have hle1 : e + 1 ≤ L.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization hL_pos.ne').mp hdvd1
    omega
  have hL_dvd_pmL' : L ∣ p ^ m * L' := by
    refine ⟨p ^ (m - e), ?_⟩
    calc p ^ m * L' = p ^ (e + (m - e)) * L' := by rw [Nat.add_sub_of_le hL_fac]
      _ = p ^ e * p ^ (m - e) * L' := by rw [pow_add]
      _ = (p ^ e * L') * p ^ (m - e) := by ring
      _ = L * p ^ (m - e) := by rw [← hL_eq]
  have hdvd_pmL' : ∀ d ∈ elems, d ∣ p ^ m * L' :=
    fun d hd => dvd_trans (dvd_listLcm hd) hL_dvd_pmL'
  have hq_div : ∀ d ∈ elems,
      (3 * (p ^ m : ℚ) * (L' : ℚ)) / (d : ℚ) = ((3 * (p ^ m * L' / d) : ℕ) : ℚ) := by
    intro d hd
    have hd_pos : 0 < d := (helems d hd).1
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    have hdd : d ∣ p ^ m * L' := hdvd_pmL' d hd
    rw [div_eq_iff hd0]
    have hnat : 3 * (p ^ m * L' / d) * d = 3 * p ^ m * L' := by
      rw [mul_assoc, Nat.div_mul_cancel hdd]; ring
    have hq_nat : ((3 * (p ^ m * L' / d) * d : ℕ) : ℚ) = ((3 * p ^ m * L' : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hq_nat ⊢
    linarith
  have hsplit : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) =
      (∑ i ∈ S, (1 : ℚ) / (x i : ℚ)) + ∑ i ∈ Sᶜ, (1 : ℚ) / (x i : ℚ) :=
    (Finset.sum_add_sum_compl S _).symm
  have hS_sum : ∑ i ∈ S, (1 : ℚ) / (x i : ℚ) = (S.card : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ) := by
    calc ∑ i ∈ S, (1 : ℚ) / (x i : ℚ)
        = ∑ _i ∈ S, (1 : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ) := Finset.sum_congr rfl (fun i hi => by
            rw [(Finset.mem_filter.mp hi).2])
      _ = (S.card : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hscaled := congr_arg (fun t : ℚ => (3 * (p ^ m : ℚ) * (L' : ℚ)) * t) hs.2.2
  rw [hsplit, hS_sum, mul_add, mul_one_div, Finset.mul_sum] at hscaled
  have hLy : (3 * (p ^ m : ℚ) * (L' : ℚ)) / (y : ℚ) = ((3 * (p ^ m * L' / y) : ℕ) : ℚ) :=
    hq_div y (List.mem_cons_self ..)
  have hSc_eq : ∑ i ∈ Sᶜ, (3 * (p ^ m : ℚ) * (L' : ℚ)) * ((1 : ℚ) / (x i : ℚ)) =
      ((∑ i ∈ Sᶜ, 3 * (p ^ m * L' / x i) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hmem : x i ∈ elems :=
      List.mem_cons_of_mem y (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
    rw [mul_one_div, hq_div (x i) hmem]
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hpm_pos : (0 : ℚ) < (p ^ m : ℚ) := pow_pos hp_pos m
  have hk2 : ((3 * k ^ 2 : ℕ) : ℚ) = 3 * ((p : ℚ) ^ m) ^ 2 := by
    have : 3 * k ^ 2 = 3 * (p ^ m) ^ 2 := by rw [hpm]
    rw [this]; push_cast; rfl
  have hS_term : (3 * (p ^ m : ℚ) * (L' : ℚ)) * ((S.card : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ)) =
      ((S.card * L' : ℕ) : ℚ) / (p ^ m : ℚ) := by
    rw [hk2, mul_div_assoc', div_eq_div_iff (by positivity) hpm_pos.ne']
    push_cast
    ring
  rw [hLy, hSc_eq, hS_term] at hscaled
  let A : ℕ := 3 * (p ^ m * L' / y)
  let B : ℕ := ∑ i ∈ Sᶜ, 3 * (p ^ m * L' / x i)
  have hAB : (A : ℚ) = ((S.card * L' : ℕ) : ℚ) / (p ^ m : ℚ) + (B : ℚ) := hscaled
  have hmul : ((A * p ^ m : ℕ) : ℚ) = ((S.card * L' + B * p ^ m : ℕ) : ℚ) := by
    have h1 := congr_arg (fun t : ℚ => t * (p ^ m : ℚ)) hAB
    rw [add_mul, div_mul_cancel₀ _ hpm_pos.ne'] at h1
    push_cast at h1 ⊢
    linarith
  have hnat : A * p ^ m = S.card * L' + B * p ^ m := by exact_mod_cast hmul
  have hpm_dvd_sum : p ^ m ∣ S.card * L' + B * p ^ m := ⟨A, by linarith⟩
  have hpm_dvd_prod : p ^ m ∣ S.card * L' :=
    (Nat.dvd_add_left ⟨B, by ring⟩).mp hpm_dvd_sum
  have hcop : Nat.Coprime (p ^ m) L' :=
    (hp_prime.coprime_iff_not_dvd.mpr hnot_dvd).pow_left m
  have hpm_dvd_S : p ^ m ∣ S.card := hcop.dvd_of_dvd_mul_right hpm_dvd_prod
  have hpm_le_S : p ^ m ≤ S.card := Nat.le_of_dvd hS_pos hpm_dvd_S
  rw [hpm] at hpm_le_S
  omega

/-! ### 3. General red-tail colouring lemma (Theorem 12 and Gaiser–Ramezanpour Thm 3.1) -/

/-- For any odd prime power `k` and offset `E < k` with no red-tail witness at any
`1 ≤ e' ≤ E`, the board `[1, 3k² + E]` is not forced. -/
theorem not_forces_red_tail_range {k E n : ℕ} (hk : Odd k) (hp : IsPrimePow k)
    (hEk : E < k) (hno : ∀ e' : ℕ, 1 ≤ e' → e' ≤ E → ¬ HasRedTailWitness k e')
    (hn : n ≤ 3 * k ^ 2 + E) : ¬ Forces k n := by
  obtain ⟨p, m, hp_prime, hm_pos, hpm⟩ := (isPrimePow_nat_iff k).mp hp
  have hp3 : 3 ≤ p := odd_prime_ge_three hp_prime hm_pos hpm hk
  have hk3 : 3 ≤ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp_prime.pos hm_pos
      _ = k := hpm
  intro hF
  obtain ⟨y, x, hs, hc⟩ := hF (fun z => decide ((3 ≤ z ∧ z ≤ 3 * k - 1) ∨ z = 3 * k ^ 2))
  cases hcy : decide ((3 ≤ y ∧ y ≤ 3 * k - 1) ∨ y = 3 * k ^ 2)
  · -- Red case: y, x i ∈ {1, 2} ∪ ([3k, n] \ {3k²})
    have hy_red : y = 1 ∨ y = 2 ∨ (3 * k ≤ y ∧ y ≠ 3 * k ^ 2) := by
      have h1 : ¬ ((3 ≤ y ∧ y ≤ 3 * k - 1) ∨ y = 3 * k ^ 2) := by simpa using hcy
      have hy1 := hs.1.1
      omega
    have hx_red_full : ∀ i : Fin k, x i = 1 ∨ x i = 2 ∨ (3 * k ≤ x i ∧ x i ≠ 3 * k ^ 2) := by
      intro i
      have hci : decide ((3 ≤ x i ∧ x i ≤ 3 * k - 1) ∨ x i = 3 * k ^ 2) = false :=
        (hc i).trans hcy
      have h1 : ¬ ((3 ≤ x i ∧ x i ≤ 3 * k - 1) ∨ x i = 3 * k ^ 2) := by simpa using hci
      have hxi1 := (hs.2.1 i).1
      omega
    have hx_red : ∀ i : Fin k, x i = 1 ∨ x i = 2 ∨ 3 * k ≤ x i := fun i => by
      rcases hx_red_full i with h | h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases hy_red with rfl | rfl | ⟨hy3k, _⟩
    · exact no_solution_y_eq_one hk3 hs hx_red
    · exact no_solution_y_eq_two hk3 hs hx_red
    · by_cases hy_eq : y = 3 * k
      · subst hy_eq
        have hgt := lt_x_of_isSolution (by omega) hs
        by_cases hE0 : E = 0
        · subst hE0
          have hx_lt : ∀ i : Fin k, x i < 3 * k ^ 2 := by
            intro i
            have hi2 := (hs.2.1 i).2
            have hne : x i ≠ 3 * k ^ 2 := by
              have hgt3k := hgt i
              rcases hx_red_full i with h | h | ⟨_, h⟩ <;> omega
            omega
          have hlt_term : ∀ i : Fin k, (1 : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ) < (1 : ℚ) / (x i : ℚ) := by
            intro i
            have hxi_pos : (0 : ℚ) < (x i : ℚ) := by have := (hs.2.1 i).1; positivity
            have h3k2_pos : (0 : ℚ) < ((3 * k ^ 2 : ℕ) : ℚ) := by positivity
            rw [div_lt_div_iff₀ h3k2_pos hxi_pos]
            have : (x i : ℚ) < ((3 * k ^ 2 : ℕ) : ℚ) := by exact_mod_cast hx_lt i
            linarith
          have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hsum := Finset.sum_lt_sum_of_nonempty hne_univ (fun i _ => hlt_term i)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have heq := hs.2.2
          have hL : (k : ℚ) * ((1 : ℚ) / ((3 * k ^ 2 : ℕ) : ℚ)) = (1 : ℚ) / ((3 * k : ℕ) : ℚ) := by
            have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
            push_cast; field_simp
          linarith
        · apply hno E (by omega) le_rfl
          refine ⟨x, by omega, fun i => ?_, ?_⟩
          · have hgt3k := hgt i
            have hi2 := (hs.2.1 i).2
            have hne : x i ≠ 3 * k ^ 2 := by
              rcases hx_red_full i with h | h | ⟨_, h⟩ <;> omega
            exact ⟨by omega, by omega, hne⟩
          · simpa [Nat.cast_mul, Nat.cast_ofNat] using hs.2.2
      · have hy_ge : 3 * k + 1 ≤ y := by omega
        have hle := mul_le_of_isSolution_le (by have := hs.1.1; have := hs.1.2; omega) hs
          (fun i => (hs.2.1 i).2)
        have h1 : k * (3 * k + 1) ≤ k * y := Nat.mul_le_mul_left k hy_ge
        nlinarith
  · -- Blue case: y, x i ∈ [3, 3k - 1] ∪ {3k²}
    have hy_blue : (3 ≤ y ∧ y ≤ 3 * k - 1) ∨ y = 3 * k ^ 2 := by simpa using hcy
    have hx_blue : ∀ i : Fin k, (3 ≤ x i ∧ x i ≤ 3 * k - 1) ∨ x i = 3 * k ^ 2 := by
      intro i
      have hci : decide ((3 ≤ x i ∧ x i ≤ 3 * k - 1) ∨ x i = 3 * k ^ 2) = true :=
        (hc i).trans hcy
      simpa using hci
    exact no_blue_solution_odd_prime_power hk hp hs hy_blue hx_blue

/-- **Odd prime-power lower bound** (Gaiser–Ramezanpour Thm 3.1): `f_2(k) ≥ 3k² + 1`. -/
theorem lower_odd_prime_power_proof (k n : ℕ) (hk : Odd k) (hp : IsPrimePow k)
    (hn : n ≤ 3 * k ^ 2) : ¬ Forces k n :=
  not_forces_red_tail_range (E := 0) hk hp
    (by
      obtain ⟨p, m, hp_prime, hm_pos, hpm⟩ := (isPrimePow_nat_iff k).mp hp
      rw [← hpm]
      exact Nat.pow_pos hp_prime.pos)
    (fun _ h1 h0 => by omega)
    (by omega)

/-- Existence and uniqueness of `e*(k)` (`IsEStar k`) for every `k ≥ 1`. -/
theorem exists_unique_isEStar (k : ℕ) : ∃! e : ℕ, IsEStar k e := by
  classical
  by_cases h : ∃ e : ℕ, 1 ≤ e ∧ e < k ∧ HasRedTailWitness k e
  · let e := Nat.find h
    have hspec : 1 ≤ e ∧ e < k ∧ HasRedTailWitness k e := Nat.find_spec h
    have he : IsEStar k e := Or.inl ⟨hspec.1, hspec.2.1, hspec.2.2, fun e' h1 hlt hw =>
      Nat.find_min h hlt ⟨h1, lt_trans hlt hspec.2.1, hw⟩⟩
    exact ⟨e, he, fun e' he' => IsEStar.unique he' he⟩
  · have hk : IsEStar k k := Or.inr ⟨rfl, fun e' h1 hlt hw => h ⟨e', h1, hlt, hw⟩⟩
    exact ⟨k, hk, fun e' he' => IsEStar.unique he' hk⟩

/-- **Theorem 12 (unconditional red-tail lower bound)** (`f_2(k) ≥ 3k² + e*(k)`):
for every odd prime power `k`, `e*(k)` exists and no board `< 3k² + e*(k)` is forced. -/
theorem lower_red_tail_proof (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) :
    ∃ e : ℕ, IsEStar k e ∧ ∀ n : ℕ, n < 3 * k ^ 2 + e → ¬ Forces k n := by
  obtain ⟨e, he, _⟩ := exists_unique_isEStar k
  obtain ⟨p, m, hp_prime, hm_pos, hpm⟩ := (isPrimePow_nat_iff k).mp hp
  have hp3 : 3 ≤ p := odd_prime_ge_three hp_prime hm_pos hpm hk
  have hk3 : 3 ≤ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp_prime.pos hm_pos
      _ = k := hpm
  refine ⟨e, he, fun n hn => ?_⟩
  have he_pos : 1 ≤ e := by
    rcases he with ⟨h1, _, _, _⟩ | ⟨rfl, _⟩ <;> omega
  have he_le : e ≤ k := by
    rcases he with ⟨_, hlt, _, _⟩ | ⟨rfl, _⟩ <;> omega
  have hno : ∀ e' : ℕ, 1 ≤ e' → e' ≤ e - 1 → ¬ HasRedTailWitness k e' := by
    intro e' h1 hle
    rcases he with ⟨_, _, _, hmin⟩ | ⟨rfl, hnone⟩
    · exact hmin e' h1 (by omega)
    · exact hnone e' h1 (by omega)
  exact not_forces_red_tail_range (E := e - 1) hk hp (by omega) hno (by omega)

end ReciprocalRadoOddPrimePowerBounds.LowerBounds
