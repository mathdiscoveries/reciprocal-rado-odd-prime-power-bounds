/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Core definitions for `ReciprocalRadoOddPrimePowerBounds`

Exact definitions shared by the proved library (matching `Challenge.lean` verbatim),
together with basic monotonicity and uniqueness lemmas.

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ReciprocalRadoOddPrimePowerBounds

open scoped BigOperators

/-- `y, x_1, …, x_k` all lie in `[1, N]` and `1/y = 1/x_1 + … + 1/x_k` in `ℚ`. -/
def IsSolution (k N y : ℕ) (x : Fin k → ℕ) : Prop :=
  (1 ≤ y ∧ y ≤ N) ∧ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧
    (1 : ℚ) / y = ∑ i, (1 : ℚ) / x i

/-- The colouring `c` has a monochromatic solution on `[1, N]`: a solution
whose `y` and every `x_i` receive one colour. -/
def HasMonoSolution (k N : ℕ) (c : ℕ → Bool) : Prop :=
  ∃ (y : ℕ) (x : Fin k → ℕ), IsSolution k N y x ∧ ∀ i, c (x i) = c y

/-- Every 2-colouring of `[1, N]` has a monochromatic solution (`f_2(k) ≤ N`). -/
def Forces (k N : ℕ) : Prop :=
  ∀ c : ℕ → Bool, HasMonoSolution k N c

/-- `IsF2 k n` says `n = f_2(k)`: `n` is the least natural number such that every
2-colouring of `[1, n]` has a monochromatic solution of `1/y = 1/x_1 + … + 1/x_k`. -/
def IsF2 (k n : ℕ) : Prop :=
  Forces k n ∧ ∀ m : ℕ, m < n → ¬ Forces k m

/-- A red-tail witness at offset `e`: a solution `(3k; x_1, …, x_k)` with `k ≥ 1`
and every `x_i ∈ [3k + 1, 3k² + e] \ {3k²}`. -/
def IsRedTailWitness (k e : ℕ) (x : Fin k → ℕ) : Prop :=
  1 ≤ k ∧
    (∀ i, 3 * k + 1 ≤ x i ∧ x i ≤ 3 * k ^ 2 + e ∧ x i ≠ 3 * k ^ 2) ∧
    (1 : ℚ) / (3 * k) = ∑ i, (1 : ℚ) / x i

/-- Existence of a red-tail witness at offset `e`. -/
def HasRedTailWitness (k e : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, IsRedTailWitness k e x

/-- `IsEStar k e` says `e = e*(k)`: either `e ∈ {1, …, k − 1}` is the least offset
with a red-tail witness, or `e = k` and no offset in `{1, …, k − 1}` has one. -/
def IsEStar (k e : ℕ) : Prop :=
  (1 ≤ e ∧ e < k ∧ HasRedTailWitness k e ∧
    ∀ e' : ℕ, 1 ≤ e' → e' < e → ¬ HasRedTailWitness k e') ∨
  (e = k ∧ ∀ e' : ℕ, 1 ≤ e' → e' < k → ¬ HasRedTailWitness k e')

/-- Backwards-compatible `Prop` alias for Theorem 1 (used by `OddUpper`). -/
def MainStatement : Prop :=
  ∀ k : ℕ, Odd k → 7 ≤ k → Forces k (3 * k ^ 2 + 3 * k)

/-- Backwards-compatible `Prop` alias for Theorem 1 (`f_2` form, used by `OddUpper`). -/
def F2Statement : Prop :=
  ∀ k : ℕ, Odd k → 7 ≤ k → ∀ n : ℕ, 3 * k ^ 2 + 3 * k ≤ n → Forces k n

/-- A solution on `[1, N]` is a solution on every larger board. -/
theorem IsSolution.mono {k N M y : ℕ} {x : Fin k → ℕ}
    (h : IsSolution k N y x) (hNM : N ≤ M) : IsSolution k M y x :=
  ⟨⟨h.1.1, h.1.2.trans hNM⟩, fun i => ⟨(h.2.1 i).1, (h.2.1 i).2.trans hNM⟩,
    h.2.2⟩

/-- Monotonicity: `Forces k N` and `N ≤ M` give `Forces k M`. -/
theorem Forces.mono {k N M : ℕ} (h : Forces k N) (hNM : N ≤ M) :
    Forces k M := fun c => by
  obtain ⟨y, x, hs, hc⟩ := h c
  exact ⟨y, x, hs.mono hNM, hc⟩

/-- The main statement gives the `f_2` form. -/
theorem f2Statement_of_mainStatement (h : MainStatement) : F2Statement :=
  fun k hk h7 _ hn => (h k hk h7).mono hn

/-- Uniqueness of `IsF2 k`. -/
theorem IsF2.unique {k n₁ n₂ : ℕ} (h₁ : IsF2 k n₁) (h₂ : IsF2 k n₂) : n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2 n₁ hlt h₁.1
  · exact h₁.2 n₂ hgt h₂.1

/-- Uniqueness of `IsEStar k`. -/
theorem IsEStar.unique {k e₁ e₂ : ℕ} (h₁ : IsEStar k e₁) (h₂ : IsEStar k e₂) : e₁ = e₂ := by
  rcases h₁ with ⟨he1, hk1, hw1, hmin1⟩ | ⟨rfl, hnone1⟩
  · rcases h₂ with ⟨he2, hk2, hw2, hmin2⟩ | ⟨rfl, hnone2⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin2 e₁ he1 hlt hw1
      · exact hmin1 e₂ he2 hgt hw2
    · exact absurd hw1 (hnone2 e₁ he1 hk1)
  · rcases h₂ with ⟨he2, hk2, hw2, _⟩ | ⟨rfl, _⟩
    · exact absurd hw2 (hnone1 e₂ he2 hk2)
    · rfl

end ReciprocalRadoOddPrimePowerBounds
