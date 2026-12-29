/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Frozen statements for `reciprocal-rado-odd-prime-power-bounds`

Statement-first pure-kernel specification covering all 10 main results of the companion Draft 3
paper (`https://doi.org/10.5281/zenodo.24736490`):
* Theorem 1 (`odd_upper`) and Corollary 2 (`f2_upper`): `f_2(k) ≤ 3k² + 3k` for every odd `k ≥ 7`.
* Proposition 6 (`prop2_board`): on `[1, N]` with `N ≥ 3k²` and odd `k ≥ 7`, every
  2-colouring without a monochromatic solution satisfies `c(3) = c(4) ≠ c(2)`.
* Proposition 7 (`remark26_forced_colours`) gives eight further colour equalities for
  2-colourings of `[1, N]` without a monochromatic solution, for `N ≥ 3k²` and odd `k ≥ 7`.
* Lower bounds proved directly in pure-kernel Lean 4 (zero external citations):
  * Proposition 9 (`lower_general`): `f_2(k) ≥ 3k²` for every `k ≥ 3` (Gaiser–Ramezanpour Thm 1.1(ii)).
  * Theorem 10 (`lower_odd_prime_power`): `f_2(k) ≥ 3k² + 1` for every odd prime power `k` (Thm 3.1).
  * Theorem 12 (`lower_red_tail`): `f_2(k) ≥ 3k² + e*(k)` for every odd prime power `k`.
* Corollaries 3–5 two-sided `f_2(k)` bounds (`cor3_odd`, `cor3_odd_prime_power`, `cor3_red_tail`):
  unconditional existence, uniqueness, and upper/lower bounds on `f_2(k)` and `e*(k)`.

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

/-- **Theorem 1**: for every odd `k ≥ 7`, every 2-colouring of `[1, 3k² + 3k]`
has a monochromatic solution of `1/y = 1/x_1 + … + 1/x_k`. -/
theorem odd_upper (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) :
    Forces k (3 * k ^ 2 + 3 * k) := by
  sorry

/-- **Corollary 2 (`f_2` monotonicity form)**: for every odd `k ≥ 7`, every board
of size `n ≥ 3k² + 3k` is forced. -/
theorem f2_upper (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) (n : ℕ)
    (hn : 3 * k ^ 2 + 3 * k ≤ n) :
    Forces k n := by
  sorry

/-- **Proposition 6 (parity rigidity on `[1, 3k²]`)**: for odd `k ≥ 7` and `N ≥ 3k²`,
every 2-colouring of `[1, N]` without a monochromatic solution has `c 3 = c 4 ≠ c 2`. -/
theorem prop2_board (k N : ℕ) (hk : Odd k) (h7 : 7 ≤ k) (hN : 3 * k ^ 2 ≤ N)
    (c : ℕ → Bool) (hc : ¬ HasMonoSolution k N c) :
    c 3 = c 4 ∧ c 3 ≠ c 2 := by
  sorry

/-- **Proposition 7 (forced colours up to `2k(k+1)`)**: in the setting of Proposition 6 (`k ≥ 7` odd, `N ≥ 3k²`,
no monochromatic solution), eight further colours are forced:
`c(3k) = c(2k(k+1)) = c((k+1)²) = c((k+1)(k+3)/2) = c(3(k+1)) = c(2)` and
`c(2k) = c(2(k+1)) = c(6) = c(3)`. -/
theorem remark26_forced_colours (k N : ℕ) (hk : Odd k) (h7 : 7 ≤ k)
    (hN : 3 * k ^ 2 ≤ N) (c : ℕ → Bool) (hc : ¬ HasMonoSolution k N c) :
    c (3 * k) = c 2 ∧
    c (2 * k * (k + 1)) = c 2 ∧
    c ((k + 1) ^ 2) = c 2 ∧
    (∀ m : ℕ, 2 * m = (k + 1) * (k + 3) → c m = c 2) ∧
    c (3 * (k + 1)) = c 2 ∧
    c (2 * k) = c 3 ∧
    c (2 * (k + 1)) = c 3 ∧
    c 6 = c 3 := by
  sorry

/-- **Proposition 9 (general block lower bound)** (`f_2(k) ≥ 3k²` for `k ≥ 3`, Gaiser–Ramezanpour Thm 1.1(ii)):
no board strictly below `3k²` is forced. -/
theorem lower_general (k n : ℕ) (h3 : 3 ≤ k) (hn : n < 3 * k ^ 2) :
    ¬ Forces k n := by
  sorry

/-- **Theorem 10 (odd prime-power lower bound)** (`f_2(k) ≥ 3k² + 1`, Gaiser–Ramezanpour Thm 3.1):
for every odd prime power `k`, no board of size `≤ 3k²` is forced. -/
theorem lower_odd_prime_power (k n : ℕ) (hk : Odd k) (hp : IsPrimePow k)
    (hn : n ≤ 3 * k ^ 2) :
    ¬ Forces k n := by
  sorry

/-- **Theorem 12 (unconditional red-tail lower bound)** (`f_2(k) ≥ 3k² + e*(k)`):
for every odd prime power `k`, `e*(k)` exists and no board strictly below `3k² + e*(k)` is forced. -/
theorem lower_red_tail (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) :
    ∃ e : ℕ, IsEStar k e ∧ ∀ n : ℕ, n < 3 * k ^ 2 + e → ¬ Forces k n := by
  sorry

/-- **Corollary 3 (general odd corridor)**: for every odd `k ≥ 7`, `f_2(k)` exists uniquely and
satisfies `3k² ≤ f_2(k) ≤ 3k² + 3k`. -/
theorem cor3_odd (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) :
    (∃! n : ℕ, IsF2 k n) ∧
      ∀ n : ℕ, IsF2 k n → 3 * k ^ 2 ≤ n ∧ n ≤ 3 * k ^ 2 + 3 * k := by
  sorry

/-- **Corollary 4 (strict odd prime-power corridor)**: for every odd prime power `k ≥ 7`, `f_2(k)` exists
uniquely and satisfies `3k² + 1 ≤ f_2(k) ≤ 3k² + 3k`. -/
theorem cor3_odd_prime_power (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) (h7 : 7 ≤ k) :
    (∃! n : ℕ, IsF2 k n) ∧
      ∀ n : ℕ, IsF2 k n → 3 * k ^ 2 + 1 ≤ n ∧ n ≤ 3 * k ^ 2 + 3 * k := by
  sorry

/-- **Corollary 5 (refined red-tail corridor)**: for every odd prime power `k ≥ 7`,
both `e*(k)` and `f_2(k)` exist uniquely and satisfy `3k² + e*(k) ≤ f_2(k) ≤ 3k² + 3k`. -/
theorem cor3_red_tail (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) (h7 : 7 ≤ k) :
    (∃! e : ℕ, IsEStar k e) ∧
    (∃! n : ℕ, IsF2 k n) ∧
    ∀ e n : ℕ, IsEStar k e → IsF2 k n →
      3 * k ^ 2 + e ≤ n ∧ n ≤ 3 * k ^ 2 + 3 * k := by
  sorry

end ReciprocalRadoOddPrimePowerBounds
