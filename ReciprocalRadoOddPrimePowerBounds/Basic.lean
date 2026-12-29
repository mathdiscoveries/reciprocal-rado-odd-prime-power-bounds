/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReciprocalRadoOddPrimePowerBounds.Defs
public import ReciprocalRadoOddPrimePowerBounds.OddUpper
public import ReciprocalRadoOddPrimePowerBounds.LowerBounds

/-!
# Proved main theorems for `ReciprocalRadoOddPrimePowerBounds`

Exports every theorem declared in `Challenge.lean` with identical signatures and pure-kernel
proofs (`0 sorry`, `0 native_decide`, standard 3 axioms only, 0 external citations).

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ReciprocalRadoOddPrimePowerBounds

/-- **Theorem 1**: for every odd `k ≥ 7`, every 2-colouring of `[1, 3k² + 3k]`
has a monochromatic solution of `1/y = 1/x_1 + … + 1/x_k`. -/
theorem odd_upper (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) :
    Forces k (3 * k ^ 2 + 3 * k) :=
  OddUpper.odd_upper k hk h7

/-- **Corollary 2 (`f_2` monotonicity form)**: for every odd `k ≥ 7`, every board
of size `n ≥ 3k² + 3k` is forced. -/
theorem f2_upper (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) (n : ℕ)
    (hn : 3 * k ^ 2 + 3 * k ≤ n) :
    Forces k n :=
  (odd_upper k hk h7).mono hn

/-- **Proposition 6 (parity rigidity on `[1, 3k²]`)**: for odd `k ≥ 7` and `N ≥ 3k²`,
every 2-colouring of `[1, N]` without a monochromatic solution has `c 3 = c 4 ≠ c 2`. -/
theorem prop2_board (k N : ℕ) (hk : Odd k) (h7 : 7 ≤ k) (hN : 3 * k ^ 2 ≤ N)
    (c : ℕ → Bool) (hc : ¬ HasMonoSolution k N c) :
    c 3 = c 4 ∧ c 3 ≠ c 2 :=
  OddUpper.prop2_board_odd k N hk h7 hN c hc

/-- **Proposition 7 (forced colours up to `2k(k+1)`)**: in the setting of Proposition 6 (`k ≥ 7` odd, `N ≥ 3k²`,
no monochromatic solution), eight further colours are forced. -/
theorem remark26_forced_colours (k N : ℕ) (hk : Odd k) (h7 : 7 ≤ k)
    (hN : 3 * k ^ 2 ≤ N) (c : ℕ → Bool) (hc : ¬ HasMonoSolution k N c) :
    c (3 * k) = c 2 ∧
    c (2 * k * (k + 1)) = c 2 ∧
    c ((k + 1) ^ 2) = c 2 ∧
    (∀ m : ℕ, 2 * m = (k + 1) * (k + 3) → c m = c 2) ∧
    c (3 * (k + 1)) = c 2 ∧
    c (2 * k) = c 3 ∧
    c (2 * (k + 1)) = c 3 ∧
    c 6 = c 3 :=
  OddUpper.remark26_odd k N hk h7 hN c hc

/-- **Proposition 9 (general block lower bound)** (`f_2(k) ≥ 3k²` for `k ≥ 3`, Gaiser–Ramezanpour Thm 1.1(ii)):
no board strictly below `3k²` is forced. -/
theorem lower_general (k n : ℕ) (h3 : 3 ≤ k) (hn : n < 3 * k ^ 2) :
    ¬ Forces k n :=
  LowerBounds.lower_general_proof k n h3 hn

/-- **Theorem 10 (odd prime-power lower bound)** (`f_2(k) ≥ 3k² + 1`, Gaiser–Ramezanpour Thm 3.1):
for every odd prime power `k`, no board of size `≤ 3k²` is forced. -/
theorem lower_odd_prime_power (k n : ℕ) (hk : Odd k) (hp : IsPrimePow k)
    (hn : n ≤ 3 * k ^ 2) :
    ¬ Forces k n :=
  LowerBounds.lower_odd_prime_power_proof k n hk hp hn

/-- **Theorem 12 (unconditional red-tail lower bound)** (`f_2(k) ≥ 3k² + e*(k)`):
for every odd prime power `k`, `e*(k)` exists and no board strictly below `3k² + e*(k)` is forced. -/
theorem lower_red_tail (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) :
    ∃ e : ℕ, IsEStar k e ∧ ∀ n : ℕ, n < 3 * k ^ 2 + e → ¬ Forces k n :=
  LowerBounds.lower_red_tail_proof k hk hp

private theorem exists_unique_isF2_of_forces {k N : ℕ} (hF : Forces k N) :
    ∃! n : ℕ, IsF2 k n := by
  classical
  have hex : ∃ m : ℕ, Forces k m := ⟨N, hF⟩
  let n := Nat.find hex
  have hn : IsF2 k n := ⟨Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  exact ⟨n, hn, fun n' hn' => IsF2.unique hn' hn⟩

/-- **Corollary 3 (general odd corridor)**: for every odd `k ≥ 7`, `f_2(k)` exists uniquely and
satisfies `3k² ≤ f_2(k) ≤ 3k² + 3k`. -/
theorem cor3_odd (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) :
    (∃! n : ℕ, IsF2 k n) ∧
      ∀ n : ℕ, IsF2 k n → 3 * k ^ 2 ≤ n ∧ n ≤ 3 * k ^ 2 + 3 * k := by
  have hup := odd_upper k hk h7
  refine ⟨exists_unique_isF2_of_forces hup, fun n hf => ⟨?_, ?_⟩⟩
  · by_contra hlt
    exact lower_general k n (by omega) (by omega) hf.1
  · by_contra hgt
    exact hf.2 (3 * k ^ 2 + 3 * k) (by omega) hup

/-- **Corollary 4 (strict odd prime-power corridor)**: for every odd prime power `k ≥ 7`, `f_2(k)` exists
uniquely and satisfies `3k² + 1 ≤ f_2(k) ≤ 3k² + 3k`. -/
theorem cor3_odd_prime_power (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) (h7 : 7 ≤ k) :
    (∃! n : ℕ, IsF2 k n) ∧
      ∀ n : ℕ, IsF2 k n → 3 * k ^ 2 + 1 ≤ n ∧ n ≤ 3 * k ^ 2 + 3 * k := by
  have hup := odd_upper k hk h7
  refine ⟨exists_unique_isF2_of_forces hup, fun n hf => ⟨?_, ?_⟩⟩
  · by_contra hlt
    exact lower_odd_prime_power k n hk hp (by omega) hf.1
  · by_contra hgt
    exact hf.2 (3 * k ^ 2 + 3 * k) (by omega) hup

/-- **Corollary 5 (refined red-tail corridor)**: for every odd prime power `k ≥ 7`,
both `e*(k)` and `f_2(k)` exist uniquely and satisfy `3k² + e*(k) ≤ f_2(k) ≤ 3k² + 3k`. -/
theorem cor3_red_tail (k : ℕ) (hk : Odd k) (hp : IsPrimePow k) (h7 : 7 ≤ k) :
    (∃! e : ℕ, IsEStar k e) ∧
    (∃! n : ℕ, IsF2 k n) ∧
    ∀ e n : ℕ, IsEStar k e → IsF2 k n →
      3 * k ^ 2 + e ≤ n ∧ n ≤ 3 * k ^ 2 + 3 * k := by
  have hup := odd_upper k hk h7
  obtain ⟨e₀, he₀, hlow⟩ := lower_red_tail k hk hp
  refine ⟨LowerBounds.exists_unique_isEStar k, exists_unique_isF2_of_forces hup,
    fun e n he hf => ⟨?_, ?_⟩⟩
  · have he_eq : e = e₀ := IsEStar.unique he he₀
    subst he_eq
    by_contra hlt
    exact hlow n (by omega) hf.1
  · by_contra hgt
    exact hf.2 (3 * k ^ 2 + 3 * k) (by omega) hup

end ReciprocalRadoOddPrimePowerBounds
