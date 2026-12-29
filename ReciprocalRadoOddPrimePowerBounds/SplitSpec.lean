/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReciprocalRadoOddPrimePowerBounds

/-!
# Frozen statements: the one-split class bounds for `k` prime to 6

Unimported auxiliary specification recording candidate one-split class statements for
`k` coprime to `6` (not proved in this package and not part of the companion Draft 3 paper).
`Forces`, `HasMonoSolution` and `IsSolution` are those of `Challenge.lean`.

* `SplitStatementOne`: for every `k ≡ 1 (mod 6)`, `k ≥ 7`, every 2-colouring of
  `[1, 3k² + (k − 1)/2]` has a monochromatic solution of
  `1/y = 1/x_1 + … + 1/x_k`.
* `SplitStatementFive`: for every `k ≡ 5 (mod 6)`, `k ≥ 11`, every 2-colouring
  of `[1, 3k² + k − 2]` has one.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ReciprocalRadoOddPrimePowerBounds

/-- For every `k ≡ 1 (mod 6)` with `k ≥ 7`, every 2-colouring of
`[1, 3k² + (k − 1)/2]` has a monochromatic solution (`f_2(k) ≤ 3k² + (k − 1)/2`). -/
def SplitStatementOne : Prop :=
  ∀ k : ℕ, k % 6 = 1 → 7 ≤ k → Forces k (3 * k ^ 2 + (k - 1) / 2)

/-- For every `k ≡ 5 (mod 6)` with `k ≥ 11`, every 2-colouring of
`[1, 3k² + k − 2]` has a monochromatic solution (`f_2(k) ≤ 3k² + k − 2`). -/
def SplitStatementFive : Prop :=
  ∀ k : ℕ, k % 6 = 5 → 11 ≤ k → Forces k (3 * k ^ 2 + k - 2)

/-! Board sizes at the smallest cases, as a reading aid for the statements. -/

example : 3 * 7 ^ 2 + (7 - 1) / 2 = 150 := by norm_num
example : 3 * 13 ^ 2 + (13 - 1) / 2 = 513 := by norm_num
example : 3 * 11 ^ 2 + 11 - 2 = 372 := by norm_num
example : 3 * 17 ^ 2 + 17 - 2 = 882 := by norm_num

end ReciprocalRadoOddPrimePowerBounds
