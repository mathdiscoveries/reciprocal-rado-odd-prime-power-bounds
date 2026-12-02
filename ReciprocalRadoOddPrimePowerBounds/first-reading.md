# Phase 1: independent first reading (blind)

Seat: lean-auditor-blind, model claude-opus-5-5 (family anthropic). Date 2026-12-01.
Spec author: gemini (via agy), family google.

Read in Phase 1, after `shasum -a 256 -c ../INPUT.sha256` reported OK for all 13 staged
files: `note-d2-tight.md`, `Challenge.lean`, `ReciprocalRadoOddPrimePowerBounds/Sanity.lean`,
`fidelity-packet.json`. Not opened in Phase 1: `backtranslation.json` and every proof file
(`Defs.lean`, `Basic.lean`, `OddUpper.lean`, `LowerBounds.lean`, `Verify.lean`, `Solution.lean`,
`SplitSpec.lean`, the root module).

## 1. Definitions (Challenge.lean against note §1)

| Definition | Lean content | Note §1 | Reading |
|---|---|---|---|
| `IsSolution k N y x` | `1 ≤ y ≤ N`, `∀ i, 1 ≤ x i ≤ N`, `(1:ℚ)/↑y = ∑ i, (1:ℚ)/↑(x i)` | "a tuple (y; x_1, …, x_k) of positive integers with 1/y = 1/x_1 + … + 1/x_k, the x_i not necessarily distinct"; "lies in a set S if y and all x_i lie in S" | Exact. `x : Fin k → ℕ` is an ordered k-tuple with repetitions allowed (matches "not necessarily distinct"; order is irrelevant to the sum). Positivity is enforced by the lower bounds `1 ≤ y`, `1 ≤ x i`, so no `1/0 = 0` collapse in ℚ. |
| `HasMonoSolution k N c` | `∃ y x, IsSolution k N y x ∧ ∀ i, c (x i) = c y` | a monochromatic solution in [1, N] | Exact. `c : ℕ → Bool` is a 2-colouring of all of ℕ, but `IsSolution` confines `y` and every `x i` to [1, N], so only the restriction of `c` to [1, N] matters. Every 2-colouring of [1, N] extends to some `c : ℕ → Bool`, and every such `c` restricts to one. |
| `Forces k N` | `∀ c : ℕ → Bool, HasMonoSolution k N c` | "every 2-colouring of [1, n] has a monochromatic solution" | Exact (by the extension/restriction remark above). Monotone in `N`: a solution on [1, N] is a solution on [1, N′] for N′ ≥ N. `Forces k 0` is false (`1 ≤ y ≤ 0` impossible). |
| `IsF2 k n` | `Forces k n ∧ ∀ m < n, ¬ Forces k m` | "f_2(k) is the least n such that every 2-colouring of [1, n] has a monochromatic solution" | Exact: `n` is the least forcing board. Uniqueness of such `n` is immediate (two least elements coincide); existence needs some forcing board. |
| `IsRedTailWitness k e x` | `1 ≤ k`, `∀ i, 3k+1 ≤ x i ≤ 3k²+e ∧ x i ≠ 3k²`, `(1:ℚ)/(3*↑k) = ∑ i, (1:ℚ)/↑(x i)` | "1/(3k) is a sum of k unit fractions with denominators in [3k + 1, 3k² + e], none equal to 3k²" | Exact. The `1 ≤ k` guard only removes the degenerate `k = 0` case (where `1/(3·0) = 0` in ℚ would equal the empty sum); the note defines e*(k) only for k ≥ 3 anyway. Per the packet's `value_typed`, the left side is `1 / (3 * (↑k : ℚ))`: the cast is of `k`, multiplication is in ℚ, equal to `↑(3k)`. All `x i ≥ 3k + 1 ≥ 4`, so no zero denominators. `3 * k ^ 2` parses as `3 * (k ^ 2)`. |
| `HasRedTailWitness k e` | `∃ x, IsRedTailWitness k e x` | existence of such a representation | Exact. Monotone in `e` (the window [3k+1, 3k²+e] only grows). |
| `IsEStar k e` | `(1 ≤ e ∧ e < k ∧ HasRedTailWitness k e ∧ ∀ e', 1 ≤ e' → e' < e → ¬ HasRedTailWitness k e') ∨ (e = k ∧ ∀ e', 1 ≤ e' → e' < k → ¬ HasRedTailWitness k e')` | "e*(k) is the least e ∈ {1, …, k − 1} such that … and e*(k) = k if there is none" | Exact. Independently checked that `IsEStar k ·` holds for exactly one `e` for every `k`: two first-disjunct values are each below the other's least, so equal; a first-disjunct `e < k` with a witness contradicts the second disjunct's "no witness in [1, k − 1]"; the second disjunct pins `e = k`. Existence is classical (take the least witnessed offset in [1, k − 1] if any, else `k`). Hence `∃ e, IsEStar k e ∧ P e` is equivalent to `P (e*(k))`, not weaker. |

## 2. Footguns flagged in `fidelity-packet.json`

1. `division_operator` in `IsSolution` (`HDiv.hDiv at Rat`). The division is field division in ℚ
   after `Nat.cast`, never truncating ℕ division: the packet's `value_typed` shows
   `1 / (↑y : ℚ)` and `1 / (↑(x i) : ℚ)`, and the packet's `cast_targets` lists only
   `Nat.cast : ℕ → ℚ`. The only ℚ hazard, `1/0 = 0`, is excluded by the conjuncts `1 ≤ y` and
   `1 ≤ x i`. Benign.
2. `division_operator` in `IsRedTailWitness` (`HDiv.hDiv at Rat`). Same: ℚ field division of
   `1 / (3 * (↑k : ℚ))` and `1 / (↑(x i) : ℚ)`. Zero denominators are excluded by `1 ≤ k` and
   `3k + 1 ≤ x i`. Benign.

No other division appears in any Challenge statement: the label (k+1)(k+3)/2 of Remark 2.6 is
encoded division-free (`∀ m, 2 * m = (k + 1) * (k + 3) → c m = c 2`), and no statement uses ℕ
subtraction (the note's "e*(k) ≤ f_2(k) − 3k² ≤ 3k" is stated additively as
`3k² + e ≤ n ∧ n ≤ 3k² + 3k`, equivalent over ℕ given `3k² ≤ 3k² + e ≤ n`).

## 3. Theorem-by-theorem reading (10 claims)

Common binder check: every `k`, `N`, `n`, `e`, `m` is `ℕ`; `Odd k` on ℕ is `∃ m, k = 2m + 1`;
`IsPrimePow k` is Mathlib's `∃ p n, p.Prime ∧ 0 < n ∧ p ^ n = k`, so `Odd k ∧ IsPrimePow k`
is exactly "k = p^m with p an odd prime and m ≥ 1" (hence k ≥ 3). Colourings are
`c : ℕ → Bool` (two colours). Quantifier order is ∀-hypotheses-then-conclusion throughout, with no
∃/∀ swap.

### 3.1 `odd_upper` — Theorem 1 (main)
Lean: `∀ k, Odd k → 7 ≤ k → Forces k (3 * k ^ 2 + 3 * k)`.
Note: "For every odd integer k ≥ 7, every 2-colouring of [1, 3k² + 3k] has a monochromatic
solution of 1/y = 1/x_1 + … + 1/x_k (the x_i need not be distinct)."
Same range of k (odd, ≥ 7), same board, same equation, repetitions allowed, no extra hypothesis.
**Grade: exact.**

### 3.2 `f2_upper` — Theorem 1, displayed bound
Lean: `∀ k, Odd k → 7 ≤ k → ∀ n, 3k² + 3k ≤ n → Forces k n`.
Note: "f_2(k) ≤ 3k² + 3k for every odd k ≥ 7."
Since `Forces k ·` is upward closed, "the least forcing board is ≤ M" is equivalent to "every
board n ≥ M forces". The Lean form states exactly this, avoiding any appeal to `IsF2` existence.
**Grade: exact.**

### 3.3 `prop2_board` — Proposition 2 (main)
Lean: `∀ k N, Odd k → 7 ≤ k → 3k² ≤ N → ∀ c, ¬ HasMonoSolution k N c → c 3 = c 4 ∧ c 3 ≠ c 2`.
Note: "Let k ≥ 7 be odd, N ≥ 3k², and c a 2-colouring of [1, N] with no monochromatic solution.
Then c(3) = c(4) ≠ c(2)."
`c(3) = c(4) ≠ c(2)` is `c 3 = c 4 ∧ c 4 ≠ c 2`, equivalent to the Lean conjunction. 2, 3, 4 lie
in [1, N] (N ≥ 147), so their colours are colours of the board. **Grade: exact.**
Non-vacuity: `Sanity.not_hasMono_k7_N147` is a full kernel proof that at k = 7, N = 147 the
colouring B = [3, 20] ∪ {147}, R = {1, 2} ∪ [21, 146] (the source Theorem 3.1 colouring, k = 7
prime) has no monochromatic solution; `Sanity.prop2_board_nonvacuous` packages k = 7, N = 147,
that colouring and that proof. I read the proof's case split by hand: red y = 1 (≥ 2 twos
overshoot, ≤ 1 two gives ≤ 1/2 + 7/21 < 1), red y = 2 (all x_i ≥ 21, sum ≤ 1/3 < 1/2), red
y ≥ 21 (all x_i ≤ 146, sum ≥ 7/146 > 1/21), blue y ∈ [3, 20] (no 147: sum ≥ 7/20 > 1/3; all
147: forces y = 21, not blue; 1 to 6 copies of 147: clearing by 3·7·L′ with 7 ∤ L′ forces
7 | (#147-copies), impossible). The hypotheses are jointly satisfiable, and the conclusion holds on
that witness (c 3 = c 4 = true, c 2 = false).

### 3.4 `remark26_forced_colours` — Remark 2.6
Lean: same hypotheses as `prop2_board`; conclusion the 8-fold conjunction
`c(3k) = c 2`, `c(2k(k+1)) = c 2`, `c((k+1)²) = c 2`, `∀ m, 2m = (k+1)(k+3) → c m = c 2`,
`c(3(k+1)) = c 2`, `c(2k) = c 3`, `c(2(k+1)) = c 3`, `c 6 = c 3`.
Note: "With N ≥ 3k² and no monochromatic solution, c(3) = c(4) = X and c(2) = X′. … give
c(3k) = c(2k(k+1)) = c((k+1)²) = c((k+1)(k+3)/2) = c(3(k+1)) = X′ and c(2k) = c(2(k+1)) = X. …
so c(6) = X."
With two colours and c(2) ≠ c(3) (Proposition 2), X = c 3 and X′ = c 2, so the five X′ equalities
become `= c 2` and the three X equalities become `= c 3`; all eight colours of the remark appear,
no more, no fewer. The label (k+1)(k+3)/2 is encoded as "every m with 2m = (k+1)(k+3)": for odd k
the product of two consecutive even numbers is even, so exactly one such m exists and the clause is
equivalent to `c((k+1)(k+3)/2) = c 2` (no truncating division, no vacuity). Every label is
≤ 2k(k+1) ≤ 3k² ≤ N, so all eight are colours on the board. I re-walked the note's derivation
(Chain 3 steps 1–3, 5–8 via D34, D36, D13, D12, D17, D22, D33; c(6) = X via D35, D25, D26, D29) and
it supports exactly these eight. **Grade: exact.**
Non-vacuity: `Sanity.remark26_forced_colours_nonvacuous` (same k = 7, N = 147 witness).

### 3.5 `lower_general` — cited lower bound (Corollary 3, first sentence's lower half)
Lean: `∀ k n, 3 ≤ k → n < 3k² → ¬ Forces k n`.
Note: "f_2(k) ≥ 3k² for k ≥ 3 is Gaiser and Ramezanpour, arXiv:2607.04373v1, Theorem 1.1(ii)".
"f_2(k) ≥ 3k²" is "no board below 3k² forces". Same k-range (all k ≥ 3, odd or even), matching the
note's statement of the cited result and its §1 scope remark ("That colouring has no
monochromatic solution for k ≥ 3"). **Grade: exact.**
Non-vacuity: `Sanity.lower_general_nonvacuous` (k = 3, n = 26). The conclusion is not trivially
true: `Sanity.forces_k1_N1` shows `Forces` can hold.

### 3.6 `lower_odd_prime_power` — cited lower bound (Corollary 3, second sentence's lower half)
Lean: `∀ k n, Odd k → IsPrimePow k → n ≤ 3k² → ¬ Forces k n`.
Note: "f_2(k) ≥ 3k² + 1 at every odd prime power k is the same source's Theorem 3.1".
"f_2(k) ≥ 3k² + 1" is "no board n ≤ 3k² forces". Every odd prime power (k ≥ 3), as the note
states it. **Grade: exact.**
Non-vacuity: `Sanity.lower_odd_prime_power_nonvacuous` (k = 7, n = 147); the concrete instance
`Sanity.not_forces_k7_N147` is itself kernel-proved.

### 3.7 `lower_red_tail` — note-d1 (a)
Lean: `∀ k, Odd k → IsPrimePow k → ∃ e, IsEStar k e ∧ ∀ n < 3k² + e, ¬ Forces k n`.
Note: "f_2(k) ≥ 3k² + e*(k) at every odd prime power k ≥ 3 is statement (a) of the pod's note-d1".
By uniqueness of `IsEStar k ·` (§1), the ∃ pins e = e*(k), so this is exactly
"no board below 3k² + e*(k) forces" at every odd prime power. **Grade: exact.**
Remark for the record: the note cites this and makes its second display conditional on it;
the Lean states it as a theorem to be proved (no hypothesis), matching statement (a) itself.
Non-vacuity: `Sanity.lower_red_tail_nonvacuous` (k = 7). `IsEStar` itself is exercised by
`Sanity.isEStar_k3_e3` (second disjunct, kernel-proved exhaustively), `Sanity.not_isEStar_k7_e4`
and `Sanity.not_isEStar_k3_e2`; `HasRedTailWitness 7 3` holds (`Sanity.hasRedTailWitness_k7_e3`).

### 3.8 `cor3_odd` — Corollary 3, first sentence (main)
Lean: `∀ k, Odd k → 7 ≤ k → (∃! n, IsF2 k n) ∧ ∀ n, IsF2 k n → 3k² ≤ n ∧ n ≤ 3k² + 3k`.
Note: "For every odd k ≥ 7, 3k² ≤ f_2(k) ≤ 3k² + 3k".
The ∃! conjunct makes f_2(k) well defined (the note presupposes it); the bound is then stated for
the unique value. The trailing "so f_2(k) = 3k² + O(k) on the odd integers" is a restatement with
explicit constants. **Grade: exact.**

### 3.9 `cor3_odd_prime_power` — Corollary 3, second sentence (main)
Lean: `∀ k, Odd k → IsPrimePow k → 7 ≤ k → (∃! n, IsF2 k n) ∧ ∀ n, IsF2 k n → 3k² + 1 ≤ n ∧ n ≤ 3k² + 3k`.
Note: "For every odd prime power k ≥ 7, 3k² + 1 ≤ f_2(k) ≤ 3k² + 3k."
**Grade: exact.**

### 3.10 `cor3_red_tail` — Corollary 3, second display
Lean: `∀ k, Odd k → IsPrimePow k → 7 ≤ k → (∃! e, IsEStar k e) ∧ (∃! n, IsF2 k n) ∧
∀ e n, IsEStar k e → IsF2 k n → 3k² + e ≤ n ∧ n ≤ 3k² + 3k`.
Note: "Assuming note-d1 (a), for every odd prime power k ≥ 7, 3k² + e*(k) ≤ f_2(k) ≤ 3k² + 3k,
so e*(k) ≤ f_2(k) − 3k² ≤ 3k."
The conclusion matches exactly (the subtraction form follows additively over ℕ). The Lean drops
the hypothesis "Assuming note-d1 (a)": that hypothesis is precisely `lower_red_tail`, which is
itself a Challenge theorem, so the Lean statement equals the note's conclusion with its stated
hypothesis discharged inside the same spec. It is not weaker and not a different object; it is the
conditional claim's consequent, made unconditional by another audited statement. The docstring
says "unconditional", which is accurate for the Lean and should be described that way in any
public text (the note's prose still calls the display conditional). **Grade: exact.**

## 4. Edge cases and checks

- k = 3 and k = 5 are excluded from the upper bounds by `7 ≤ k` (the note says the bound is false
  at k = 3 and the proof does not apply at k = 5). Correct.
- Even k are excluded from the upper bounds by `Odd k`. Correct.
- Lower bounds: `lower_general` covers all k ≥ 3 (including even); the prime-power lower bounds
  cover all odd prime powers including 3 and 5. Matches the note's statements of the cited results.
- `3 * k ^ 2` is `3 * (k ^ 2)` everywhere; no ℕ subtraction or ℕ division in any statement.
- Coercions: only `Nat.cast : ℕ → ℚ` (packet `cast_targets`), inside `IsSolution` and
  `IsRedTailWitness`.
- Vacuity of conclusions: `Forces` is not trivially false (`Sanity.hasMono_k7_const`,
  `Sanity.forces_k1_N1`) and not trivially true (`Sanity.not_forces_k2_N5`,
  `Sanity.not_forces_k7_N147`). `IsSolution` is exercised on the note's own k = 11 closing
  identity C′ (`Sanity.isSolution_k11_close`, checked by hand: 15 + 20 + 22 + 33 = 90 over 1980)
  and rejects a planted wrong one.
- Non-vacuity witnesses for `odd_upper`, `f2_upper`, `cor3_*` and `lower_*` only show the
  hypotheses are satisfiable (k = 7 odd, prime, ≥ 7). That is all those hypotheses need; the
  substantive witness is the kernel-proved `¬ HasMonoSolution 7 147 c` for the two theorems with a
  `¬ HasMonoSolution` premise.

## 5. Not graded (outside the 10 Challenge claims)

The note's internal lemmas (T1, B, N, C′, Propositions A′, B′, C′) are proof steps of Theorem 1 and
Proposition 2, not separate claims of the Challenge. The §6 identities W1–W3 and V_τ ("each identity
proved (exact polynomial check); their use is a lead only") and §5 items are not in `Challenge.lean`;
they are leads, not results of the note. The Remark's later-work bounds (note-d2-split) are a draft
outside this note's claims. None of these is required for the 10 graded claims.

## 6. Phase 1 grades

| # | Claim | Lean theorem | Grade |
|---|---|---|---|
| 1 | Theorem 1 | `odd_upper` | exact |
| 2 | Theorem 1 (f_2 display) | `f2_upper` | exact |
| 3 | Proposition 2 | `prop2_board` | exact |
| 4 | Remark 2.6 | `remark26_forced_colours` | exact |
| 5 | f_2(k) ≥ 3k², k ≥ 3 (cited) | `lower_general` | exact |
| 6 | f_2(k) ≥ 3k² + 1, odd prime powers (cited) | `lower_odd_prime_power` | exact |
| 7 | note-d1 (a) (cited) | `lower_red_tail` | exact |
| 8 | Corollary 3, odd k ≥ 7 | `cor3_odd` | exact |
| 9 | Corollary 3, odd prime powers ≥ 7 | `cor3_odd_prime_power` | exact |
| 10 | Corollary 3, red-tail display | `cor3_red_tail` | exact (hypothesis discharged by `lower_red_tail`) |

Phase 1 found no statement-fidelity red. Phase 2 must still confirm that the proof files'
definitions match these, that no axiom, `sorry` or `native_decide` enters, and that the
verification file covers all 10 theorems.
