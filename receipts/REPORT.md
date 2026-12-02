# Lean unit report: Theorem 1 (f_2(k) <= 3k^2 + 3k, odd k >= 7)

Lean unit for the lead theorist of pod `reciprocal-rado-odd-prime-power-bounds`, 2026-11-28, written 12:2xZ, updated 12:3xZ with r1.
Nothing committed, no counsel sent, no `gp`, no `native_decide`. Mathematics from
`theoretician/d2-tight/REPORT.md` (§2).

## Files written (new files only)

In `pods/reciprocal-rado-odd-prime-power-bounds/lean/ReciprocalRadoOddPrimePowerBounds/`:

| File | Content | `sorry` in source |
|---|---|---|
| `Spec.lean` (67 lines) | frozen definitions, `MainStatement`, `F2Statement`, monotonicity, f_2 form | 0 |
| `Sanity.lean` (~70 lines) | k = 7 hand example, k = 11 closing identity, a planted wrong identity, a k = 2 colouring of [1, 5] with no monochromatic solution | 0 |
| `OddUpper.lean` (~820 lines) | the whole proof of Theorem 1, every part of REPORT §2 | 0 |

Not edited: `Basic.lean`, `Verify.lean`, the root file. One-line changes they need:
- root `ReciprocalRadoOddPrimePowerBounds.lean`: add `public import ReciprocalRadoOddPrimePowerBounds.Spec`,
  `public import ReciprocalRadoOddPrimePowerBounds.Sanity`, `public import ReciprocalRadoOddPrimePowerBounds.OddUpper`.
- `Verify.lean`: add `public import ReciprocalRadoOddPrimePowerBounds.OddUpper` and replace the placeholder by
  `#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.mainStatement`.

Helper files in this folder: `compile.sh` (slot build script, snapshots the compiled sources into `<tag>/`),
`idcheck.py` (exact Fraction check of every identity instance used in OddUpper.lean, s = 0..59, q, r = 1..39;
ran directly, under 1 s: `bad 0`, exit 0).

## The frozen statement (Spec.lean, verbatim)

```lean
def IsSolution (k N y : ℕ) (x : Fin k → ℕ) : Prop :=
  (1 ≤ y ∧ y ≤ N) ∧ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧
    (1 : ℚ) / y = ∑ i, (1 : ℚ) / x i

def HasMonoSolution (k N : ℕ) (c : ℕ → Bool) : Prop :=
  ∃ (y : ℕ) (x : Fin k → ℕ), IsSolution k N y x ∧ ∀ i, c (x i) = c y

def Forces (k N : ℕ) : Prop :=
  ∀ c : ℕ → Bool, HasMonoSolution k N c

def MainStatement : Prop :=
  ∀ k : ℕ, Odd k → 7 ≤ k → Forces k (3 * k ^ 2 + 3 * k)

def F2Statement : Prop :=
  ∀ k : ℕ, Odd k → 7 ≤ k → ∀ n : ℕ, 3 * k ^ 2 + 3 * k ≤ n → Forces k n

theorem Forces.mono {k N M : ℕ} (h : Forces k N) (hNM : N ≤ M) : Forces k M
theorem f2Statement_of_mainStatement (h : MainStatement) : F2Statement
```

Main theorem, in OddUpper.lean (namespace `ReciprocalRadoOddPrimePowerBounds.OddUpper`):
`theorem odd_upper (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) : Forces k (3 * k ^ 2 + 3 * k)`,
`theorem mainStatement : MainStatement := odd_upper`,
`theorem f2Statement : F2Statement`.

Faithfulness: a colouring is `ℕ → Bool`; only values on [1, N] enter, so this is "every 2-colouring of
[1, N]". The x_i need not be distinct; y is coloured too; the equation is in ℚ; every number must be >= 1,
so a zero denominator can never make an identity vacuous.

## How the proof is organised (OddUpper.lean)

Odd k >= 7 is written k = 2s + 7 (the brief's t is s + 3), so every multiplicity and label is a polynomial
in s with no natural subtraction. The one label with a real division, 3(k+1)(k+3)/8, is `3 * half45 s` with
`half45 s = (s+4)(s+5)/2` (lemmas `two_mul_half45`, `cast_half45`, `one_le_half45`).

- Glue: `hasMono_of_pairs` (key lemma): a list of (multiplicity, denominator) pairs with multiplicities
  summing to k, all numbers in [1, N], ∑ m/d = 1/y in ℚ, all of one colour, gives `HasMonoSolution`
  (built from `expand`, `length_expand`, `sum_expand`, `hasMono_of_list`; multiplicity 0 allowed).
- Forcing: `nae2`, `nae4` (an identity is not monochromatic), `e0` (E0: c(ka) ≠ c(a)), and the Boolean
  steps `bool_tgt`, `bool_left`, `bool_right`, `bool_close`, `bool_ne`, `bool_ne'`.
- Identities over ℚ: D1–D36 (`Id2`, or `Id1` for the E0 rows D11, D12, D16, D34, D36), B1–B4, N1, N2a, N2b,
  N2c, N3, C′ (`Cprime`, with b, d, e given by their defining equations). Proofs: clear denominators
  (`div_add_div`, `div_eq_div_iff`, positivity) and `ring`; `field_simp` for the ones with a free q or r.
- Chains 1, 2, 3 (`chain1`, `chain2`, `chain3`): step by step as in §2.1 (Chain 2 skips steps 3 and 5,
  Chain 3 skips step 32, as the REPORT says they are not needed).
- Lemma B (`lemmaB`), the dyadic ladder (`ladder`, induction on j), Lemma N (`lemmaN`, three cases of s mod 3).
- Lemma T1 in existence form (`exists_level`): for n >= 8 there is q in S = {2^j} ∪ {3·2^j} with
  4q <= n < 6q; with n = k + 1 this gives 4q <= k + 1 and, since 6q is even and k + 2 odd, k + 3 <= 6q.
- Propositions B′ and C′ (`close_at`, `not_all_equal`) and Theorem 1 (`odd_upper`: 8-way case split on
  c 2, c 3, c 4).

## Compile results (all through the slot queue, `-n 10`)

| Run | Source | Result |
|---|---|---|
| spec | `lake build …Spec` | **exit=0** (`spec.exit`), 883 s, no warnings |
| r1 | `lake build …Sanity …OddUpper`, source snapshot `OddUpper.r1.lean` | **exit=1** (`r1.exit`, `r1.log`): Sanity built with no warnings (786 s); OddUpper had 3 errors, below |
| r2 | `compile.sh r2` | started 12:11Z on the same (pre-fix) source; stopped 12:3xZ by TERM to its process group 78210 (`r2.killed`) since it could only repeat r1 |
| r3 | `compile.sh r3` on the fixed source | queued 12:36Z, detached with nohup, #26 in the queue; result will land in `r3.exit`, `r3.log`, source snapshot in `r3/` |

The queue was the bottleneck: the Spec job waited 10:14Z to about 11:43Z (8 of 8 slots busy, 25 waiters,
load 140 to 220); r1 ran 11:58Z to 12:30Z. No compile ran outside the slot queue.

**r1 errors in OddUpper.lean, and the fixes now in the file (not yet compiled):**

1. `hasMono_of_list` (line 73), type mismatch. In `(L.map fun d => (1 : ℚ) / d)` Lean inferred `d : ℚ` and
   coerced the list `L : List ℕ` to `List ℚ`, so the hypothesis did not match `Fin.sum_univ_fun_getElem`.
   Fix: binder annotated as `fun d : ℕ => (1 : ℚ) / (d : ℚ)` in `hasMono_of_list` and `sum_expand`
   (the four "unused simp argument" warnings at lines 51 to 52 came from the same coercion).
2. `chain3` (lines 392 and 467): `(deterministic) timeout`, maximum heartbeats 200000. The budget is per
   declaration; it ran out at step 20 of 33. Fix: `set_option maxHeartbeats 2000000 in` before `chain3`.
3. `odd_upper` (line 793): `(kernel) unknown constant …chain3`, a consequence of 2.

Everything else in OddUpper.lean elaborated without error in r1: the glue and forcing lemmas, `e0`, the
Boolean steps, `half45` lemmas, all of D1 to D36, `chain1`, `chain2`, B1 to B4, N1 to N3, `Cprime`,
`lemmaB`, `ladder`, `lemmaN`, `exists_level`, `close_at`, `not_all_equal`, `mainStatement`, `f2Statement`.
So after the two fixes, the only open question is whether r3 confirms them (the binder fix may need the
`sum_expand` simp set adjusted if `List.map_replicate` now fires in a different shape).

CONFIRMED: Spec.lean and Sanity.lean compile (exit 0, no warnings, no sorry).
NOT YET CONFIRMED: OddUpper.lean as a whole (r1 exit 1, fixes pending r3). The axiom check
(`#print axioms …OddUpper.mainStatement`, target {propext, Classical.choice, Quot.sound}) has not been run.

## Sorries left

0 in all three source files (`grep -c sorry`: 0, 0, 0). No `native_decide`, no new axioms. Nothing in the
proof is left as a hole; what remains is the r3 compile of two small fixes.

## Where the written proof did not translate

No step of REPORT §2 failed to translate. Points worth recording:

1. Lemma T1 is used only through its consequences (k + 3 <= 6q, 4q <= k + 1, q ∈ S). The formal proof does not
   define q* as a maximum; `exists_level` gives such a q by halving (n ≥ 16 → n/2, doubling q). This also
   gives a simpler proof than §2.2's ratio argument: 4q <= k + 1 < 6q directly, then parity.
2. The bound 12q(k−1) <= 3k² is derived from 4q <= k + 1 (12q(k−1) <= 3(k+1)(k−1) < 3k²), so the formal proof
   never uses the definition of q* through 12q(k−1) <= 3k².
3. Proposition B′'s ladder for q* = 3r takes c(12r) = c(6·2r) from Lemma B at 2r = 2^(j+1); this needs
   12·2r(k−1) <= N, which holds since 8q(k−1) <= 12q(k−1). Same as the REPORT, stated explicitly here.
4. Coinciding labels at small k (REPORT §2.0) need no special treatment in Lean: every forcing step is an
   implication about the colour function, valid whether or not two labels are equal.
5. Every identity instance with its multiplicity sum and labels was checked exactly by `idcheck.py`
   (s = 0..59), independent of Lean.
