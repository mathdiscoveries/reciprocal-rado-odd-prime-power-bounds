/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReciprocalRadoOddPrimePowerBounds.Defs

/-!
# Theorem 1: f_2(k) ≤ 3k² + 3k for every odd k ≥ 7 (proof)

Follows Section 3 of the companion Draft 3 paper. Write odd `k ≥ 7` as
`k = 2s + 7` (so `t = s + 3` for `k = 2t + 1`). In D1–D36 this gives
subtraction-free expressions for the multiplicities and labels, including
`k - 1 = 2s + 6`, `k - 2 = 2s + 5`, `k - 3 = 2s + 4`,
`k - 4 = 2s + 3`, `(k ± 1)/2 = s + 4, s + 3`, `(k ± 3)/2 = s + 5, s + 2`.
The one label with a genuine division, `3(k+1)(k+3)/8`, is `3 * half45 s`
with `half45 s = (s+4)(s+5)/2`.

Layout:
* glue: a solution from a list of (multiplicity, denominator) pairs;
* forcing: an identity with all numbers of one colour is a monochromatic
  solution, so a colouring without one obeys Boolean "not all equal" rules;
* identities D1–D36, B1–B4, N1–N3, C′ over `ℚ`;
* Chains 1–3 (Proposition A′), Lemma B and the ladder, Lemma N, Lemma T1,
  Propositions B′ and C′, Theorem 1.

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ReciprocalRadoOddPrimePowerBounds.OddUpper

open ReciprocalRadoOddPrimePowerBounds

/-! ## Glue: a solution from (multiplicity, denominator) pairs -/

/-- The list of denominators, each repeated by its multiplicity. -/
def expand (l : List (ℕ × ℕ)) : List ℕ :=
  l.flatMap fun p => List.replicate p.1 p.2

theorem length_expand (l : List (ℕ × ℕ)) :
    (expand l).length = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => simp_all [expand]

theorem sum_expand (l : List (ℕ × ℕ)) :
    ((expand l).map fun d : ℕ => (1 : ℚ) / (d : ℚ)).sum =
      (l.map fun p => (p.1 : ℚ) / p.2).sum := by
  induction l with
  | nil => simp [expand]
  | cons p l ih =>
    simp only [expand, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem mem_expand {l : List (ℕ × ℕ)} {d : ℕ} (h : d ∈ expand l) :
    ∃ p ∈ l, p.2 = d := by
  simp only [expand, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨p, hp, -, rfl⟩ := h
  exact ⟨p, hp, rfl⟩

/-- A list of `k` denominators in `[1, N]` whose reciprocals add up to `1/y`,
all of the colour of `y`, is a monochromatic solution. -/
theorem hasMono_of_list {k N y : ℕ} {c : ℕ → Bool} (L : List ℕ)
    (hL : L.length = k) (hy : 1 ≤ y ∧ y ≤ N) (hx : ∀ d ∈ L, 1 ≤ d ∧ d ≤ N)
    (heq : (1 : ℚ) / y = (L.map fun d : ℕ => (1 : ℚ) / (d : ℚ)).sum)
    (hc : ∀ d ∈ L, c d = c y) : HasMonoSolution k N c := by
  subst hL
  refine ⟨y, fun i => L[i.1], ⟨hy, fun i => hx _ (by simp), ?_⟩,
    fun i => hc _ (by simp)⟩
  rw [heq]
  exact (Fin.sum_univ_fun_getElem L (fun d : ℕ => (1 : ℚ) / d)).symm

/-- **Key glue.** An identity `1/y = m₁/d₁ + … + m_r/d_r` with
`m₁ + … + m_r = k`, all numbers in `[1, N]` and all of one colour, gives a
monochromatic solution (terms of multiplicity `0` are allowed). -/
theorem hasMono_of_pairs {k N y : ℕ} {c : ℕ → Bool} (l : List (ℕ × ℕ))
    (hk : (l.map Prod.fst).sum = k) (hy : 1 ≤ y ∧ y ≤ N)
    (hl : ∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ N)
    (heq : (1 : ℚ) / y = (l.map fun p => (p.1 : ℚ) / p.2).sum)
    (hc : ∀ p ∈ l, c p.2 = c y) : HasMonoSolution k N c := by
  refine hasMono_of_list (expand l) ((length_expand l).trans hk) hy ?_
    (heq.trans (sum_expand l).symm) ?_
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_expand hd
    exact hl p hp
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_expand hd
    exact hc p hp

/-! ## Identities as propositions -/

/-- `1/y = m/d` over `ℚ`. -/
def Id1 (y m d : ℕ) : Prop := (1 : ℚ) / y = m / d

/-- `1/y = m₁/d₁ + m₂/d₂` over `ℚ`. -/
def Id2 (y m₁ d₁ m₂ d₂ : ℕ) : Prop := (1 : ℚ) / y = m₁ / d₁ + m₂ / d₂

/-- `1/y = m₁/d₁ + m₂/d₂ + m₃/d₃ + m₄/d₄` over `ℚ`. -/
def Id4 (y m₁ d₁ m₂ d₂ m₃ d₃ m₄ d₄ : ℕ) : Prop :=
  (1 : ℚ) / y = m₁ / d₁ + (m₂ / d₂ + (m₃ / d₃ + m₄ / d₄))

/-! ## Forcing -/

section Forcing

variable {k N : ℕ} {c : ℕ → Bool}

theorem nae2 (hc : ¬ HasMonoSolution k N c) {y m₁ d₁ m₂ d₂ : ℕ}
    (hk : m₁ + m₂ = k) (hy : 1 ≤ y ∧ y ≤ N) (h₁ : 1 ≤ d₁ ∧ d₁ ≤ N)
    (h₂ : 1 ≤ d₂ ∧ d₂ ≤ N) (h : Id2 y m₁ d₁ m₂ d₂) :
    ¬ (c d₁ = c y ∧ c d₂ = c y) := by
  rintro ⟨e₁, e₂⟩
  refine hc (hasMono_of_pairs [(m₁, d₁), (m₂, d₂)] ?_ hy ?_ ?_ ?_)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact hk
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [h₁, h₂]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact h
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [e₁, e₂]

theorem nae4 (hc : ¬ HasMonoSolution k N c) {y m₁ d₁ m₂ d₂ m₃ d₃ m₄ d₄ : ℕ}
    (hk : m₁ + (m₂ + (m₃ + m₄)) = k) (hy : 1 ≤ y ∧ y ≤ N)
    (h₁ : 1 ≤ d₁ ∧ d₁ ≤ N) (h₂ : 1 ≤ d₂ ∧ d₂ ≤ N) (h₃ : 1 ≤ d₃ ∧ d₃ ≤ N)
    (h₄ : 1 ≤ d₄ ∧ d₄ ≤ N) (h : Id4 y m₁ d₁ m₂ d₂ m₃ d₃ m₄ d₄) :
    ¬ (c d₁ = c y ∧ c d₂ = c y ∧ c d₃ = c y ∧ c d₄ = c y) := by
  rintro ⟨e₁, e₂, e₃, e₄⟩
  refine hc (hasMono_of_pairs [(m₁, d₁), (m₂, d₂), (m₃, d₃), (m₄, d₄)] ?_ hy
    ?_ ?_ ?_)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact hk
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [h₁, h₂, h₃, h₄]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact h
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [e₁, e₂, e₃, e₄]

/-- E0(a): `1/a = k/(ka)`, so `a` and `ka` differ in colour. -/
theorem e0 (hc : ¬ HasMonoSolution k N c) {a d : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hd : d = a * k) (hdN : d ≤ N) : c d ≠ c a := by
  subst hd
  intro h
  have haN : a ≤ N := le_trans (Nat.le_mul_of_pos_right a hk) hdN
  refine hc (hasMono_of_pairs [(k, a * k)] ?_ ⟨ha, haN⟩ ?_ ?_ ?_)
  · simp
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨le_trans ha (Nat.le_mul_of_pos_right a hk), hdN⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    show (1 : ℚ) / (a : ℚ) = (k : ℚ) / ((a * k : ℕ) : ℚ)
    rw [Nat.cast_mul, div_eq_div_iff ha' (mul_ne_zero ha' hk')]
    ring
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact h

end Forcing

/-! ## Boolean forcing steps -/

theorem bool_tgt {a b y x : Bool} (h : ¬ (a = y ∧ b = y)) (ha : a = x)
    (hb : b = x) : y = !x := by
  cases a <;> cases b <;> cases y <;> cases x <;> simp_all

theorem bool_left {a b y x : Bool} (h : ¬ (a = y ∧ b = y)) (hy : y = x)
    (hb : b = x) : a = !x := by
  cases a <;> cases b <;> cases y <;> cases x <;> simp_all

theorem bool_right {a b y x : Bool} (h : ¬ (a = y ∧ b = y)) (hy : y = x)
    (ha : a = x) : b = !x := by
  cases a <;> cases b <;> cases y <;> cases x <;> simp_all

theorem bool_close {a b y x : Bool} (h : ¬ (a = y ∧ b = y)) (ha : a = x)
    (hb : b = x) (hy : y = x) : False := by
  cases a <;> cases b <;> cases y <;> cases x <;> simp_all

/-- One-term forcing: `a ≠ y` and `y = x` give `a = !x`. -/
theorem bool_ne {a y x : Bool} (h : a ≠ y) (hy : y = x) : a = !x := by
  cases a <;> cases y <;> cases x <;> simp_all

/-- One-term forcing the other way: `a ≠ y` and `a = x` give `y = !x`. -/
theorem bool_ne' {a y x : Bool} (h : a ≠ y) (ha : a = x) : y = !x := by
  cases a <;> cases y <;> cases x <;> simp_all

/-! ## The label `3(k+1)(k+3)/8` -/

/-- `(s+4)(s+5)/2`; with `k = 2s+7`, `3 * half45 s = 3(k+1)(k+3)/8` and
`(2s+8)(s+5) = (k+1)(k+3)/2`. -/
def half45 (s : ℕ) : ℕ := (s + 4) * (s + 5) / 2

theorem two_mul_half45 (s : ℕ) : 2 * half45 s = (s + 4) * (s + 5) := by
  unfold half45
  rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show (t + t + 4) * (t + t + 5) = 2 * ((t + 2) * (2 * t + 5)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  · rw [show (2 * t + 1 + 4) * (2 * t + 1 + 5) = 2 * ((2 * t + 5) * (t + 3))
      by ring, Nat.mul_div_cancel_left _ two_pos]

theorem cast_half45 (s : ℕ) :
    (half45 s : ℚ) = ((s : ℚ) + 4) * ((s : ℚ) + 5) / 2 := by
  have h : (2 : ℚ) * half45 s = ((s : ℚ) + 4) * ((s : ℚ) + 5) := by
    exact_mod_cast two_mul_half45 s
  rw [eq_div_iff (two_ne_zero)]
  linear_combination h

theorem one_le_half45 (s : ℕ) : 1 ≤ half45 s := by
  have := two_mul_half45 s
  nlinarith

/-! ## Identities D1–D36 (`k = 2s + 7`)

D11, D12, D16, D34 and D36 are instances of E0 (`1/a = k/(ka)`), stated with
`Id1`; the rest are two-term identities. -/

/-- Proves `Id2 y m₁ d₁ m₂ d₂` from the cleared-denominator natural identity. -/
theorem id2_of_nat {y m₁ d₁ m₂ d₂ : ℕ} (hy : 0 < y) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (h : d₁ * d₂ = y * (m₁ * d₂ + m₂ * d₁)) : Id2 y m₁ d₁ m₂ d₂ := by
  unfold Id2
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have h₁' : (d₁ : ℚ) ≠ 0 := by positivity
  have h₂' : (d₂ : ℚ) ≠ 0 := by positivity
  rw [div_add_div _ _ h₁' h₂', div_eq_div_iff hy' (mul_ne_zero h₁' h₂')]
  have hq : (d₁ : ℚ) * d₂ = y * (m₁ * d₂ + m₂ * d₁) := by exact_mod_cast h
  linarith

section Identities

variable (s : ℕ)

theorem D1 : Id2 (2*s+7) 3 (3*(2*s+7)*(2*s+8)) (2*s+4) ((2*s+4)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D2 : Id2 (2*(2*s+7)) (s+3) (3*(2*s+7)*(s+3)) (s+4) (3*(2*s+7)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D3 : Id2 (3*(2*s+7)) 2 (2*(2*s+7)*(2*s+8)) (2*s+5) (3*(2*s+7)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D4 : Id2 (3*(s+4)) (s+2) (3*(2*s+7)*(2*s+8)) (s+5) ((2*s+7)*(2*s+10)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D5 : Id2 6 (s+2) (3*(2*s+5)) (s+5) (3*(2*s+5)*(2*s+10)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D6 : Id2 (3*(2*s+7)) 2 (2*(2*s+7)*(2*s+10)) (2*s+5) (3*(2*s+5)*(2*s+10)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D7 : Id2 (2*s+8) 1 (3*(s+4)) (2*s+6) (3*(2*s+6)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D8 : Id2 (3*(2*s+5)) 1 ((2*s+5)*(2*s+8)) (2*s+6) (3*(2*s+6)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D9 : Id2 (2*s+10) 1 (2*(2*s+8)) (2*s+6) (2*(2*s+8)*(2*s+10)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D10 : Id2 (2*(2*s+10)) 1 ((2*s+8)*(2*s+10)) (2*s+6) (2*(2*s+8)*(2*s+10)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D11 : Id1 (2*(2*s+10)) (2*s+7) (2*(2*s+7)*(2*s+10)) := by
  unfold Id1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring
theorem D12 : Id1 (2*(2*s+8)) (2*s+7) (2*(2*s+7)*(2*s+8)) := by
  unfold Id1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring
theorem D13 : Id2 4 (s+3) (2*(2*s+7)) (s+4) (2*(2*s+7)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D14 : Id2 (2*s+7) 1 (3*(2*s+7)) (2*s+6) (3*(2*s+7)*(s+3)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D15 : Id2 (s+5) 1 (2*s+8) (2*s+6) ((2*s+8)*(2*s+10)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D16 : Id1 (2*s+10) (2*s+7) ((2*s+7)*(2*s+10)) := by
  unfold Id1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring
theorem D17 : Id2 4 (s+3) (2*(2*s+8)) (s+4) ((2*s+8)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D18 : Id2 (2*s+8) 3 (3*(s+4)*(s+4)) (2*s+4) ((2*s+8)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D19 : Id2 (s+4) 2 (2*(2*s+8)) (2*s+5) ((2*s+5)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D20 : Id2 (s+4) 3 (3*(2*s+8)) (2*s+4) ((2*s+4)*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D21 : Id2 3 (s+3) (3*(s+4)) (s+4) (3*(s+4)*(s+4)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D22 : Id2 4 (s+2) (2*(2*s+8)) (s+5) ((2*s+8)*(s+5)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D23 : Id2 (s+5) 3 (3 * half45 s) (2*s+4) ((2*s+8)*(s+5)) := by
  unfold Id2
  push_cast
  rw [cast_half45]
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring
theorem D24 : Id2 3 (s+2) (3*(s+4)) (s+5) (3 * half45 s) := by
  unfold Id2
  push_cast
  rw [cast_half45]
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring
theorem D25 : Id2 4 (s+3) (3*(2*s+6)) (s+4) (6*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D26 : Id2 6 (s+3) (6*(2*s+6)) (s+4) (6*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D27 : Id2 2 1 3 (2*s+6) (6*(2*s+6)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D28 : Id2 4 (2*s+4) (4*(2*s+6)) 3 (6*(2*s+6)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D29 : Id2 4 (s+2) (3*(2*s+6)) (s+5) (6*(2*s+6)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D30 : Id2 2 1 4 (2*s+6) (4*(2*s+6)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D31 : Id2 3 4 (4*(2*s+6)) (2*s+3) (3*(2*s+6)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D32 : Id2 2 (s+2) (3*(2*s+8)) (s+5) (3*(s+4)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D33 : Id2 3 2 (2*(2*s+8)) (2*s+5) (3*(2*s+8)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D34 : Id1 3 (2*s+7) (3*(2*s+7)) := by
  unfold Id1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring
theorem D35 : Id2 2 1 6 (2*s+6) (3*(2*s+6)) := by
  exact id2_of_nat (by positivity) (by positivity) (by positivity) (by ring)
theorem D36 : Id1 2 (2*s+7) (2*(2*s+7)) := by
  unfold Id1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

end Identities

/-! ## Proposition A′: Chains 1–3 -/

section Chains

variable {s N : ℕ} {c : ℕ → Bool}

/-- **Chain 1** (`c 2 = c 3 = X`, `c 4 = X′`), numbers `≤ 6(k+1)`. -/
theorem chain1 (hc : ¬ HasMonoSolution (2*s+7) N c) (hN : 6*(2*s+8) ≤ N)
    (X : Bool) (h2 : c 2 = X) (h3 : c 3 = X) (h4 : c 4 = !X) : False := by
  have r27 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D27 s)
  have s1 : c (6*(2*s+6)) = !X := bool_right r27 h2 h3
  have r28 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D28 s)
  have s2 : c (4*(2*s+6)) = X := by simpa using bool_left r28 h4 s1
  have r29 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D29 s)
  have s3 : c (3*(2*s+6)) = X := by simpa using bool_left r29 h4 s1
  have r31 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D31 s)
  exact bool_close r31 s2 s3 h3

/-- **Chain 2** (`c 2 = c 4 = X`, `c 3 = X′`), numbers `≤ 6(k+1)`. -/
theorem chain2 (hc : ¬ HasMonoSolution (2*s+7) N c) (hN : 6*(2*s+8) ≤ N)
    (X : Bool) (h2 : c 2 = X) (h3 : c 3 = !X) (h4 : c 4 = X) : False := by
  have r30 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D30 s)
  have t1 : c (4*(2*s+6)) = !X := bool_right r30 h2 h4
  have r31 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D31 s)
  have t2 : c (3*(2*s+6)) = X := by simpa using bool_right r31 h3 t1
  have r35 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D35 s)
  have t3 : c 6 = !X := bool_left r35 h2 t2
  have r25 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D25 s)
  have t4 : c (6*(2*s+8)) = !X := bool_right r25 h4 t2
  have r26 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D26 s)
  have t5 : c (6*(2*s+6)) = X := by simpa using bool_left r26 t3 t4
  have r29 := nae2 hc (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (D29 s)
  exact bool_close r29 t2 t5 h4

set_option maxHeartbeats 2000000 in
/-- **Chain 3** (`c 3 = c 4 = X`, `c 2 = X′`), on `[1, 3k(k+1)]`. The 32 steps
need about twice the default heartbeat budget (r1 ran out at step 20). -/
theorem chain3 (hc : ¬ HasMonoSolution (2*s+7) N c)
    (hN : 3*(2*s+7)*(2*s+8) ≤ N)
    (X : Bool) (h2 : c 2 = !X) (h3 : c 3 = X) (h4 : c 4 = X) : False := by
  have hw1 := one_le_half45 s
  have hw2 := two_mul_half45 s
  have hss := Nat.zero_le (s * s)
  have hk : 1 ≤ 2*s+7 := by omega
  -- 1. D34
  have u1 : c (3*(2*s+7)) = !X :=
    bool_ne (e0 hc hk (by norm_num) rfl (by nlinarith)) h3
  -- 2. D36
  have u2 : c (2*(2*s+7)) = X := by
    simpa using bool_ne (e0 hc hk (by norm_num) rfl (by nlinarith)) h2
  -- 3. D13
  have u3 : c (2*(2*s+7)*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D13 s)) h4 u2
  -- 4. D3
  have u4 : c (3*(2*s+7)*(2*s+8)) = X := by
    simpa using
      bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D3 s)) u1 u3
  -- 5. D12
  have u5 : c (2*(2*s+8)) = X := by
    simpa using bool_ne' (e0 hc (a := 2*(2*s+8)) (d := 2*(2*s+7)*(2*s+8)) hk
      (by omega) (by ring) (by nlinarith)) u3
  -- 6. D17
  have u6 : c ((2*s+8)*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D17 s)) h4 u5
  -- 7. D22
  have u7 : c ((2*s+8)*(s+5)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D22 s)) h4 u5
  -- 8. D33
  have u8 : c (3*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D33 s)) h3 u5
  -- 9. D2
  have u9 : c (3*(2*s+7)*(s+3)) = !X :=
    bool_left (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D2 s)) u2 u4
  -- 10. D14
  have u10 : c (2*s+7) = X := by
    simpa using
      bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D14 s)) u1 u9
  -- 11. D32
  have u11 : c (3*(s+4)) = X := by
    simpa using
      bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D32 s)) h2 u8
  -- 12. D1
  have u12 : c ((2*s+4)*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D1 s)) u10 u4
  -- 13. D4
  have u13 : c ((2*s+7)*(2*s+10)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D4 s)) u11 u4
  -- 14. D16
  have u14 : c (2*s+10) = X := by
    simpa using bool_ne' (e0 hc (a := 2*s+10) (d := (2*s+7)*(2*s+10)) hk
      (by omega) (by ring) (by nlinarith)) u13
  -- 15. D20
  have u15 : c (s+4) = X := by
    simpa using
      bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D20 s)) u8 u12
  -- 16. D21
  have u16 : c (3*(s+4)*(s+4)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D21 s)) h3 u11
  -- 17. D24
  have u17 : c (3 * half45 s) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨by omega, by nlinarith⟩ (D24 s)) h3 u11
  -- 18. D9
  have u18 : c (2*(2*s+8)*(2*s+10)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D9 s)) u14 u5
  -- 19. D18
  have u19 : c (2*s+8) = X := by
    simpa using
      bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D18 s)) u16 u6
  -- 20. D19
  have u20 : c ((2*s+5)*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D19 s)) u15 u5
  -- 21. D23
  have u21 : c (s+5) = X := by
    simpa using
      bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨by omega, by nlinarith⟩
        ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D23 s)) u17 u7
  -- 22. D7
  have u22 : c (3*(2*s+6)*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D7 s)) u19 u11
  -- 23. D8
  have u23 : c (3*(2*s+5)) = X := by
    simpa using
      bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D8 s)) u20 u22
  -- 24. D15
  have u24 : c ((2*s+8)*(2*s+10)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D15 s)) u21 u19
  -- 25. D10
  have u25 : c (2*(2*s+10)) = X := by
    simpa using
      bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D10 s)) u24 u18
  -- 26. D11
  have u26 : c (2*(2*s+7)*(2*s+10)) = !X :=
    bool_ne (e0 hc (a := 2*(2*s+10)) (d := 2*(2*s+7)*(2*s+10)) hk
      (by omega) (by ring) (by nlinarith)) u25
  -- 27. D6
  have u27 : c (3*(2*s+5)*(2*s+10)) = X := by
    simpa using
      bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D6 s)) u1 u26
  -- 28. D5
  have u28 : c 6 = !X :=
    bool_tgt (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D5 s)) u23 u27
  -- 29. D35
  have u29 : c (3*(2*s+6)) = X := by
    simpa using
      bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D35 s)) h2 u28
  -- 30. D25
  have u30 : c (6*(2*s+8)) = !X :=
    bool_right (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D25 s)) h4 u29
  -- 31. D26
  have u31 : c (6*(2*s+6)) = X := by
    simpa using
      bool_left (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D26 s)) u28 u30
  -- 32. D29 closes
  exact bool_close (nae2 hc (by omega) ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D29 s))
    u29 u31 h4

end Chains

/-! ## Part B′: Lemma B, the dyadic ladder and Lemma N -/

section PartB

variable (s q r u : ℕ)

theorem B1 (hq : 0 < q) : Id2 (2*q) 1 (3*q) (2*s+6) (6*q*(2*s+6)) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h6 : (2 * (s : ℚ) + 6) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

theorem B2 (hq : 0 < q) : Id2 (3*q) 1 (4*q) (2*s+6) (12*q*(2*s+6)) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h6 : (2 * (s : ℚ) + 6) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

theorem B3 (hq : 0 < q) :
    Id2 (6*q) 2 (12*q*(2*s+6)) (2*s+5) (6*q*(2*s+6)) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h6 : (2 * (s : ℚ) + 6) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

theorem B4 (hq : 0 < q) :
    Id2 (8*q) (s+2) (6*q*(2*s+6)) (s+5) (12*q*(2*s+6)) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h6 : (2 * (s : ℚ) + 6) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

/-- N1 (`k ≡ 1 mod 3`, `s = 3u`). -/
theorem N1 (hr : 0 < r) (hs : s = 3*u) :
    Id2 (9*r) (2*u+1) (6*r*(2*s+6)) (4*u+6) (12*r*(2*s+6)) := by
  subst hs
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have h6 : (2 * (3 * (u : ℚ)) + 6) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

/-- N2a (`k ≡ 2 mod 3`). -/
theorem N2a (hr : 0 < r) : Id2 (2*r) 2 (6*r) (2*s+5) (6*r*(2*s+5)) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have h5 : (2 * (s : ℚ) + 5) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

/-- N2b (`k ≡ 2 mod 3`). -/
theorem N2b (hr : 0 < r) : Id2 (3*r) 2 (8*r) (2*s+5) (12*r*(2*s+5)) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have h5 : (2 * (s : ℚ) + 5) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

/-- N2c (`k ≡ 2 mod 3`, `s = 3u + 2`). -/
theorem N2c (hr : 0 < r) (hs : s = 3*u+2) :
    Id2 (9*r) (2*u+1) (6*r*(2*s+5)) (4*u+10) (12*r*(2*s+5)) := by
  subst hs
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have h5 : (2 * (3 * (u : ℚ) + 2) + 5) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

/-- N3 (`k ≡ 0 mod 3`, `s = 3u + 1`). -/
theorem N3 (hr : 0 < r) (hs : s = 3*u+1) :
    Id2 (9*r) (2*u+3) (6*r*(2*s+7)) (4*u+6) (12*r*(2*s+7)) := by
  subst hs
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have h7 : (2 * (3 * (u : ℚ) + 1) + 7) ≠ 0 := by positivity
  unfold Id2; push_cast; field_simp; try ring

/-- C′ with `b = 3q - (k+3)/2`, `d = 2k - 6q`, `e = 3q - (k+1)/2`, given by
their defining equations. -/
theorem Cprime (hq : 0 < q) {b d e : ℕ} (hb : b + (s + 5) = 3*q)
    (hd : d + 6*q = 2*(2*s+7)) (he : e + (s + 4) = 3*q) :
    Id4 (2*(2*s+7)) 2 (8*q*(2*s+7)) b (6*q*(2*s+7)) d (12*q*(2*s+6))
      e (6*q*(2*s+6)) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h6 : (2 * (s : ℚ) + 6) ≠ 0 := by positivity
  have h7 : (2 * (s : ℚ) + 7) ≠ 0 := by positivity
  have hb' : (b : ℚ) = 3*q - s - 5 := by
    have : (b : ℚ) + (s + 5) = 3*q := by exact_mod_cast hb
    linarith
  have hd' : (d : ℚ) = 2*(2*s+7) - 6*q := by
    have : (d : ℚ) + 6*q = 2*(2*s+7) := by exact_mod_cast hd
    linarith
  have he' : (e : ℚ) = 3*q - s - 4 := by
    have : (e : ℚ) + (s + 4) = 3*q := by exact_mod_cast he
    linarith
  unfold Id4; push_cast
  rw [hb', hd', he']
  field_simp
  try ring

end PartB

section Ladder

variable {s N : ℕ} {c : ℕ → Bool}

/-- **Lemma B** (ladder step). -/
theorem lemmaB (hc : ¬ HasMonoSolution (2*s+7) N c) {q : ℕ} (hq : 0 < q)
    (hN : 12*q*(2*s+6) ≤ N) {X : Bool} (h2 : c (2*q) = X) (h3 : c (3*q) = X)
    (h4 : c (4*q) = X) :
    c (6*q*(2*s+6)) = !X ∧ c (12*q*(2*s+6)) = !X ∧ c (6*q) = X ∧
      c (8*q) = X := by
  have hqs := Nat.zero_le (q * s)
  have b1 : c (6*q*(2*s+6)) = !X :=
    bool_right (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (B1 s q hq))
      h2 h3
  have b2 : c (12*q*(2*s+6)) = !X :=
    bool_right (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (B2 s q hq))
      h3 h4
  have b3 : c (6*q) = X := by
    simpa using bool_tgt (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (B3 s q hq))
      b2 b1
  have b4 : c (8*q) = X := by
    simpa using bool_tgt (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (B4 s q hq))
      b1 b2
  exact ⟨b1, b2, b3, b4⟩

/-- For `k = 2s + 7`, the dyadic ladder starts from an avoiding 2-colouring of
`[1, N]` with `c(2) = c(3) = c(4) = X`. It gives `c(2q) = c(3q) = c(4q) = X`
at every power of two `q = 2^j` with `12q(k-1) ≤ N`. -/
theorem ladder (hc : ¬ HasMonoSolution (2*s+7) N c) {X : Bool}
    (h2 : c 2 = X) (h3 : c 3 = X) (h4 : c 4 = X) :
    ∀ j : ℕ, 12*2^j*(2*s+6) ≤ N →
      c (2*2^j) = X ∧ c (3*2^j) = X ∧ c (4*2^j) = X := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, mul_one]
    exact ⟨h2, h3, h4⟩
  | succ j ih =>
    intro hN
    have hN' : 12*2^j*(2*s+6) ≤ N := by
      refine le_trans ?_ hN
      rw [pow_succ]
      nlinarith [Nat.zero_le (2^j * (2*s+6))]
    obtain ⟨a2, a3, a4⟩ := ih hN'
    obtain ⟨-, -, a6, a8⟩ := lemmaB hc (by positivity) hN' a2 a3 a4
    refine ⟨?_, ?_, ?_⟩
    · rw [show 2*2^(j+1) = 4*2^j by ring]; exact a4
    · rw [show 3*2^(j+1) = 6*2^j by ring]; exact a6
    · rw [show 4*2^(j+1) = 8*2^j by ring]; exact a8

/-- **Lemma N** (the number `9r`), by the class of `k` modulo 3. -/
theorem lemmaN (hc : ¬ HasMonoSolution (2*s+7) N c) {r : ℕ} (hr : 0 < r)
    (hN : 12*r*(2*s+7) ≤ N) {X : Bool} (h2 : c (2*r) = X) (h3 : c (3*r) = X)
    (h6 : c (6*r) = X) (h8 : c (8*r) = X) (h12 : c (12*r) = X)
    (h6k : c (6*r*(2*s+6)) = !X) (h12k : c (12*r*(2*s+6)) = !X) :
    c (9*r) = X := by
  have hk : 1 ≤ 2*s+7 := by omega
  have hrs := Nat.zero_le (r * s)
  obtain ⟨u, hu⟩ : ∃ u, s = 3*u ∨ s = 3*u+1 ∨ s = 3*u+2 := ⟨s/3, by omega⟩
  rcases hu with hu | hu | hu
  · -- k ≡ 1 (mod 3): N1
    simpa using bool_tgt (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      (N1 s r u hr hu)) h6k h12k
  · -- k ≡ 0 (mod 3): E0(6r), E0(12r), N3
    have a : c (6*r*(2*s+7)) = !X :=
      bool_ne (e0 hc hk (by omega) rfl (by nlinarith)) h6
    have b : c (12*r*(2*s+7)) = !X :=
      bool_ne (e0 hc hk (by omega) rfl (by nlinarith)) h12
    simpa using bool_tgt (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      (N3 s r u hr hu)) a b
  · -- k ≡ 2 (mod 3): N2a, N2b, N2c
    have a : c (6*r*(2*s+5)) = !X :=
      bool_right (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        (N2a s r hr)) h2 h6
    have b : c (12*r*(2*s+5)) = !X :=
      bool_right (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        (N2b s r hr)) h3 h8
    simpa using bool_tgt (nae2 hc (by omega) ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      (N2c s r u hr hu)) a b

end Ladder

/-! ## Lemma T1 (existence form) -/

/-- For every `n ≥ 8` there is `q ∈ S = {2^j} ∪ {3·2^j}` with
`4q ≤ n < 6q`. With `n = k + 1` this is Lemma T1: `4q ≤ k + 1` and, as `6q`
is even and `k + 2` odd, `k + 3 ≤ 6q`. -/
theorem exists_level :
    ∀ n : ℕ, 8 ≤ n → ∃ q j : ℕ, (q = 2^j ∨ q = 3*2^j) ∧ 4*q ≤ n ∧ n < 6*q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h12 : n < 12
    · exact ⟨2, 1, Or.inl rfl, by omega, by omega⟩
    by_cases h16 : n < 16
    · exact ⟨3, 0, Or.inr rfl, by omega, by omega⟩
    obtain ⟨q, j, hq, h1, h2⟩ := ih (n / 2) (by omega) (by omega)
    refine ⟨2*q, j+1, ?_, by omega, by omega⟩
    rcases hq with rfl | rfl
    · left; ring
    · right; ring

/-! ## Propositions B′ and C′ -/

section PartBC

variable {s N : ℕ} {c : ℕ → Bool}

/-- **Proposition C′** at a level `q` (for odd `k = 2s + 7` and `N ≥ 3k²`): if
`c(2) = c(2q) = c(3q) = c(4q) = X` with `k + 3 ≤ 6q` and `4q ≤ k + 1`, there is a
monochromatic solution on `[1, N]`. -/
theorem close_at (hc : ¬ HasMonoSolution (2*s+7) N c)
    (hN : 3*(2*s+7)*(2*s+7) ≤ N) {q : ℕ} (hq6 : 2*s+10 ≤ 6*q)
    (hq4 : 4*q ≤ 2*s+8) {X : Bool} (h2 : c 2 = X) (hq2 : c (2*q) = X)
    (hq3 : c (3*q) = X) (hq4c : c (4*q) = X) : False := by
  have hq : 0 < q := by omega
  have hk : 1 ≤ 2*s+7 := by omega
  have hss := Nat.zero_le (s * s)
  have hqs := Nat.zero_le (q * s)
  have hm7 := Nat.mul_le_mul_right (2*s+7) hq4
  have hm6 := Nat.mul_le_mul_right (2*s+6) hq4
  have hNq : 12*q*(2*s+6) ≤ N := by nlinarith
  obtain ⟨b1, b2, b6, b8⟩ := lemmaB hc hq hNq hq2 hq3 hq4c
  have e2 : c (2*(2*s+7)) = !X :=
    bool_ne (e0 hc hk (by norm_num) rfl (by nlinarith)) h2
  have e6 : c (6*q*(2*s+7)) = !X :=
    bool_ne (e0 hc hk (by omega) rfl (by nlinarith)) b6
  have e8 : c (8*q*(2*s+7)) = !X :=
    bool_ne (e0 hc hk (by omega) rfl (by nlinarith)) b8
  obtain ⟨b, hb⟩ : ∃ b, b + (s + 5) = 3*q := ⟨3*q - (s+5), by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, d + 6*q = 2*(2*s+7) := ⟨2*(2*s+7) - 6*q, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e + (s + 4) = 3*q := ⟨3*q - (s+4), by omega⟩
  apply nae4 hc (by omega) ⟨by omega, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    (Cprime s q hq hb hd he)
  exact ⟨e8.trans e2.symm, e6.trans e2.symm, b2.trans e2.symm,
    b1.trans e2.symm⟩

/-- **Propositions B′ and C′**: on `[1, N]` with `N ≥ 3k²`, a colouring
without a monochromatic solution cannot have `c 2 = c 3 = c 4`. -/
theorem not_all_equal (hc : ¬ HasMonoSolution (2*s+7) N c)
    (hN : 3*(2*s+7)*(2*s+7) ≤ N) {X : Bool} (h2 : c 2 = X) (h3 : c 3 = X)
    (h4 : c 4 = X) : False := by
  obtain ⟨q, j, hqS, hq4, hq6⟩ := exists_level (2*s+8) (by omega)
  have hq6' : 2*s+10 ≤ 6*q := by omega
  have hss := Nat.zero_le (s * s)
  have hqs := Nat.zero_le (q * s)
  have hm7 := Nat.mul_le_mul_right (2*s+7) hq4
  have hm6 := Nat.mul_le_mul_right (2*s+6) hq4
  have hNq : 12*q*(2*s+6) ≤ N := by nlinarith
  rcases hqS with rfl | rfl
  · -- q* = P, a power of two: the ladder reaches it
    obtain ⟨a2, a3, a4⟩ := ladder hc h2 h3 h4 j hNq
    exact close_at hc hN hq6' hq4 h2 a2 a3 a4
  · -- q* = 3r with r = 2^j: Lemma N at r
    have hr : 0 < 2^j := by positivity
    have hPs := Nat.zero_le (2^j * (2*s+6))
    have hNr : 12*2^j*(2*s+6) ≤ N := by nlinarith
    have hNr2 : 12*2^(j+1)*(2*s+6) ≤ N := by
      rw [pow_succ]; nlinarith
    obtain ⟨r2, r3, r4⟩ := ladder hc h2 h3 h4 j hNr
    obtain ⟨r6k, r12k, r6, r8⟩ := lemmaB hc hr hNr r2 r3 r4
    obtain ⟨p2, p3, p4⟩ := ladder hc h2 h3 h4 (j+1) hNr2
    obtain ⟨-, -, p6, -⟩ := lemmaB hc (by positivity) hNr2 p2 p3 p4
    have r12 : c (12*2^j) = X := by
      rw [show 12*2^j = 6*2^(j+1) by ring]; exact p6
    have r9 : c (9*2^j) = X :=
      lemmaN hc hr (by nlinarith) r2 r3 r6 r8 r12 r6k r12k
    refine close_at hc hN hq6' hq4 h2 ?_ ?_ ?_
    · rw [show 2*(3*2^j) = 6*2^j by ring]; exact r6
    · rw [show 3*(3*2^j) = 9*2^j by ring]; exact r9
    · rw [show 4*(3*2^j) = 12*2^j by ring]; exact r12

end PartBC

/-! ## Theorem 1 -/

/-- **Theorem 1.** For every odd `k ≥ 7`, every 2-colouring of
`[1, 3k² + 3k]` has a monochromatic solution of `1/y = 1/x_1 + … + 1/x_k`. -/
theorem odd_upper (k : ℕ) (hk : Odd k) (h7 : 7 ≤ k) :
    Forces k (3 * k ^ 2 + 3 * k) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = 2*s+7 := by
    obtain ⟨t, rfl⟩ := hk
    exact ⟨t - 3, by omega⟩
  intro c
  by_contra hc
  have hA : 3*(2*s+7)*(2*s+8) ≤ 3*(2*s+7)^2 + 3*(2*s+7) := by nlinarith
  have hB : 3*(2*s+7)*(2*s+7) ≤ 3*(2*s+7)^2 + 3*(2*s+7) := by nlinarith
  have hS : 6*(2*s+8) ≤ 3*(2*s+7)^2 + 3*(2*s+7) := by nlinarith
  cases h2 : c 2 <;> cases h3 : c 3 <;> cases h4 : c 4
  · exact not_all_equal hc hB h2 h3 h4
  · exact chain1 hc hS false h2 h3 h4
  · exact chain2 hc hS false h2 h3 h4
  · exact chain3 hc hA true h2 h3 h4
  · exact chain3 hc hA false h2 h3 h4
  · exact chain2 hc hS true h2 h3 h4
  · exact chain1 hc hS true h2 h3 h4
  · exact not_all_equal hc hB h2 h3 h4

/-- The frozen main statement of `Challenge.lean`. -/
theorem mainStatement : MainStatement := odd_upper

/-- The `f_2` form: `f_2(k) ≤ 3k² + 3k` for every odd `k ≥ 7`. -/
theorem f2Statement : F2Statement := f2Statement_of_mainStatement mainStatement

/-- **Proposition 6** on `[1, N]` for `N ≥ 3k²` and odd `k ≥ 7`. -/
theorem prop2_board_odd (k N : ℕ) (hk : Odd k) (h7 : 7 ≤ k) (hN : 3 * k ^ 2 ≤ N)
    (c : ℕ → Bool) (hc : ¬ HasMonoSolution k N c) :
    c 3 = c 4 ∧ c 3 ≠ c 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s + 7 := by
    obtain ⟨t, rfl⟩ := hk
    exact ⟨t - 3, by omega⟩
  have hB : 3 * (2 * s + 7) * (2 * s + 7) ≤ N := by nlinarith
  have hS : 6 * (2 * s + 8) ≤ N := by nlinarith
  cases h2 : c 2 <;> cases h3 : c 3 <;> cases h4 : c 4
  · exact absurd (not_all_equal hc hB h2 h3 h4) id
  · exact absurd (chain1 hc hS false h2 h3 h4) id
  · exact absurd (chain2 hc hS false h2 h3 h4) id
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩
  · exact absurd (chain2 hc hS true h2 h3 h4) id
  · exact absurd (chain1 hc hS true h2 h3 h4) id
  · exact absurd (not_all_equal hc hB h2 h3 h4) id

/-- **Proposition 7** gives eight forced colour equalities for avoiding 2-colourings of
`[1, N]` when `N ≥ 3k²` and `k ≥ 7` is odd. -/
theorem remark26_odd (k N : ℕ) (hk : Odd k) (h7 : 7 ≤ k) (hN : 3 * k ^ 2 ≤ N)
    (c : ℕ → Bool) (hc : ¬ HasMonoSolution k N c) :
    c (3 * k) = c 2 ∧
    c (2 * k * (k + 1)) = c 2 ∧
    c ((k + 1) ^ 2) = c 2 ∧
    (∀ m : ℕ, 2 * m = (k + 1) * (k + 3) → c m = c 2) ∧
    c (3 * (k + 1)) = c 2 ∧
    c (2 * k) = c 3 ∧
    c (2 * (k + 1)) = c 3 ∧
    c 6 = c 3 := by
  obtain ⟨h34, h32⟩ := prop2_board_odd k N hk h7 hN c hc
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s + 7 := by
    obtain ⟨t, rfl⟩ := hk
    exact ⟨t - 3, by omega⟩
  set X : Bool := c 3
  have h3 : c 3 = X := rfl
  have h4 : c 4 = X := h34.symm
  have h2 : c 2 = !X := by
    cases hx : c 3 <;> cases hy : c 2 <;> simp_all [X]
  have hk1 : 1 ≤ 2 * s + 7 := by omega
  -- Step 1 (D34 / E0(3)): c(3k) = !X
  have u1 : c (3 * (2 * s + 7)) = !X :=
    bool_ne (e0 hc hk1 (by norm_num) rfl (by nlinarith)) h3
  -- Step 2 (D36 / E0(2)): c(2k) = X
  have u2 : c (2 * (2 * s + 7)) = X := by
    simpa using bool_ne (e0 hc hk1 (by norm_num) rfl (by nlinarith)) h2
  -- Step 3 (D13): c(2k(k+1)) = !X
  have u3 : c (2 * (2 * s + 7) * (2 * s + 8)) = !X :=
    bool_right (nae2 hc (by omega)
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D13 s)) h4 u2
  -- Step 5 (D12 / E0(2(k+1))): c(2(k+1)) = X
  have u5 : c (2 * (2 * s + 8)) = X := by
    simpa using bool_ne' (e0 hc (a := 2 * (2 * s + 8))
      (d := 2 * (2 * s + 7) * (2 * s + 8)) hk1 (by omega) (by ring) (by nlinarith)) u3
  -- Step 6 (D17): c((k+1)^2) = !X
  have u6 : c ((2 * s + 8) * (2 * s + 8)) = !X :=
    bool_right (nae2 hc (by omega)
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D17 s)) h4 u5
  -- Step 7 (D22): c((k+1)(k+3)/2) = !X
  have u7 : c ((2 * s + 8) * (s + 5)) = !X :=
    bool_right (nae2 hc (by omega)
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D22 s)) h4 u5
  -- Step 8 (D33): c(3(k+1)) = !X
  have u8 : c (3 * (2 * s + 8)) = !X :=
    bool_right (nae2 hc (by omega)
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D33 s)) h3 u5
  -- Steps 29-32: c 6 = X (since c 6 = !X closes via D35, D25, D26, D29)
  have h6 : c 6 = X := by
    cases h6c : c 6 with
    | false =>
      cases hXc : X with
      | false => rfl
      | true =>
        have u28 : c 6 = !X := by rw [h6c, hXc]; rfl
        have u29 : c (3 * (2 * s + 6)) = X := by
          simpa using bool_right (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D35 s)) h2 u28
        have u30 : c (6 * (2 * s + 8)) = !X :=
          bool_right (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D25 s)) h4 u29
        have u31 : c (6 * (2 * s + 6)) = X := by
          simpa using bool_left (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D26 s)) u28 u30
        exact absurd (bool_close (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D29 s)) u29 u31 h4) id
    | true =>
      cases hXc : X with
      | true => rfl
      | false =>
        have u28 : c 6 = !X := by rw [h6c, hXc]; rfl
        have u29 : c (3 * (2 * s + 6)) = X := by
          simpa using bool_right (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D35 s)) h2 u28
        have u30 : c (6 * (2 * s + 8)) = !X :=
          bool_right (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D25 s)) h4 u29
        have u31 : c (6 * (2 * s + 6)) = X := by
          simpa using bool_left (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D26 s)) u28 u30
        exact absurd (bool_close (nae2 hc (by omega)
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩
            ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by nlinarith⟩ (D29 s)) u29 u31 h4) id
  refine ⟨u1.trans h2.symm, ?_, ?_, ?_, ?_, u2, ?_, h6⟩
  · rw [show 2 * (2 * s + 7) * (2 * s + 7 + 1) = 2 * (2 * s + 7) * (2 * s + 8) by ring]
    exact u3.trans h2.symm
  · rw [show (2 * s + 7 + 1) ^ 2 = (2 * s + 8) * (2 * s + 8) by ring]
    exact u6.trans h2.symm
  · intro m hm
    have hmeq : m = (2 * s + 8) * (s + 5) := by nlinarith
    rw [hmeq]
    exact u7.trans h2.symm
  · rw [show 3 * (2 * s + 7 + 1) = 3 * (2 * s + 8) by ring]
    exact u8.trans h2.symm
  · rw [show 2 * (2 * s + 7 + 1) = 2 * (2 * s + 8) by ring]
    exact u5

end ReciprocalRadoOddPrimePowerBounds.OddUpper
