/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReciprocalRadoOddPrimePowerBounds

/-!
# ReciprocalRadoOddPrimePowerBounds Verification Entrypoint

This file prints the axiom dependencies of each declaration explicitly listed below
for comparison with the permitted set `{propext, Classical.choice, Quot.sound}`.
-/

-- Challenge / root API theorems
#print axioms ReciprocalRadoOddPrimePowerBounds.odd_upper
#print axioms ReciprocalRadoOddPrimePowerBounds.f2_upper
#print axioms ReciprocalRadoOddPrimePowerBounds.prop2_board
#print axioms ReciprocalRadoOddPrimePowerBounds.remark26_forced_colours
#print axioms ReciprocalRadoOddPrimePowerBounds.lower_general
#print axioms ReciprocalRadoOddPrimePowerBounds.lower_odd_prime_power
#print axioms ReciprocalRadoOddPrimePowerBounds.lower_red_tail
#print axioms ReciprocalRadoOddPrimePowerBounds.cor3_odd
#print axioms ReciprocalRadoOddPrimePowerBounds.cor3_odd_prime_power
#print axioms ReciprocalRadoOddPrimePowerBounds.cor3_red_tail
#print axioms ReciprocalRadoOddPrimePowerBounds.f2Statement_of_mainStatement

-- Defs.lean
#print axioms ReciprocalRadoOddPrimePowerBounds.Forces.mono
#print axioms ReciprocalRadoOddPrimePowerBounds.IsEStar.unique
#print axioms ReciprocalRadoOddPrimePowerBounds.IsF2.unique
#print axioms ReciprocalRadoOddPrimePowerBounds.IsSolution.mono

-- LowerBounds.lean
#print axioms ReciprocalRadoOddPrimePowerBounds.LowerBounds.exists_unique_isEStar
#print axioms ReciprocalRadoOddPrimePowerBounds.LowerBounds.lower_general_proof
#print axioms ReciprocalRadoOddPrimePowerBounds.LowerBounds.lower_odd_prime_power_proof
#print axioms ReciprocalRadoOddPrimePowerBounds.LowerBounds.lower_red_tail_proof
#print axioms ReciprocalRadoOddPrimePowerBounds.LowerBounds.not_forces_red_tail_range

-- OddUpper.lean
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.B1
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.B2
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.B3
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.B4
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.Cprime
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D1
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D2
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D3
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D4
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D5
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D6
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D7
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D8
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D9
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D10
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D11
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D12
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D13
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D14
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D15
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D16
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D17
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D18
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D19
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D20
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D21
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D22
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D23
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D24
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D25
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D26
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D27
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D28
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D29
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D30
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D31
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D32
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D33
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D34
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D35
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.D36
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.N1
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.N2a
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.N2b
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.N2c
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.N3
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.bool_close
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.bool_left
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.bool_ne
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.bool_ne'
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.bool_right
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.bool_tgt
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.cast_half45
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.chain1
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.chain2
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.chain3
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.close_at
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.e0
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.exists_level
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.f2Statement
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.hasMono_of_list
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.hasMono_of_pairs
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.id2_of_nat
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.ladder
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.lemmaB
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.lemmaN
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.length_expand
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.mainStatement
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.mem_expand
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.nae2
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.nae4
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.not_all_equal
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.odd_upper
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.one_le_half45
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.prop2_board_odd
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.remark26_odd
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.sum_expand
#print axioms ReciprocalRadoOddPrimePowerBounds.OddUpper.two_mul_half45
