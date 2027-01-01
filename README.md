# Quadratic upper bound for two-color reciprocal Rado numbers

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/reciprocal-rado-odd-prime-power-bounds
- **Repository:** https://github.com/mathdiscoveries/reciprocal-rado-odd-prime-power-bounds
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **C. Gaiser**, *"On Rado numbers for equations with unit fractions"* (`https://arxiv.org/abs/2306.04029`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Cubic upper bounds `f_2(k) <= 6k(k+1)(k+2)` (`Theorem 1.2`) and `f_2(k) <= 2k(k+1)(k+2)` for `k >= 4` that is even or not divisible by 3 (`Theorem 3.3`), lower bound `f_r(k) >= k^r` (`Theorem 5.3`), and quadratic growth question (`Question 5.4`).
- **C. Gaiser and M. Ramezanpour**, *"A sharp lower bound for some reciprocal Rado numbers"* (`https://arxiv.org/abs/2607.04373`) — `lower_general` formalizes `Theorem 1.1(ii)` (`f_2(k) >= 3k^2` for `k >= 3`). `lower_odd_prime_power` formalizes `Theorem 3.1` (`f_2(k) >= 3k^2+1` for `k = p^m`, `p` an odd prime, `m >= 1`). The paper also poses `Conjecture 1.3`. `Theorem 1.2` and `Remark 3.2` provide context.
- **T. C. Brown and V. Rödl**, *"Monochromatic solutions to equations with unit fractions"*, *Bull. Aust. Math. Soc.* **43** (1991), no. 3, 387–392 (`https://doi.org/10.1017/S0004972700029221`) — Partition regularity finiteness (`Theorem 2.1A`) and degree-6 upper bound `f_2(k) <= k^6 - (k^2 - k)^2` (`Theorem 2.5`).
- **H. Lefmann**, *"On partition regular systems of equations"*, *J. Combin. Theory Ser. A* **58** (1991), no. 1, 35–53 (`https://doi.org/10.1016/0097-3165(91)90072-O`) — Independent partition regularity of reciprocal equations (paywalled full text not read locally; consulted via Crossref DOI and zbMATH Open metadata `Zbl 0746.05076` and cross-checked against Brown–Rödl 1991 and Gaiser 2024).
- **E. S. Croot III**, *"On a coloring conjecture about unit fractions"*, *Ann. of Math. (2)* **157** (2003), no. 2, 545–556 (`https://arxiv.org/abs/math/0311421`) — Distinct-denominator unit-fraction partition regularity background (abstract, introduction, Main Theorem, and Corollary read; full proof body not read locally).
- **K. Myers and J. Parrish**, *"Some nonlinear Rado numbers"*, *Integers* **18B** (2018), #A6 (`https://math.colgate.edu/~integers/s18b6/s18b6.pdf`) — Early exact thresholds (`Computation 21` and `Computation 22`).
- **Korea Superintelligence Labs**, *"Certified values of reciprocal Rado numbers, and a minimum over unit fractions"*, preprint (2026) (`https://lean.up.railway.app/papers/reciprocal-rado-v1.pdf`) — `lower_general` formalizes the bound `f_2(k) >= 3k^2` for `k >= 3` from Gaiser and Ramezanpour, `Theorem 1.1(ii)`. This preprint also verifies that bound in pure-kernel Lean 4 (`Theorem 3.1`). Its Lean 4 certification of `f_2(5) = 80` (`Theorem 4.3`) is background. The LRAT certificate used with `native_decide` is not pinned in this repository.
- **F. Arévalo**, *"Reciprocal Rado numbers (sharpness of the Gaiser–Ramezanpour bounds)"* (`https://github.com/farev/Matematica`, `conjectures/reciprocal-rado/README.md`, 2026-08-08) — Unrefereed DRUP-certified values `f_2(k)` for `2 <= k <= 8` (`f_2(5) = 80`, `f_2(7) = 150`) and Conjecture B.
- **C. Lyons**, *"Reciprocal Rado numbers f_2(k) = 3k^2 for all even k >= 4 (and k = 33)"* (`https://github.com/Cameron-Lyons/formal-math-lab`, commit `a20173b`, 2026-11-28) — Unrefereed Lean 4 proofs of `f_2(k) = 3k^2` for all even `k >= 4` and `f_2(33) = 3 * 33^2`.
- **ElonSG**, *"Open problem (preregistration): prove Gaiser–Ramezanpour Problem 5.2 (arXiv:2607.04373): f₂(p^m) ≥ 3p^(2m)+3 for every odd prime p and m≥1"* (`https://github.com/the-omega-institute/trureturing/issues/27606`, 2026-11-07) — `not_forces_red_tail_range` adapts the red-tail colouring from ElonSG’s unrefereed written outline in issue #27606. For odd prime powers `k`, `lower_red_tail` gives `f_2(k) >= 3k^2 + e*(k)`, where `e*(k)` is the least offset `1 <= e < k` with a red-tail witness, or `k` if none exists.
- **RO-BURa**, *"The two-colour reciprocal Rado number is 3k^2 for every odd k that is not a prime power, with a Lean formalisation"*, Zenodo software release with written proofs, version 1, 22 December 2026 (`https://doi.org/10.5281/zenodo.25565036`; `https://github.com/RO-BURa/reciprocal-rado-3k2`, commit `c4263e3`) — Later work, background, not formalized in Lean here. States `f_2(k) = 3k^2` for every odd `k >= 4` that is not a prime power, `3k^2 <= f_2(k) <= 3k^2 + 3k` for odd `k >= 5`, and stronger lower bounds at odd prime powers. Unrefereed; its statements were read, its proofs were not checked and its Lean code was not rebuilt.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `ReciprocalRadoOddPrimePowerBounds/Verify.lean`, and local specification comparisons recorded in `ReciprocalRadoOddPrimePowerBounds/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after submission.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
