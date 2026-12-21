# A 3k^2 + 3k Upper Bound for Reciprocal Rado Numbers at Every Odd k >= 7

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

- **C. Gaiser**, *"On Rado numbers for equations with unit fractions"* ([arXiv:2306.04029](https://arxiv.org/abs/2306.04029)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Cubic upper bounds `f_2(k) <= 6k(k+1)(k+2)` (`Theorem 1.2`) and `f_2(k) <= 2k(k+1)(k+2)` for even `k >= 4` or `3 ∤ k` (`Theorem 3.3`), lower bound `f_r(k) >= k^r` (`Theorem 5.3`), and quadratic.
- **C. Gaiser, M. Ramezanpour**, *"A sharp lower bound for some reciprocal Rado numbers"* ([arXiv:2607.04373](https://arxiv.org/abs/2607.04373)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). `Theorem 1.1` (`Theorem 1.1(ii)` `f_2(k) >= 3k^2`), `Theorem 1.2` (`f_2(3*2^m) = 3k^2` for `m >= 1`), `Conjecture 1.3`, `Theorem 3.1` (`f_2(p^m) >= 3k^2+1`), `Remark 3.2`.
- **E. S. Croot III**, *"On a coloring conjecture about unit fractions"*, *Ann. of Math. (2)* **157** (2003), no. 2, 545–556 (`https://arxiv.org/abs/math/0311421`) — Distinct-denominator unit-fraction partition regularity background (abstract, introduction, Main Theorem, and Corollary read; full proof body not read locally).
- **Arevalo** (2026), *"Reciprocal Rado numbers (sharpness of the Gaiser--Ramezanpour bounds)"* ([https://github.com/farev/Matematica](https://github.com/farev/Matematica))
- **K. Myers and J. Parrish**, *"Some nonlinear Rado numbers"*, *Integers* **18B** (2018), #A6 (`https://math.colgate.edu/~integers/s18b6/s18b6.pdf`) — Early exact thresholds (`Computation 21` and `Computation 22`).
- **H. Lefmann**, *"On partition regular systems of equations"*, *J. Combin. Theory Ser. A* **58** (1991), no. 1, 35–53 (`https://doi.org/10.1016/0097-3165(91)90072-O`) — Independent partition regularity of reciprocal equations (paywalled full text not read locally; consulted via Crossref DOI and zbMATH Open metadata `Zbl 0746.05076` and cross-checked against Brown–Rödl 1991 and Gaiser 2024).
- **T. C. Brown and V. Rödl**, *"Monochromatic solutions to equations with unit fractions"*, *Bull. Aust. Math. Soc.* **43** (1991), no. 3, 387–392 (`https://doi.org/10.1017/S0004972700029221`) — Partition regularity finiteness (`Theorem 2.1A`) and degree-6 upper bound `f_2(k) <= k^6 - (k^2 - k)^2` (`Theorem 2.5`).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review through the Palomar submission pipeline have not yet been run.
