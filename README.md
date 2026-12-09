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

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review through the Palomar submission pipeline have not yet been run.
