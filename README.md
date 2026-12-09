# The second numerical index of sums of a Hilbert space and a Banach space

Lean 4 + Mathlib formalization packaged for the Palomar Registry (24 compared theorems: 11 of 12 main results in Lean + 1 conditional given `NumericalIndexDualPairs`, together with 13 supporting and auxiliary theorems; zero `sorry`, zero `native_decide`, standard axioms only).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/second-numerical-index-of-real-hilbert-sup-and-s
- **Repository:** https://github.com/mathdiscoveries/second-numerical-index-of-real-hilbert-sup-and-s
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Sun Kwang Kim, Han Ju Lee, Miguel Martín, Javier Merí**, *"On a second numerical index for Banach spaces"* ([arXiv:1604.06198](https://arxiv.org/abs/1604.06198)) — Introduces the second numerical index n'(X) (pp. 1-2), Example 2.6, Example 3.2, Example 5.8, Problem 10.1, and Problem 10.7.
- **Miguel Martín, Rafael Payá**, *"Numerical index of vector-valued function spaces"* ([doi:10.4064/sm-142-3-269-280](https://doi.org/10.4064/sm-142-3-269-280)) — Studia Math. 142 (2000), 269-280 (full text read). Proposition 1 and Example 3(b) (used in KLMM16 Example 3.2) are formalized in exists_infiniteDimensional_secondNumericalIndex_eq_zero.
- **Miguel Martín**, *"The group of isometries of a Banach space and duality"* ([doi:10.1016/j.jfa.2008.06.004](https://doi.org/10.1016/j.jfa.2008.06.004)) — J. Funct. Anal. 255 (2008), 2966-2976. Background for Proposition 4.2 used in KLMM16 Example 2.6 (hypothesis NumericalIndexDualPairs of secondNumericalIndex_dual).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
