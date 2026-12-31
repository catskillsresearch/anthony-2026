# Formalization of Fourier levels to determine a random Boolean function

[![Lean 4](https://github.com/catskillsresearch/anthony-2026/actions/workflows/build.yml/badge.svg)](https://github.com/catskillsresearch/anthony-2026/actions/workflows/build.yml)

Lean 4 / Mathlib formalization of Martin Anthony, *How many Fourier levels determine a random Boolean function?*, arXiv:2612.47375v1 (2026).

## Scope

This repository formalizes the definitions, lemmas, propositions, and main theorems of Anthony (2026):

- **Fourier analysis on the Boolean cube** (`Anthony2026/BooleanCube.lean`): degree-$d$ Chow vectors, Fourier determination degree $D_B(f)$, threshold degree $\mathrm{td}(f)$, the generalized Chow theorem ($D_B(f) \le \mathrm{td}(f)$), and the opposite-vertices example ($D_B(f) = 2$ for $n \ge 2$).
- **Concentration about the median** (`Anthony2026/MedianConcentration.lean`): Lemma 4.1 (opposite-face restriction bounds), the recurrence (4.1), and **Theorem 2** (doubly exponential tail bounds about the lower median $q_n$ and $q_{n+1} - q_n \in \{0, 1\}$).
- **Binomial and Chow-vector counting** (`Anthony2026/BinomialAsymptotics.lean`, `Anthony2026/ChowCounting.lean`): congruence (2.1), identity (2.2), local Stirling asymptotic (2.3), rounding bounds (2.4), Hoeffding bound for Rademacher sums, **Proposition 2.1**, and the lower bound $\Pr(D_n \ge \ell_n) \to 1$.
- **Lattice determinant inequality** (`Anthony2026/LatticeDeterminant.lean`): Lemma A.2 (opposite-face determinant inequality), **Theorem A.1** (semistability of integer Boolean polynomial lattices $L_{n,k}$), and $\det L_{n,k} = 2^{A_{n,k}}$, $\det \Lambda_d = 2^{A_{n,d}}$.
- **Counting rivals and Main Theorem 1** (`Anthony2026/RivalCounting.lean`): expectation identity (3.1), **Lemma 3.1** (conditional on the Regev–Stephens-Davidowitz reverse Minkowski theorem as an explicit hypothesis), **Theorem 1**, and **Corollary 1.1** (conditional on the reverse Minkowski theorem and threshold-degree centrality from Anthony 1995 / 2026).

## Author Contact Notice

Martin Anthony, the author of the source paper, did not participate in, review, or endorse this formalization, and was not contacted.

## Build

```bash
lake exe cache get
lake build
```

## License

The Lean formalization and writeup are licensed under the Apache License, Version 2.0 (see `LICENSE`). The author's preprint files in `sources/` remain under their original rights (see `NOTICE`).
