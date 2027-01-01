# Formalization of Fourier levels to determine a random Boolean function

[![Lean 4](https://github.com/catskillsresearch/anthony-2026/actions/workflows/build.yml/badge.svg)](https://github.com/catskillsresearch/anthony-2026/actions/workflows/build.yml)

Lean 4 / Mathlib formalization of Martin Anthony, *How many Fourier levels determine a random Boolean function?*, arXiv:2612.47375v1 (2026), together with a formal-ball bridge to Chongyun Zhao and Xiaoquan Xu, *Finite approximation and quasicontinuity of formal balls with discrete radii*, arXiv:2612.40920v1 (2026).

## Scope

- **Fourier analysis on the Boolean cube** (`Anthony2026/BooleanCube.lean`): degree-$d$ Chow vectors, Fourier determination degree $D_B(f)$, threshold degree $\mathrm{td}(f)$, the generalized Chow theorem ($D_B(f) \le \mathrm{td}(f)$), and the opposite-vertices example ($D_B(f) = 2$ for $n \ge 2$).
- **Concentration about the median** (`Anthony2026/MedianConcentration.lean`): Lemma 4.1 (opposite-face restriction bounds), the recurrence (4.1), and **Theorem 2** (doubly exponential tail bounds about the lower median $q_n$ and $q_{n+1} - q_n \in \{0, 1\}$).
- **Binomial and Chow-vector counting** (`Anthony2026/BinomialAsymptotics.lean`, `Anthony2026/ChowCounting.lean`, `Anthony2026/AsymptoticBounds.lean`): congruence (2.1), identity (2.2), local Stirling asymptotic (2.3), rounding bounds (2.4), Hoeffding bound for Rademacher sums, **Proposition 2.1**, and the lower bound $\Pr(D_n \ge \ell_n) \to 1$.
- **Lattice determinant inequality** (`Anthony2026/LatticeDeterminant.lean`, `Anthony2026/LatticeTheorem.lean`): Lemma A.2 (opposite-face determinant inequality), **Theorem A.1** (semistability of integer Boolean polynomial lattices $L_{n,k}$), and sign-flip isometry to the vanishing-Chow lattice $\Lambda_d$.
- **Counting rivals, Main Theorem 1, and Corollary 1.1** (`Anthony2026/RivalCounting.lean`): expectation identity (3.1), **Lemma 3.1** (conditional on `ReverseMinkowskiHypothesis`), **Theorem 1** (`thm_A`), and **Corollary 1.1** (`cor_gap`, conditional on `ReverseMinkowskiHypothesis` and `ThresholdDegreeCentralHypothesis`).
- **Formal-ball bridge to Zhao–Xu** (`Anthony2026/Bridge.lean`): finite-$n$ Chow ultrametric `chowDist`, closed balls = Chow equivalence classes, formal-ball poset `FormalBall X S`, isolation-index identity `detDeg_eq_ballIsolationIndex`, covering-number identity `chowBallCount_eq_chowClassCount`, Theorem 1 in formal-ball language (`thm_A_formalBall`), and conditional dcpo / quasicontinuity / locally compact Scott-topology transfer under explicit Zhao–Xu hypotheses.
- **Cantor-space characterizations and the remaining question** (`Anthony2026/CantorQuestion.lean`, outside the Palomar compared set): explicit Walsh-character counterexamples proving that the naive $n \to \infty$ Cantor-space Chow ultrametric fails both completeness and admissible-sphere compactness; characterizations of total boundedness, of totally bounded admissible spheres, and of completeness in terms of finite Walsh data at each level; negative answers for the bounded-influence and bounded-spectral-norm classes; the finite-coordinate positive case; and the remaining open question `CantorInfiniteNonJuntaCompactSphereQuestion`.

## Palomar Verification Package

- `Challenge.lean` — standalone statement module for the 19 compared theorems (13 from Anthony 2026 + 6 from the Zhao–Xu bridge).
- `Solution.lean` — imports `Anthony2026` with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `comparator.json` and `formalization.yaml` — validated against `bimt-palomar-validation`.

## Author Contact Notice

Neither Martin Anthony nor Chongyun Zhao or Xiaoquan Xu participated in, reviewed, or endorsed this formalization, and none of them was contacted.

## Build

```bash
lake exe cache get
lake build
```

## License

The Lean formalization and writeup are licensed under the Apache License, Version 2.0 (see `LICENSE`). The author's preprint files in `sources/` remain under their original rights (see `NOTICE`).
