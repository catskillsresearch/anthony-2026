# Formalization of Fourier levels to determine a random Boolean function

[![Lean 4](https://github.com/catskillsresearch/anthony-2026/actions/workflows/build.yml/badge.svg)](https://github.com/catskillsresearch/anthony-2026/actions/workflows/build.yml)

Lean 4 / Mathlib formalization of Martin Anthony, *How many Fourier levels determine a random Boolean function?*, arXiv:2612.47375v1 (2026), together with a formal-ball bridge to Chongyun Zhao and Xiaoquan Xu, *Finite approximation and quasicontinuity of formal balls with discrete radii*, arXiv:2612.40920v1 (2026).

## Headline result

**Unconditional approximation-profile lower bound in the logarithmic regime** (`thm_approximationProfile_lower_unconditional_of_log_regime`, `Anthony2026/MinorArc.lean`): for every sequence `d` with `(d(n) + 1) · log(n + 2) / n → 0` and every `ε > 0`, with probability tending to 1,
`log₂ N_{d(n)}(f) ≥ (1 − ε) (A_{n, d(n)+1} − A_{n, d(n)})`.
The proof uses no external hypothesis, and in particular does not use reverse Minkowski. The same holds for every fixed level `d` (`thm_approximationProfile_lower_const_unconditional`), and the normalized form `log₂ N_{d(n)}(f) / C(n, d(n)+1) ≥ (1 − ε) n/2` holds as well (`thm_normalizedProfile_lower_half_unconditional`).

## Hypothesis audit

`Anthony2026/HypothesisAudit.lean` records the following findings.

- `SubthresholdLatticeThetaHypothesis` (H2b) and `SubthresholdLargeWeightTailHypothesis` (H3b) are **refuted as stated**: the general-lattice form is stronger than needed. The zero lattice `Λ = ⊥`, with `A_n = 2·2^n`, `m_n = 0`, `s_n = 1` and `F_n = ∅`, satisfies every clause, because the semistability clause is vacuous at rank 0, while the conclusion fails (`not_subthresholdLatticeThetaHypothesis`, `not_subthresholdLargeWeightTailHypothesis`).
- The class `IsSubthresholdProfileSeq` admits near-threshold sequences. The sequence `nearThresholdSeq n = ⌊n/2 − √n · log log n⌋ − 1` is a subthreshold profile sequence (`isSubthresholdProfileSeq_nearThresholdSeq`), and it lies above Anthony's upper degree `u_n` for large `n`. On it the profile lower bound fails with probability tending to 1 (`tendsto_prob_profile_lower_nearThresholdSeq_zero`). Hence `ConditionalAntiConcentrationHypothesis` (H0), `SubthresholdExpectedRivalsHypothesis` (H1b), `ChowCollisionHypothesis` (H2c), `MinorArcIntegralHypothesis` (H3c) and `NearIntegerMinorArcHypothesis` (H4a) are refuted as stated (`not_conditionalAntiConcentrationHypothesis`, `not_subthresholdExpectedRivalsHypothesis`, `not_chowCollisionHypothesis`, `not_minorArcIntegralHypothesis`, `not_nearIntegerMinorArcHypothesis`).
- Theorems that assume any of these hypotheses are vacuously true. They stay in the library as the record, and they are no longer compared in `Challenge.lean`.
- Tightened classes: `IsLogSubthresholdProfileSeq` (`(d(n)+1) log(n+2)/n → 0`, the unconditionally proved regime) and `IsLinearSubthresholdProfileSeq` (`IsSubthresholdProfileSeq` together with `d(n)/n → 0`, which excludes the near-threshold sequence). The logarithmic class is contained in the linear class (`isLinearSubthresholdProfileSeq_of_log`), and `nearThresholdSeq` is not linear (`not_isLinearSubthresholdProfileSeq_nearThresholdSeq`). The reviewer's example `⌊n/2 − ¼√(n ln n)⌋ − 1` is of the same near-threshold kind. Whether the lower bound holds for linear subthreshold sequences outside the logarithmic regime, that is for `n/log n ≲ d(n) = o(n)`, remains open and is not refuted by this argument.

## Scope

- **Fourier analysis on the Boolean cube** (`Anthony2026/BooleanCube.lean`): degree-$d$ Chow vectors, Fourier determination degree $D_B(f)$, threshold degree $\mathrm{td}(f)$, the generalized Chow theorem ($D_B(f) \le \mathrm{td}(f)$), and the opposite-vertices example ($D_B(f) = 2$ for $n \ge 2$).
- **Concentration about the median** (`Anthony2026/MedianConcentration.lean`): Lemma 4.1 (opposite-face restriction bounds), the recurrence (4.1), and **Theorem 2** (doubly exponential tail bounds about the lower median $q_n$ and $q_{n+1} - q_n \in \{0, 1\}$).
- **Binomial and Chow-vector counting** (`Anthony2026/BinomialAsymptotics.lean`, `Anthony2026/ChowCounting.lean`, `Anthony2026/AsymptoticBounds.lean`): congruence (2.1), identity (2.2), local Stirling asymptotic (2.3), rounding bounds (2.4), Hoeffding bound for Rademacher sums, **Proposition 2.1**, and the lower bound $\Pr(D_n \ge \ell_n) \to 1$.
- **Lattice determinant inequality** (`Anthony2026/LatticeDeterminant.lean`, `Anthony2026/LatticeTheorem.lean`): Lemma A.2 (opposite-face determinant inequality), **Theorem A.1** (semistability of integer Boolean polynomial lattices $L_{n,k}$), and sign-flip isometry to the vanishing-Chow lattice $\Lambda_d$.
- **Counting rivals, Main Theorem 1, and Corollary 1.1** (`Anthony2026/RivalCounting.lean`): expectation identity (3.1), **Lemma 3.1** (conditional on `ReverseMinkowskiHypothesis`), **Theorem 1** (`thm_A`), and **Corollary 1.1** (`cor_gap`, conditional on `ReverseMinkowskiHypothesis` and `ThresholdDegreeCentralHypothesis`).
- **Formal-ball bridge to Zhao–Xu** (`Anthony2026/Bridge.lean`): finite-$n$ Chow ultrametric `chowDist`, closed balls = Chow equivalence classes, formal-ball poset `FormalBall X S`, isolation-index identity `detDeg_eq_ballIsolationIndex`, covering-number identity `chowBallCount_eq_chowClassCount`, Theorem 1 in formal-ball language (`thm_A_formalBall`), and conditional dcpo / quasicontinuity / locally compact Scott-topology transfer under explicit Zhao–Xu hypotheses.
- **Approximation profile and a joint open question** (`Anthony2026/Bridge.lean`): the number $N_d(f)$ of distinct degree-$(d+1)$ Chow vectors in $[f]_d$ (`approximationProfile`) equals the minimum number of radius-$2^{-(d+1)}$ closed balls covering the radius-$2^{-d}$ ball around $f$ (`approximationProfile_covering`); its endpoint is $D_B(f)$ (`approximationProfile_endpoint`, `profile_eventually_one_iff`), giving Theorem 1 as the endpoint case (`thm_A_approximationProfile`). The open question about the asymptotics, concentration, and normalization of this profile for random Boolean functions is recorded as `ApproximationProfileQuestion`, a named proposition that is neither proved nor assumed.

- **Approximation profile bounds and hypothesis tree** (`Anthony2026/ApproximationProfile.lean`): deterministic upper bounds (`approximationProfile_le_min`, `approximationProfile_le_congruence`), exact harmonic / Cauchy–Schwarz / Markov reductions, unconditional typical-class lower bound (`typicalClass_lower_bound`, Node H1a) and lattice semistability (`vanishChow_semistable`, Node H2a), and the recursive hypothesis tree reducing the conditional lower bound (`thm_approximationProfile_lower`, `thm_normalizedProfile_lower_half`) from `ConditionalAntiConcentrationHypothesis` (H0) through `SubthresholdExpectedRivalsHypothesis` (H1b) to the lattice-theta node `SubthresholdLatticeThetaHypothesis` (H2b), which is further reduced to `ReverseMinkowskiHypothesis` (H3a, shared with Theorem 1) plus the isolated large-weight tail leaf `SubthresholdLargeWeightTailHypothesis` (H3b), alongside formal proofs (`tendsto_rmDecayParam_atTop_subthreshold`, `tendsto_rmWeightCutoff_div_two_pow_zero`) showing why Reverse Minkowski alone cannot control typical-weight change functions below threshold.

- **Reverse Minkowski bridge and unconditional Theorem 1** (`Anthony2026/ReverseMinkowskiBridge.lean`): discharges `ReverseMinkowskiHypothesis` outright (`reverseMinkowskiHypothesis`) via the vendored proof of Regev–Stephens-Davidowitz Theorem 1.2 in `vendor/annals_reverse_minkowski`, yielding unconditional versions of Lemma 3.1, Eq. (3.2), Theorem 1 (`thm_A_unconditional`), formal-ball / profile-endpoint Theorem 1, and the H2b reduction from H3b alone (`thm_approximationProfile_lower_of_tail`). All earlier conditional theorem versions remain unchanged.

- **Threshold-degree lower tail and upper-tail reduction** (`Anthony2026/ThresholdDegree.lean`): formalizes Cover's function-counting theorem (`card_signPatterns_le_coverBound`, Anthony 1995 Lemma 2), the polynomial-separator count bound (`card_threshDeg_le_coverBound`, Anthony 1995 Theorem 3), the odd-$n$ half bound (`prob_threshDeg_le_half_odd`) and Hoeffding lower-tail concentration (`prob_threshDeg_lt_half_le`, `tendsto_prob_threshDeg_ge_half_floor`, Anthony 1995 Theorem 4, *Discrete Applied Mathematics* 61, 91–103, doi:10.1016/0166-218X(94)00008-2). This discharges the lower-tail half of `ThresholdDegreeCentralHypothesis` (`tendsto_prob_threshDeg_lower_tail`), proves the **unconditional one-sided Corollary 1.1** (`cor_gap_lower_unconditional`, zero external hypotheses), and reduces full two-sided Corollary 1.1 to the remaining upper-tail hypothesis `ThresholdDegreeUpperTailHypothesis` (implied by Anthony 2026, arXiv:2610.15057v2's `ThresholdDegreeUpperHalfCeilHypothesis`).

- **Torus Fourier inversion and major-arc reduction for subthreshold Chow collisions** (`Anthony2026/TorusFourier.lean`): proves exact Fourier inversion on the congruence-reduced torus `[-1/2, 1/2]^{m_{n, k}}` (`collisionProb_eq_torus_integral`), computes the exact Parseval–Gaussian integral `∫ exp(-π² ∑_x ψ_η(x)²) dη = π^{-m_{n,k}/2} · 2^{-A_{n,k}}` via the upper-triangular Fourier Jacobian (`gaussian_integral_eq_exact`), proves the unconditional major-arc bound `∫_{majorArc} torusKernel ≤ 2^{-A_{n,k}}` (`majorArc_integral_le`), splits the collision probability into major and minor arcs (`collisionProb_eq_majorArc_add_minorArc`), and reduces `ChowCollisionHypothesis` (H2c) and the hard direction of the approximation profile to the strictly smaller minor-arc leaf `MinorArcIntegralHypothesis` (Node H3c, `chowCollision_of_minorArc`, `thm_approximationProfile_lower_of_minorArc`).

- **Minor-arc analysis and unconditional $d(n) = o(n / \log n)$ approximation-profile lower bounds** (`Anthony2026/MinorArc.lean`): splits the minor arc into `farMinorArc` ($\sum_x \mathrm{dist}(\psi_\eta(x), \mathbb{Z})^2 \ge (\log 2 / \pi^2) A_{n,k}$) and `nearMinorArc`, proves the **unconditional far minor-arc bound** (`farMinorArc_integral_le`, $\int_{\mathrm{farMinorArc}} \Phi \le 2^{-A_{n,k}}$ for all $n, k$), proves **discrete-derivative anti-concentration over $\mathbb{R}/\mathbb{Z}$** (`abs_eta_le_of_torusEnergy`, $|\eta_S| \le (3n+3)^{k-|S|} 2^{k-n/2} \sqrt{E(\eta)}$), shows that `nearMinorArc = ∅` whenever $((d(n)+1)\log(n+2))/n \to 0$ (`nearMinorArc_eq_empty_of_small`), and thereby proves the **100% unconditional approximation-profile lower bounds** (`collisionProb_le_two_mul_rpow_of_log_regime`, `thm_approximationProfile_lower_unconditional_of_log_regime`, `thm_approximationProfile_lower_const_unconditional` for every fixed $d$, and `thm_normalizedProfile_lower_half_unconditional`, with zero external hypotheses). For the remaining narrow regime $n / \log n \lesssim d(n) = o(n)$, reduces `MinorArcIntegralHypothesis` (H3c) to the strictly smaller open leaf `NearIntegerMinorArcHypothesis` (Node H4a, `minorArc_of_nearMinorArc`, `thm_approximationProfile_lower_of_nearMinorArc`).

- **Hypothesis audit** (`Anthony2026/HypothesisAudit.lean`): refutations as stated of H2b, H3b, H0, H1b, H2c, H3c and H4a, the near-threshold sequence in the original profile class, and the tightened classes `IsLogSubthresholdProfileSeq` and `IsLinearSubthresholdProfileSeq` (see above).

## Vendored Code and Attribution

`vendor/annals_reverse_minkowski/` is a complete frozen local path dependency (301 Lean files, 78,971 lines, all transitively imported by `Submission.lean`; Apache-2.0) providing a sorry-free Lean 4 proof of Theorem 1.2 of Oded Regev and Noah Stephens-Davidowitz, *A reverse Minkowski theorem* (*Annals of Mathematics* 199(1), 2024, DOI `10.4007/annals.2024.199.1.1`):

- Vendored from [`benblackthorn/formalizations`](https://github.com/benblackthorn/formalizations) at commit `733d2233260fddcca0141156f6588b416f7ec5cb` (`hadamard-counting/vendor/annals_reverse_minkowski`, ported by Benedek Blackthorn).
- Upstream proof from [`SkidanovAlex/leaneval-deepseek`](https://github.com/SkidanovAlex/leaneval-deepseek) at commit `896822d055dbaee35de1ca04cf46c2bf203000c9` (`annals_reverse_minkowski`).
- Theorem statement by Katerina Hristova in [`ImperialCollegeLondon/AnnalsChallenge`](https://github.com/ImperialCollegeLondon/AnnalsChallenge) at commit `e32eb1411db0d700ca874dd695aea92f78699db8` (`AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean`).
- `ChallengeDeps.lean` from [`leanprover/lean-eval`](https://github.com/leanprover/lean-eval) at commit `dd42cf4ae36899031a9c40768adac775734d11ed`.
- Ported from Lean/Mathlib v4.36.0 to v4.37.1 (32 files updated, 270 Lean files verbatim unmodified). See `vendor/annals_reverse_minkowski/PROVENANCE.md`, `LICENSE`, and `NOTICE` for the complete file-by-file record.

## Palomar Verification Package

- `Challenge.lean` — standalone statement module for the 71 compared theorems (13 from Anthony 2026 + 10 from the Zhao–Xu bridge + approximation-profile, unconditional Reverse Minkowski, threshold-degree, torus Fourier and minor-arc theorems, together with 11 hypothesis-audit declarations; 14 theorems that assume a hypothesis now refuted as stated were removed from the compared set and remain in the library).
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
