# Provenance and Port Record for `anthony-2026`

This directory is a frozen local copy of `annals_reverse_minkowski`, loaded by
`anthony-2026/lakefile.toml` as a Lake local path dependency
(`path = "vendor/annals_reverse_minkowski"`). It provides a sorry-free, standard-axiom
Lean 4 proof of Theorem 1.2 of Oded Regev and Noah Stephens-Davidowitz,
*A reverse Minkowski theorem*, *Annals of Mathematics* 199(1) (2024), 1--84
(DOI `10.4007/annals.2024.199.1.1`), which discharges `ReverseMinkowskiHypothesis`
in `Anthony2026/ReverseMinkowskiBridge.lean`.

## Complete Upstream Provenance Chain

1. **Direct vendored snapshot**:
   `benblackthorn/formalizations` at commit `733d2233260fddcca0141156f6588b416f7ec5cb`,
   path `hadamard-counting/vendor/annals_reverse_minkowski` (ported to Lean/Mathlib
   v4.36.0 and the Lean module system by Benedek Blackthorn; Apache-2.0).
2. **Upstream proof source**:
   `SkidanovAlex/leaneval-deepseek` at commit `896822d055dbaee35de1ca04cf46c2bf203000c9`,
   path `annals_reverse_minkowski`.
3. **Theorem statement**:
   Katerina Hristova in `ImperialCollegeLondon/AnnalsChallenge` at commit
   `e32eb1411db0d700ca874dd695aea92f78699db8`, path
   `AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean`.
4. **Definitions (`ChallengeDeps.lean`)**:
   `leanprover/lean-eval` at commit `dd42cf4ae36899031a9c40768adac775734d11ed`,
   path `generated/annals_reverse_minkowski/ChallengeDeps.lean`.
5. **License**: Apache License, Version 2.0. Upstream `LICENSE` and `NOTICE` are
   preserved verbatim in this directory.

## File Inventory and Pruning Check

- **301 Lean files** (`ChallengeDeps.lean`, `Submission.lean`, and 299 modules under
  `Submission/`), totaling **78,971 lines**.
- Static import-graph verification confirms all **301 / 301** Lean files are
  transitively imported by `Submission.lean` (0 unused files).
- Both Lake targets (`ChallengeDeps` and `Submission`) retain
  `moreLeanArgs = ["-DwarningAsError=true"]` and compile with zero errors and
  zero warnings on Lean/Mathlib v4.37.1.

## Modifications Made for `anthony-2026` (Mathlib v4.36.0 -> v4.37.1 Port)

Only **32 files** (`lakefile.toml` and 31 Lean files; 270 Lean files are verbatim
unmodified from `benblackthorn/formalizations@733d2233260fddcca0141156f6588b416f7ec5cb`)
were modified, solely for Lean/Mathlib v4.37.1 API compatibility:

| File | Change for Lean/Mathlib v4.37.1 |
| --- | --- |
| `lakefile.toml` | Updated `mathlib` pin `rev = "v4.36.0"` to `rev = "v4.37.1"`. |
| `Submission/CellContinuity.lean` | Replaced deprecated `continuous_subtype_val` with `continuous_subtypeVal`. |
| `Submission/Commons/Analysis/Asymptotics/integrable_pow_mul_exp_neg_sq.lean` | Replaced `Real.exp_nat_mul t N` with `Real.exp_natCast_mul N t`. |
| `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | Rewrote `Matrix.toLin' M` to `M.mulVecLin` before `Real.map_matrix_volume_pi_eq_smul_volume_pi`. |
| `Submission/Commons/Analysis/Fourier/mFourierLift_eq_exp.lean` | Qualified deprecated `fourier` / `fourier_coe_apply` as `AddCircle.fourier` / `AddCircle.fourier_coe_apply`. |
| `Submission/Commons/Analysis/GaussianMeasure/B_conj_of_even_poincare.lean` | Replaced `Real.exp_nat_mul` with `Real.exp_natCast_mul`. |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | Replaced `Real.exp_nat_mul` with `Real.exp_natCast_mul`. |
| `Submission/Commons/Analysis/GaussianMeasure/heatFlow_contdiff.lean` | Updated `ContinuousLinearMap.smulRightL` to v4.37.1 5-type-argument signature. |
| `Submission/Commons/Analysis/GaussianMeasure/mehler_gauge_le.lean` | Added explicit `public import Mathlib.Analysis.Convex.Gauge`. |
| `Submission/Commons/Analysis/GaussianMeasure/weighted_energy_identity_moll_measurable.lean` | Updated `ContinuousLinearMap.smulRightL` to v4.37.1 5-type-argument signature. |
| `Submission/Commons/Analysis/IntegerGaussianSum/zsum_exp_neg_mul_sq_le.lean` | Replaced `Real.exp_nat_mul (-c) n` with `Real.exp_natCast_mul n (-c)`. |
| `Submission/Commons/Analysis/LogClaim/exp_neg_two_log_sq_add_lt_one.lean` | Replaced `Real.exp_nat_mul` with `Real.exp_natCast_mul` (swapped argument order). |
| `Submission/Commons/Analysis/Polynomial/bernstein_deriv_sqrt_le.lean` | Replaced `Complex.exp_nat_mul` / `Complex.exp_int_mul` with `Complex.exp_natCast_mul` / `Complex.exp_intCast_mul`. |
| `Submission/Commons/Analysis/Sobolev/memSobolev_one_of_weak_solutionH1.lean` | Supplied explicit `(by norm_num : (2 : ENNReal) ≠ 0)` argument to `SchwartzMap.memLp`. |
| `Submission/Commons/Analysis/Sobolev/weakGradient_of_memSobolev_one.lean` | Supplied explicit `(by norm_num : (2 : ENNReal) ≠ 0)` argument to `SchwartzMap.memLp`. |
| `Submission/Commons/Analysis/SpecialFunctions/ball_volume_le.lean` | Replaced `Real.exp_nat_mul` with `Real.exp_natCast_mul`. |
| `Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean` | Updated `ContinuousLinearMap.smulRightL` to v4.37.1 5-type-argument signature. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/continuousOn_integral_gauge_sq_gaussian.lean` | Added explicit `public import Mathlib.Analysis.Convex.Gauge`. |
| `Submission/Commons/GeometryOfNumbers/minkowski_polar_lower.lean` | Replaced `Set.nonempty_iff_ne_empty` with `← Set.ne_empty_iff_nonempty` and `continuous_subtype_val` with `continuous_subtypeVal`. |
| `Submission/Commons/GeometryOfNumbers/urysohn_inequality.lean` | Replaced `Set.nonempty_iff_ne_empty` with `← Set.ne_empty_iff_nonempty` and `continuous_subtype_val` with `continuous_subtypeVal`. |
| `Submission/Commons/GeometryOfNumbers/volume_real_le_integral_support.lean` | Replaced `continuous_subtype_val` / `measurable_subtype_coe` with `continuous_subtypeVal` / `measurable_subtypeVal`. |
| `Submission/Commons/Lattice/Determinant/det_lt_of_lt_same_rank.lean` | Added `eq_comm` to `simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]`. |
| `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean` | Replaced deprecated `Finsupp.lapply j` with `FunLike.evalLinearMap ℤ (Fin n →₀ ℤ) j`. |
| `Submission/Commons/Lattice/PoissonSummation/lattice_shifted_mass_le_rank.lean` | Replaced `continuous_subtype_val` with `continuous_subtypeVal`. |
| `Submission/Commons/Lattice/Summable/summable_exp_neg_mul_norm_sq.lean` | Replaced `Real.exp_nat_mul` with `Real.exp_natCast_mul`. |
| `Submission/Commons/LinearAlgebra/Matrix/exists_submatrix_det_ne_zero_of_cols_linearIndependent.lean` | Replaced `rank_eq_finrank_span_cols` / `rank_eq_finrank_span_row` with `finrank_span_range_col` / `finrank_span_range_row`. |
| `Submission/Cvp.lean` | Replaced `Finset.nonempty_iff_ne_empty.mpr` with `Finset.ne_empty_iff_nonempty.mp`. |
| `Submission/FundBody.lean` | Replaced `continuous_subtype_val` with `continuous_subtypeVal`. |
| `Submission/OneDim.lean` | Replaced `Real.exp_nat_mul` with `Real.exp_natCast_mul`. |
| `Submission/Poisson.lean` | Supplied explicit scalar ring `ℝ` to `parallelepiped ℝ`. |
| `Submission/SameGrad.lean` | Replaced `continuous_subtype_val` with `continuous_subtypeVal`. |
| `Submission/StableClosure.lean` | Replaced `continuous_subtype_val` with `continuous_subtypeVal`. |

---

# Provenance of vendored Reverse Minkowski formalization

The original source is distributed under the Apache License, Version 2.0.
See the [supplement’s licence text](../../LICENSE) and the upstream [NOTICE](NOTICE).

- The proof in `Submission.lean` and `Submission/` comes from
  [leaneval-deepseek](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/annals_reverse_minkowski).
  The upstream proof has 334 Lean files under `Submission.lean` and `Submission/`.
  This copy keeps 300 of those files, including the renamed module listed below.
  The path `Submission/Commons/Analysis/Fourier/gaussian_shift_psf_matrix_le_correct.lean`
  and the retained paths under `Submission/Fix/` come from the upstream pin.
- `ChallengeDeps.lean` comes from
  [lean-eval](https://github.com/leanprover/lean-eval/blob/dd42cf4ae36899031a9c40768adac775734d11ed/generated/annals_reverse_minkowski/ChallengeDeps.lean).

The vendored sources use the module system and the matching Mathlib 4.36.0
release. The port updates API names and proof steps for that release.
The generic symmetric-part integral estimate includes the measurable
singleton condition used by the current pushforward lemma. Its use for
Euclidean space supplies this instance. The Lake targets are
`ChallengeDeps` and `Submission`.

The vendored Lake targets treat Lean warnings as errors. The retained
Lean sources qualify ambiguous names, remove redundant proof steps,
and make existing section instance parameters explicit where the
compiler needs them in a declaration's binders. `Submission/ShapeDeriv.lean`
and `Submission/Commons/Lattice/Gaussian/orthFam_mass_prod.lean` omit the
upstream `set_option maxHeartbeats 0` directives and compile within Lean's
default heartbeat limit. Modified files carry change notices.

## Documentation changes in retained Lean files

Oded Regev and Noah Stephens-Davidowitz published Theorem 1.2 in
[A reverse Minkowski theorem](https://annals.math.princeton.edu/2024/199-1/p01).
Katerina Hristova formalized its statement in
[AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge/blob/e32eb14/AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean).
LeanEval credits Hristova as the submitter and carries the statement in
`Challenge.lean` and its definitions in `ChallengeDeps.lean`. The LeanEval
statement spells the sublattice inclusion binder `_hℒℒ'` in place of `hℒℒ'`.
The pin above identifies the proof source. [NOTICE](NOTICE) gives its
copyright notice and LeanEval's notice.
[LeanEval source and credit](https://github.com/leanprover/lean-eval/blob/dd42cf4ae36899031a9c40768adac775734d11ed/generated/annals_reverse_minkowski/README.md).

Paths below are relative to this directory.

### Brascamp–Lieb, Ehrhard and Mehler

| File | Documentation changes |
| --- | --- |
| `Submission/BConjDiagonal.lean` | `even_poincare_smooth_of_range_density_all` puts strong log-concavity on the density and smoothness and evenness on the potential. |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | `dY` applies the total Fréchet derivative of `F` to `(0,1)`, with zero at points of nondifferentiability. `d2Y` applies the same operation to `dY F`. Their comments give differentiability and local `C²` conditions, respectively, for agreement with the ordinary slice derivatives. `crossFn` pairs `hessInv` of the slice gradient of `H` with the slice gradient of `dY F`. It gives zero for a singular slice Hessian and allows the swap under `crossFn_eq_swapped`. `schurPhi` is `dY H p - crossFn F H p`. `penLaplace_pos` and `penF_eq` require positive width and a measurable set of positive volume. `hessInv_energy_eq` requires a `C²` potential. `hessian_penF` requires positive width and a measurable convex set of positive volume. The product-step heading introduces the polarization and integrability estimates. The comment at the `wVar_quad` call in `bl_slice_quad` identifies the weighted variance expansion. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean` | “Borell’s heat-flow argument” gives the conditions for the diagonal second derivative at a spatial minimum to equal `4π` times the time derivative. It requires admissible `f` and `g`, `abs h ≤ 1`, `t > 0`, and `0 < lam < 1`. `SliceD` and `BW` give their derivative interpretations for positive time and admissible `f` and `g`. `SliceD` also requires `abs h ≤ 1`. `moreau` applies the Gaussian CDF to a supremum over `ψ y > 0`, using `gphi (ψ y) - abs (x - y) / s` inside the supremum. It identifies `gphi` as the Gaussian quantile on `(0,1)`. The module header names the one-dimensional functional inequality, its Gaussian density and the proof's treatment of interior and endpoint weights. `hp_moreau` gives the positive width, interior mixing weight, nonempty positive sets and bound `hb x ≤ 1 - η` for `η > 0`. |
| `Submission/Cvp.lean` | `psiCan_eq_psi` states agreement on the open Voronoi cell of `y`. `F_le_psiCan` requires `F` to be nonincreasing in the norm across all directions. |
| `Submission/KConvex.lean` | “The Mehler (Ornstein–Uhlenbeck) operator” and `mehler_hermSum` give the condition `abs ρ < 1` for multiplication of Hermite coefficients by `ρ` to their degree. The section and `mehler_gauge_le_normalized` state Jensen's upper bound by the average of the gauge. The docstring names convexity, absorbency, balance and integrability of both integrands. |
| `Submission/StableOpen.lean` | `finSet` specifies rank `r`, `r` generators and a Gram determinant at most `4`. `finSet_finite` gives finiteness for discrete `L` with `IsZLattice ℝ L`. |
| `Submission/Transport.lean` | `pullback` takes the integer span of the images of a basis of the discrete submodule `N` under `toSpanMap`. Containment in `ℒ` follows under `N ≤ transLattice ℒ` by `pullback_le_lattice`. |

### Filtration, quotient and shape estimates

| File | Documentation changes |
| --- | --- |
| `Submission/Commons/Analysis/Convex/brascamp_lieb_one_dim_sharp.lean` | `cutoffB` equals one for `abs x ≤ 1` and zero for `abs x ≥ 2`, including both endpoints. |
| `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | `cgauss_bound` states the coercivity hypotheses `0 < a` and `∀ v, sqNormId v ≤ a * sqNormMat C v` and specifies one summable sequence bounding `‖cgauss C (x + intToReal k)‖` for every lattice shift `k` and every `x` in the open box of radius `1/2` about `x₀`. `mFourierLift` pulls back `UnitAddTorus.mFourier (-m)` along the quotient map from `d → ℝ` to the torus. The proof comment in `gaussian_psf_core` spells out the matrix `(C⁻¹).transpose` in the second factor. |
| `Submission/Commons/Lattice/PoissonSummation/lattice_psf.lean` | `dualVec` takes row `j` of the given matrix `M`. It is dual to basis column `j` when `M` is the inverse of the basis matrix. |
| `Submission/Filtration.lean` | “Canonical lattice filtration and Gaussian mass” allows intermediate minima on the lower hull segment. `det_smulLattice` requires a discrete lattice and a nonzero scale. `det_intermediate_mul` specifies primitivity, the orthogonal projection, and discreteness of the primitive sublattice, projected sublattice and pullback. `quotScale` subtracts the two integer ranks in `ℝ` for the denominator. For a primitive sublattice of a discrete lattice and a positive rank difference, this is the quotient rank. `stable_quot_of_extremal` states the discreteness, primitivity and strict rank conditions for stability after scaling by `quotScale`. `vtx_rank_le`, `vtxMinimizer`, and its discreteness, inclusion and rank lemmas apply at any selected rank. `vtxMinimizer_bot` requires the first selected rank to be zero. `vtxChain` selects the rank at index `min i k` and gives a nested sequence under the hull hypotheses. The proof of `vtxChain_extremal` names the rewritten endpoint inclusions. |
| `Submission/FundBody.lean` | The module header drops the reference to the omitted `CellTransport.voronoi_cylinder` and summarizes the orthogonal-sum Voronoi cell intersection, the Gaussian mass factorization, the subspace-interior sum and the quotient projection. `voronoi_sup_inter` states the two directions of the orthogonal-sum Voronoi cell equality. “The γ-split (orthogonal product of Gaussian masses)” specifies finite dimension for `phiOf_eq_orthogonalDecomposition`. It gives the Borel condition for `phiOf_measurableEmbedding` and `phiOf_measurePreserving`. These facts support the mass factorization in `gammaMassGen_split`. `mem_scaled_image_iff` puts the scale on the point and on each of its components in the membership test. |
| `Submission/Isotropic.lean` | “Isotropy of the Voronoi cell from a constrained local minimum” and `normCurve_shapeG_hasDerivAt` locate the derivative at `t = 0`. `mvec_one_add_norm_le` gives the bound for every vector, with `K` the sum of the absolute matrix entries. `shapeG_deviation` names `det_mul_shapeH_sub_shapeG_le'` as the source of the quadratic bound. `gammaMass_one_image_eq_shapeG` identifies the image lattice's Voronoi cell and requires `abs (A.det) = 1`. |
| `Submission/QuotientLattice.lean` | “Orthogonal projection of an integer submodule” and `quotLattice` distinguish the general projection onto `Sᗮ` from the discrete quotient for a discrete lattice and primitive sublattice with span `S`. `summable_mass` specifies discreteness and positive scale. `realSpan_eq_span_basis` describes the integer basis as chosen. `discrete_quotLattice` requires a discrete host and a primitive sublattice. `mass_le_mul_quot` requires three discrete lattices and a common positive scale. It projects the host onto the orthogonal complement of the sublattice span. |
| `Submission/SameGrad.lean` | The module header specifies a discrete full-rank lattice, invertible `A`, the determinant-scaled difference bound and differentiation at the identity. `infDist_lattice_translate_eq` drops its step label and states lattice-translation invariance of distance. `span_top_map` specifies a discrete full-rank lattice and an invertible linear map. `cell_dist_integral_image_eq` states the identity between the distance integral on the image cell and the norm integral on the image lattice's own cell. It specifies full rank, discreteness and invertibility. `abs_sub_sq_le` requires differentiability on `[0,B²]`. `cell_integral_difference_eq` specifies integrability of both integrands on the image cell and states the difference of the two cell integrals. `det_mul_shapeH_sub_shapeG` drops its step label and requires invertible `A`. `det_mul_shapeH_sub_shapeG_le` and `det_mul_shapeH_sub_shapeG_le'` state the quadratic bound for the determinant-scaled difference. The latter comment explains integrability by measurability, boundedness and finite image-cell volume. |

### Gaussian and lattice estimates

| File | Documentation changes |
| --- | --- |
| `Submission/Boundary.lean` | `psiCan_measurable` describes the residual `x - y` inside the open cell at `y` and the identity outside the union of those cells. |
| `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean` | The comment above `gaussian_ball_tail_upper_poly_aux` identifies the polynomial as a prefactor of the Gaussian tail bound. |
| `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | Removes the extra “Bobkov's maximum-mass property, assuming the diagonal (B)-conjecture” heading above `gammaMass_eq_setImage`, which rewrites Gaussian mass under scaling. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | “Ehrhard’s inequality for Borel sets in ℝⁿ” describes the two Borel sets in `ehrhard_inequality_one_convex`. For `0 ≤ λ ≤ 1`, the lower bound uses the Gaussian mass of `(-∞, (1-λ)s + λt]`. The half-line masses at `s` and `t` bound the masses of the input sets from below. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | `even_poincare_smooth_of_range_dense` specifies weighted `L²` approximation of the given `h` by weighted Laplacians of smooth, even, compactly supported functions. It also names the assumed energy bound for that operator. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_truncated_of_smooth.lean` | `even_poincare_truncated_of_smooth` requires positive Gaussian mass for the normalized restriction. It describes the whole-space assumption `H` for an even `C²`, `2π`-strongly convex potential and drops a reference to an absent declaration. |
| `Submission/Commons/Analysis/Sobolev/memSobolev_one_of_weak_solutionH1.lean` | `memSobolev_one_of_weak_solutionH1` specifies a `C²` drift potential `f` and states the test functions and the distributional density premise `hDensity`. |
| `Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean` | `rankOne` has rank one for `u ≠ 0` and is zero for `u = 0`. |
| `Submission/Commons/Geometry/Convex/John/john_sandwich_symmetric.lean` | `john_le_of_contact` specifies compactness of the convex set and inclusion of the closed unit ball. |
| `Submission/Commons/Geometry/LowerHull/vertex_below_chord.lean` | The left and right supporting-line comments for `vbc_hull_left_claim` and `vbc_hull_right_claim` name vertices `M - 1, M` and `M, M + 1`, respectively. The proof comment in `vbc_hull_right_claim` describes membership in segment `s` by comparing abscissas at vertex `s + 1`. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/lewis_ellNorm_max.lean` | `hasDerivAt_det_add_smul` requires an invertible matrix for Jacobi's formula at zero. `trace_le_of_isMaxOn_det` gives the trace bound for a determinant maximizer with positive determinant. `ellSq_coercivity` gives a constant `c > 0` independent of `B` with `c * ∑ i j, (B i j) ^ 2 ≤ ellSqGauss K B`. It and `ellSqGauss_convex_aux` require compact convex `K` with zero in the interior. `continuous_ellSqGauss` requires convexity and zero in the interior. `ellSqGauss_smul` gives degree-two scaling for nonnegative scalars. |
| `Submission/Commons/Lattice/Counting/finite_sublattices_int_count.lean` | `real_prod_ge_factor_abs` concerns a finite family of real numbers with every absolute value at least one. The product of those absolute values bounds each factor. |
| `Submission/Commons/Lattice/Counting/lattice_count_int.lean` | The proof comment in `lattice_count_int` compares reciprocals of successive minima and then multiplies by `2 * R`. |
| `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean` | `repr_prefix_zero` and `coord_zero_outside` include index `t` in the vanishing range `j ≥ t`. `realizer_notin_prefix` identifies the realizer at zero-based index `t`. |
| `Submission/Commons/Lattice/Minkowski/flag_basis.lean` | `finrank_int_Q` and `Q_basis` specify real linear independence of `v`. `chain_step` asserts existence of a basis at the next rank with the flag property. The proof extends the given basis. |
| `Submission/Commons/Measure/Analytic/analyticSet_exists_measurable_hull.lean` | `range_eq_suslin_closure` requires a Hausdorff target for the continuous image of Baire space to equal the Suslin operation on the closures of the cylinder images. |
| `Submission/EllEllStar.lean` | The module header and `EllEllStarHyp` specify compactness and symmetry about the origin. `toLpLin_matrixOf_eq` states the column-matrix action on `x` directly. `integral_sSup_inner_eq` states that the integral of the squared support function of `B '' K` against `exp(-π‖x‖²)` equals `ellSq (polar K) Bᵀ / (gaussZ m * (2 * Real.pi))`. `EllEllStarHyp` names Lewis's determinant maximizer, John's Euclidean comparison and K-convexity as proof inputs. |
| `Submission/EpsVoronoi.lean` | `mem_vadd_ball` and `image_cell_subset_scale` use closed balls. `image_cell_subset_scale` states the positive inner radius, nonnegative displacement bound and scale factor. |
| `Submission/Fix/HermiteProductDenseL2.lean` | `ae_zero_of_forall_mvpoly_integral_eq_zero` identifies the measures with equal characteristic functions by their densities, the positive and negative parts of `φ` relative to the Gaussian measure. It drops a reference to an absent Hermite declaration. |
| `Submission/IsotropicMass.lean` | “Scale monotonicity and Bobkov's maximum-mass property” introduces the two results. `gammaMass_mono_param` requires `0 < s ≤ s'`. `bobkov_maximum_mass` specifies positive scale and cites Proposition 4.3 of Regev and Stephens-Davidowitz. `isotropic_mass` cites their Theorem 4.2, identifies the volume-one case, and points to `Submission.MainStable.interior_minimizer_gamma_of_stable` for the Voronoi application. |
| `Submission/Poisson.lean` | `rho_gamma_psf` states Poisson summation for a full-rank lattice at positive scale and omits an ambiguous equation locator. |
| `Submission/ShapeDeriv.lean` | “Shape derivative along the affine position curve” locates the integrability premise at `t = 0` and the derivative domination in a neighborhood of zero. `Fd` describes the integrand, and the added docstring for `Fd'` describes its derivative in the path parameter. `mvec_one_add_lipschitz` bounds the displacement by the norm of the vector times the sum of the absolute matrix entries. |
| `Submission/StableClosure.lean` | Removes the detached comment before `cols_mem` about deriving a premise from stability via `norm_ge_one_of_stable`. |
| `Submission/Uncrossing.lean` | `det_sup_le_mul_of_primitive` specifies discreteness of `M₁`, `M₂` and their sum, in addition to the trivial intersection and primitivity in the sum. |
| `Submission/VoronoiMeasure.lean` | `finiteCellSum_le_integral` requires a nonnegative integrable function. `rho_le_three_halves_of_gamma_ge` specifies full rank and positive scale `s`. Its `2/3` lower bound is on the integral of `exp(-π‖x‖²)` over `s⁻¹ • V(ℒ)`. |

### Lattice projection, stability and auxiliary estimates

| File | Documentation changes |
| --- | --- |
| `Submission/Commons/Analysis/Asymptotics/growth_fderiv2_logLaplace.lean` | `integrable_exp_inner_gauss` states integrability on the ambient Euclidean space for `ε > 0`. |
| `Submission/Commons/Analysis/Gaussian/gaussian_kernel_partial_bounds.lean` | “An integrable Gaussian majorant for first and second partial derivatives of a scaled kernel” states the common majorant and the derivative orders in `gaussian_kernel_partial_bounds`. |
| `Submission/Commons/Analysis/GaussianMeasure/ou_hermite_eigenfunction.lean` | `gauss_shift_scale_integral` describes the Gaussian of mean `a` and standard deviation `s > 0`. “Unnormalized Gaussian integrals of Hermite polynomials” identifies the integrals used in `D`. |
| `Submission/Commons/Analysis/GaussianMeasure/second_moment_diagonal.lean` | “The second moment of the Gaussian `exp (-π‖x‖²)` in one coordinate” gives total mass one and centered coordinate variance `1/(2π)`. `second_moment_diagonal` states its moment for that density. |
| `Submission/Commons/Analysis/LogClaim/exp_neg_two_log_sq_add_lt_one.lean` | `exp_ge_sum_sub_rem` specifies a degree-nine Taylor polynomial and an order-ten error bound for `abs x ≤ 1`. |
| `Submission/Commons/Lattice/Counting/finite_sublattices_gram_le.lean` | `evalZ` evaluates integer basis coordinates in `Eu n`. `inL` uses a value in `Eu n` and a proof of membership in `L`. |
| `Submission/Commons/Lattice/Discrete/discreteTopology_quotLattice.lean` | The comments on `hyE` and `hbN_rel` in `discreteTopology_quotLattice` specify the coercions from `L0` through `ℒ` into `Coordinates n`. |
| `Submission/Commons/Lattice/Minkowski/minkowski_second_upper.lean` | “A successive-minima upper bound from lattice-point counting” identifies the counting argument. `tendsto_prodQ` requires positive minima and puts the divisor `N` inside each factor of the product. |
| `Submission/Commons/Lattice/Module/basis_extension_pure.lean` | `shiftFin` describes the function that adds `n0` to the index. `shiftFin_injective` states injectivity separately. |
| `Submission/Commons/Lattice/PoissonSummation/lattice_shifted_mass_le_rank.lean` | Local notation describes the real span, its coordinate space and the inclusion into the ambient space. The unused standalone definitions for the ambient space, span and coordinate space are absent. |
| `Submission/Commons/MeasureTheory/Real/exists_ucs_approx.lean` | `tendsto_toReal_of_le_ofReal` states the sequence comparison for `x n ≤ ENNReal.ofReal (r n)`, with `r` nonnegative and tending to zero. It concludes that `(x n).toReal` tends to zero. |
| `Submission/Disjointness.lean` | “Translate disjointness of the product Voronoi cell” names the discreteness of `Q` and the sum, orthogonality, and the spanning condition on `Q` in `voronoi_interior_disjoint`. `disjoint_image_transport` gives transfer from `D` to `C` along a surjective linear isometry that maps `C` onto `D`. |
| `Submission/LEllStar.lean` | `ellSq` integrates the squared gauge of `K` applied to `X x` against `μ m`. |
| `Submission/MainStable.lean` | `t` names the inverse Gaussian scale. `ball_half_scaled` states the preimage of the closed half-ball under scaling by `1/20` as the closed ball of radius ten. `boundary_factors_ge_two_thirds` names the boundary product bound directly. |
| `Submission/Prop72.lean` | The `gamma_stable` docstring gives the Voronoi Gaussian mass lower bound and locates the base cases and induction step. Its proof comment specifies strong induction on rank in the Euclidean coordinates of the sublattice and quotient. `RM_stable` gives the Gaussian lattice sum upper bound and identifies Poisson summation as the link. |
| `Submission/StableBoundary.lean` | “Gaussian mass at a stable boundary lattice” identifies the boundary relative to the space of determinant-one lattices. `boundary_gamma_of_primitive_det_one` specifies a stable full-rank host and a primitive determinant-one sublattice of rank in `[1,m)`. It identifies both the sublattice and its orthogonal quotient as stable. |
| `Submission/StableMinimizer.lean` | `exists_gamma_minimizing_seq` names the nonempty bounded-below set `gammaSet K hKd s` and gives the bound `sInf (gammaSet K hKd s) + 1/(n+1)` on the masses of the stable representatives in `K`. |

### Gaussian normalization, gauge bounds and low dimensions

| File | Documentation changes |
| --- | --- |
| `Submission/Commons/Analysis/Asymptotics/growth_fderiv_logLaplace.lean` | The proof comment in `growth_fderiv_logLaplace` puts the positive measure on the intersection of the centered ball with `A`. |
| `Submission/Commons/Analysis/Convex/exp_neg_integrable_of_convex_coercive.lean` | Two proof comments in `exp_neg_integrable_of_convex_coercive` identify the magnitudes of the chord slopes and where the chord lower bounds apply on the two tails. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_density_mean.lean` | `even_poincare_smooth_of_density_mean` describes the weighted `L²` approximation of even `C¹` targets of zero weighted mean with polynomial growth of their values and derivatives. The approximants are weighted Laplacians of smooth, compactly supported even functions. |
| `Submission/Commons/Analysis/GaussianMeasure/isFiniteMeasure_withDensity_exp_neg.lean` | `convexOn_le_fderiv` states the affine lower bound using the Fréchet derivative at zero. |
| `Submission/Commons/Analysis/GaussianMeasure/laplacian_weighted_comp_neg.lean` | `fderiv_neg_of_even` and `laplacian_weighted_comp_neg` specify total Fréchet derivatives. The commutation theorem assumes even `f` and puts the `C²` condition on `u`. |
| `Submission/Commons/Analysis/GaussianMeasure/memLp_weightedLaplacian_c2.lean` | `memLp_weightedLaplacian_c2` specifies a `C²` potential and a finite weighted measure. It drops the asserted polynomial growth premise on the derivative. |
| `Submission/Commons/Analysis/MeasureTheory/polar_integral_prod.lean` | `UnitSphere` is defined on a normed additive commutative group. |
| `Submission/Commons/Analysis/Sobolev/memSobolev_one_of_laplacian_memSobolev_neg_one.lean` | `fourierMultiplierCLM_add` requires temperate growth of both symbols for additivity. |
| `Submission/Commons/Analysis/SpecialFunctions/ball_volume_le.lean` | `ball_volume_le` connects the radius `r_m` to the lower bound on the dual ℓ-norm in Lemma 4.8 of Regev and Stephens-Davidowitz's arXiv version 6. The docstring gives the weak volume bound proved here. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/integral_norm_sq_toLpLin_gaussian.lean` | “The Gaussian second moment of `‖B x‖`” identifies the Gaussian by its density `exp(-π‖x‖²)`. |
| `Submission/Commons/GeometryOfNumbers/brunn_minkowski_add.lean` | `exists_isCompact_subset_measureReal_lt` specifies a measurable set of finite positive volume for inner approximation. |
| `Submission/Commons/Lattice/Determinant/gram_det_independent.lean` | “Gram-determinant independence of the chosen Z-basis of a lattice” gives the real cast of each integer entry in the change-of-basis matrix. `gram_of_f_eq_transpose_mul` states `Gram_f = Cᵀ * Gram_e * C`. |
| `Submission/Commons/Lattice/Module/generators_basis_of_finrank.lean` | `generators_basis_of_finrank` states integer linear independence for `r` generators of a free integer submodule of rank `r`. |
| `Submission/Commons/Lattice/SuccessiveMinima/Basic.lean` | `successiveMinimum` takes an integer submodule and uses the infimum of nonnegative radii of closed balls centered at zero. |
| `Submission/Commons/LinearAlgebra/Matrix/gram_det_eq_of_span_eq.lean` | `det_gram_eq_of_mul_right` states the ordinary Gram determinant identity with factor `(det P)^2` for `U = V * P`. |
| `Submission/Commons/Measure/Integral/integrable_pow_mul_exp_neg_norm_sq.lean` | `one_add_pow_mul_exp_neg_mul_sq_le` specifies a positive Gaussian decay coefficient `c` and `t ≥ 0`. |
| `Submission/Fix/IntegrableGaussianMulGauge.lean` | “Gaussian integrability of a gauge” states the set conditions for the norm domination of the gauge. `integrable_gaussian_mul_gauge_of_norm_le` applies to a continuous function of polynomial growth and a shifted Gaussian weight with positive decay coefficient. |
| `Submission/Fix/IntegrableMehlerSq.lean` | “Square integrability of Mehler averages” gives the set hypotheses of `integrable_mehler_sq`, the condition `ρ² < 1`, and the weight `exp(-‖x‖²/2)`. |
| `Submission/Fix/MemLpGaugeHermiteSum.lean` | “Gaussian square integrability of the gauge of a Hermite sum” gives the set hypotheses of `memLp_gauge_hermite_sum` and the weight `exp(-‖x‖²/2)`. A proof comment explains that the proof does not use the stated von Neumann boundedness premise. |
| `Submission/GaussIsoperimetricViaEhrhard.lean` | `dens` identifies its Gaussian by the formula `exp(-π‖x‖²)`. |
| `Submission/GaussianChaos.lean` | “Orthogonality of finite Hermite sums” identifies `μ N` as the centered Gaussian probability measure of covariance `I` multiplied by `(2π)^(N/2)`. |
| `Submission/GaussianMeasure.lean` | “Gaussian mass on a finite-dimensional Euclidean space” and `gammaMass` give the density `exp(-π‖x‖²)` and integrate it over the preimage under scaling. |
| `Submission/Intrinsic.lean` | `isometry_translate_disjoint` specifies a linear isometric equivalence for transfer from the image lattice to the source. |
| `Submission/KConvexGauge.lean` | “First-chaos projection bound in the gauge of `K`” explains that `kconvex_gauge` applies `kconvex_scalar` to measurable maximizing fields in the polar of `K`. It cites Theorem 2.5 of Pisier's *The Volume of Convex Bodies and Banach Space Geometry* for the Gaussian projection bound. |
| `Submission/OneDim.lean` | “The `n = 0` and `n = 1` cases of the Reverse Minkowski theorem” credits Regev and Stephens-Davidowitz for the dimension-one result. `rho_le_three_halves_n1` gives the full-rank bound at scale `1/20` under the sublattice determinant condition. `theorem_1_2_n0` gives mass one at `t = 20`. `theorem_1_2_n1` gives the scale using `t = 10 (log 1 + 2) = 20` under the determinant condition. `theorem_1_2_small` states the common bound in dimensions zero and one. |
| `Submission/StableLattices.lean` | `half_ball_subset_voronoi_of_stable` states inclusion of the closed half-ball centered at zero. The note citing `rho_le_three_halves_of_gamma_ge` specifies full rank and positive scale for the comparison from Voronoi mass at least `2/3` to a lattice sum at most `3/2`. |
| `Submission/Voronoi.lean` | `voronoi` takes an integer submodule of a real inner-product space. |

### Statement credits, Hermite formulas and conventions

| File | Documentation changes |
| --- | --- |
| `ChallengeDeps.lean` | “Definitions for the reverse Minkowski theorem” traces `ReverseMinkowski.ρ`, `ReverseMinkowski.B` and `ReverseMinkowski.determinant` through LeanEval to the AnnalsChallenge source. It reproduces the AnnalsChallenge file's copyright notice and points to `NOTICE` for the LeanEval copyright. |
| `Submission.lean` | “The reverse Minkowski theorem” credits Hristova's AnnalsChallenge statement, identifies `theorem_1_2` in LeanEval, and points to `NOTICE` for the LeanEval copyright. |
| `Submission/Commons/Analysis/GaussianMeasure/hermite_derivative.lean` | `hermite_derivative_poly` gives the derivative `m · He_{m-1}` for `m > 0` and zero in degree zero. |
| `Submission/Commons/Analysis/GaussianMeasure/multivariate_hermite_orthogonal.lean` | `integral_prod_gaussian_volume` explains the product factorization for integrable coordinate factors with the Gaussian weight. For arbitrary factors, Lean's total Bochner integral gives zero to a nonintegrable integrand. |
| `Submission/Commons/Analysis/GaussianMeasure/ou_multivariate_hermite_eigenfunction.lean` | `integral_euclideanSpace_prod_coord_real` explains the unweighted product factorization for integrable coordinate functions and gives the same convention for arbitrary functions. |
| `Submission/Commons/Analysis/InnerProductSpace/fderiv_fderiv_comp_linearIsometryEquiv.lean` | `fderiv_fderiv_comp_linearIsometryEquiv` specifies `C²` regularity and gives the second derivative at the image point on the two image directions. |
| `Submission/Commons/Analysis/Measure/integral_smul_add_eq.lean` | `integral_smul_add_eq` states the substitution at positive scale for arbitrary `f` using the total Bochner integral. |
| `Submission/TFacts.lean` | `log_nat_nonneg` states nonnegativity of the real logarithm of a natural number and records `Real.log 0 = 0`. |

### Domains, conventions and source locators

| File | Documentation changes |
| --- | --- |
| `ChallengeDeps.lean` | The module header adds the article DOI. |
| `Submission.lean` | The module header adds the DOI and explains the dimension-zero scale. |
| `Submission/BConjDiagonal.lean` | `408` identifies the test product made integrable by local integrability of `g`. |
| `Submission/Boundary.lean` | `397` State the discrete stable submodule hypothesis and the two mass scales. |
| `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | The top notice records the use of `EuclideanSpace.real_norm_sq_eq` in `iso_ft_sqNormId`. `box_integral_tsum` states termwise integrability and summability of the norm integrals. `integrable_box_term` identifies the Fourier factor, Gaussian translate and invertible matrix. |
| `Submission/Commons/Analysis/Gaussian/gaussian_kernel_partial_bounds.lean` | `10` Name the kernel and distinguish the second spatial derivative from its positive majorant. |
| `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean` | `51, 171` Identify the ball decomposition and the tail bound. |
| `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | `51, 493` Name the diagonal inequality and resolve its attribution. |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | `grad_add` requires differentiability for gradient additivity. `integrable_mul_exp_neg_potGrowth` states the regularity needed by the integrability lemma. `contDiff_condMean` states the smoothness and growth hypotheses for the conditional mean. `growth_fderiv_penalized` gives both directional derivative bounds. `integral_gaussian_translate_eq` locates translation invariance in the whole-space integral. `indicator_tendsto_of_mem_interior` makes convergence pointwise in `z`. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean` | The continuity heading names the heat-flow results up to time zero. Borell's heat-flow section gives the hypotheses for nonnegativity. `Bmix` and `EhrV` identify where `gphi` gives the Gaussian quantile. `supconv_le_one_sub` gives the mixing and cutoff ranges. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | `14, 412` Give the Gaussian density explicitly. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_density_mean.lean` | The declaration docstring states the potential hypotheses and puts the zero-mean condition on the approximation targets. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | `24` Summarize the weighted range approximation and energy premises. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_truncated_of_smooth.lean` | `18, 440` State regularity and polynomial growth in the whole-space premise. |
| `Submission/Commons/Analysis/GaussianMeasure/multivariate_hermite_orthogonal.lean` | `10` Summarize product integration and Hermite orthogonality. |
| `Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean` | `263` State compactness, initial containment, and the contact inequality. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/integral_norm_sq_toLpLin_gaussian.lean` | The header and declaration docstring specify a real `m × m` matrix. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/lewis_ellNorm_max.lean` | `lewis_ellNorm_max` records trace equality at the maximizer. |
| `Submission/Commons/Lattice/Counting/finite_sublattices_gram_le.lean` | `268, 309` State the coordinate determinant bound and the finiteness result. |
| `Submission/Commons/Lattice/Counting/lattice_count_int.lean` | `1` Describe the specific premise changes recorded by the local notice. |
| `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean` | `135` State how half-integer ties round. |
| `Submission/Commons/Lattice/Minkowski/flag_basis.lean` | `27, 257` Specify the discrete lattice, real independence, and `Fin m` basis. |
| `Submission/Commons/Lattice/SuccessiveMinima/Basic.lean` | `13, 167` Require an admissible radius for the lower bound. |
| `Submission/Cvp.lean` | The top notice records replacing `simpa` with `simp` in `psi_eq_of_voronoi_interior`. `setIntegral_eq_interior_of_null_boundary` specifies the null boundary set. `setIntegral_eq_tsum_pieces` requires integrability for the decomposition over open Voronoi pieces. |
| `Submission/Disjointness.lean` | `voronoi_interior_disjoint` states the discreteness conditions and identifies the interior and nonzero translates. |
| `Submission/EllEllStar.lean` | The top notice records removing the direct `Mathlib` import. `sSup_inner_image_mul_eq` and `integral_sSup_inner_eq` state boundedness and origin symmetry for support identities. `ellSq_smul_of_nonneg` states nonnegative scaling for homogeneity. |
| `Submission/EpsVoronoi.lean` | `95, 142, 572` Give the radius bounds and the displacement hypothesis. |
| `Submission/Filtration.lean` | `ExtremalPair` explains equal ranks and failure of inclusion. `scaled_quot_subdet_ge_one` states primitivity and strict rank increase for quotient scaling. `segSlope` gives the zero value outside the segment range. |
| `Submission/Fix/HermiteProductDenseL2.lean` | `271` Give the unnormalized Gaussian weight. |
| `Submission/FundBody.lean` | The top notice records removing the direct imports of `Mathlib` and `Submission.VoronoiMeasure`. The comment above `scaled_measurable` identifies the scaling preimage. |
| `Submission/GaussianChaos.lean` | `100`, `108` and `142` identify the Euclidean codomain of the Hermite sums. |
| `Submission/Isotropic.lean` | `241` states the absolute-value bound. `336` identifies the two integrals being compared. `1020` gives the reciprocal lattice scale. |
| `Submission/IsotropicMass.lean` | `134, 199, 274, 286, 563` Correct the half-log, the derivative and proof route, the source numbering, and the distinct scales. |
| `Submission/KConvex.lean` | `454, 475, 531` Use gauge terminology and state the comparison and test-field hypotheses. |
| `Submission/KConvexGauge.lean` | The header and `kconvex_gauge` state the two-sided comparison by a linear equivalence, with `d ≥ 1`. |
| `Submission/MainStable.lean` | The header, `t`, and `t_pos` clarify the inverse scale and its value of `20` at dimension zero. |
| `Submission/OneDim.lean` | `theorem_1_2_small` gives the scale `1/20` in both dimensions. |
| `Submission/Poisson.lean` | `24, 374` Trace the integer-inner-product test and the imported dual reindexing. |
| `Submission/Prop72.lean` | `gamma_stable` and `RM_stable` give the dimension-zero scale. `theorem_1_2_large` states its full-rank and discreteness conditions and its scope in every dimension. |
| `Submission/QuotientLattice.lean` | The module header summarizes projection, discreteness and mass. `supMod` denotes the internal sum. |
| `Submission/SameGrad.lean` | The top notice records removing the direct imports of `Mathlib` and `Submission.Cvp`. `integral_eq_of_periodic`, `dist_sq_integral_eq_of_fundamentalDomain` and `cell_dist_integral_image_eq` give the set-integral convention for nonintegrable functions. `shapeH_curve_eq` keeps the matrix deformation in the Gaussian exponent. |
| `Submission/ShapeDeriv.lean` | `33, 406, 428, 485` State dimension and measurability premises. Distinguish the fixed-domain derivative from the image integral. |
| `Submission/StableBoundary.lean` | `25, 145` State the conditional bounds and the factor and host scales. |
| `Submission/StableClosure.lean` | `280, 311, 472, 505, 525` Replace unexplained proof labels with mathematical descriptions. |
| `Submission/StableOpen.lean` | `478` State the uniform Gram bound and its perturbation range. |
| `Submission/Uncrossing.lean` | `486` Resolve the determinant inequality citation. |
| `Submission/VoronoiMeasure.lean` | `26, 226, 569` Specify coverage, null overlap, and the mass bound’s source and scale. The comment on `rho_le_three_halves_of_gamma_ge` gives the density of the rescaled cell explicitly. |

## Pruned copy used by the supplement

The copy includes the declarations and imports used by the supplement.
The omitted declarations are listed below. Modified files carry notices
for the Lean 4.36 port, the proof selection and the proof changes.

### Local source changes for seven retained modules

These files use `module`, public imports and an exposed public section.
Each file carries a supplement modification notice and the Lean 4.36.0 port credit.

| File | Local source changes |
| --- | --- |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | The file drops `Mathlib` and four imports under `Submission.Commons.Analysis` (`Convex.convex_potential_one_dim_poincare`, `Convex.logconcave_marginal_prod`, `Convex.deriv2_nonneg_of_convexOn_real` and `Calculus.fderiv_comp_toLp_prod`). It imports the shared integral estimate directly. The retained proofs omit unused hypotheses and redundant steps. See the shared proofs and declaration inventory below. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean` | The file drops `Mathlib.Analysis.Calculus.DerivativeTest`, `Mathlib.Order.CompletePartialOrder`, `Submission.Commons.Analysis.Calculus.localMin_second_deriv_nonneg` and `Submission.Commons.MeasureTheory.Real.staircase_pointwise_bounds`. The proof uses the Minkowski section estimate for `0 < lam < 1`. The time bounds are given below. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/lewis_ellNorm_max.lean` | The port adds `open scoped Pointwise`. The proof of `hasDerivAt_det_one_add_smul` uses `ite_eq_left` and `ite_eq_right` in place of `if_pos` and `if_neg`. The file drops the imports of `Mathlib` and `Submission.Commons.GeometryOfNumbers.minkowski_polar_lower`. The squared-gauge integrability proof uses `Commons.Measure.Integral.integrable_norm_sq_mul_exp_neg_pi` in place of `Commons.GeometryOfNumbers.integrable_norm_sq_exp_pi`. `continuous_ellSqGauss` and its call to `continuousOn_integral_gauge_sq_gaussian` omit compactness. `lewis_ellNorm_max` omits origin symmetry. The unused-variable linter setting comes from upstream. |
| `Submission/Commons/Lattice/Gaussian/orthFam_mass_prod.lean` | The file omits the upstream `set_option maxHeartbeats 0` directive and compiles within Lean's default heartbeat limit. |
| `Submission/Filtration.lean` | The file drops the `Mathlib` import and imports `finrank_sup_add_finrank_inf_eq_of_discrete` for the rank identity. It uses the shared `Commons.Lattice.Discrete.discreteTopology_of_le`, replaces `simpa` with `simp` in `discrete_smulLattice_inst`, `stable_sup_fin`, `inf_eq_bot_of_orthogonal` and `le_interLattice_of_primitive`, prefixes the unused existential binder `_hMle` and omits `hdM'` from `simp [hM'le]` in `exists_det_minimizer_rank`, and drops the unused `hx` binding in `extremal_vtx_consecutive`. `quotScale` drops `[DiscreteTopology ℒ']` and `[DiscreteTopology ℒ]` while keeping `[DiscreteTopology ↥(quotLattice ℒ (realSpan ℒ'))]`. `det_intermediate_mul` drops the discreteness instances for the host and the entire quotient. `in_cand_of_det_le` drops the ambient lattice, its discreteness and the inclusion in it. `reflect_above_line` drops `c < r` and `r < d`. `uncrossing_log` drops the host discreteness instance. `detMinimizer_rank_sup_gt` drops `[DiscreteTopology M']` and `Module.finrank ℤ M' ≤ r`. |
| `Submission/QuotientLattice.lean` | `prim_proj_zero` drops the ambient lattice parameter and `Primitive ℒ' ℒ`. `cosetTo` drops `S = realSpan ℒ'`. `discrete_quotLattice` drops `[DiscreteTopology ℒ']`. `finrank_le_of_le` drops the two freeness instances and `[Module.Finite ℤ ℒ']`. The file uses `ReverseMinkowski.ρ` directly. The import changes are given below. |
| `Submission/ShapeDeriv.lean` | The file omits the upstream `set_option maxHeartbeats 0` directive and compiles within Lean's default heartbeat limit. See the shared definitions and declaration inventory below for the pruned declarations. |

### Shared imports and hypotheses

`Submission/SubLattice.lean` imports the linear independence theorem it uses.
The retained proof helpers also omit
unused premises and section instances. The uniform bound on lattice
coefficients allows any real radius. Its Voronoi-cell application uses
two nonnegative radii. The Brascamp–Lieb helper omits an
unused pointwise bound at the fixed slice height `y₀`.
The Mehler integrability and contraction arguments share
`mehler_square_integrable_and_le` in
`Submission/Commons/Analysis/GaussianMeasure/mehler_operator_contraction_l2.lean`.
`Submission/KConvexL2.lean` uses one square-integrability proof for each
Gaussian coordinate. The Urysohn and bounded basis files reuse the
imported bounds for support functions and Euclidean dimension.
In the Ehrhard argument, the negative spatial tail estimate,
`heatFlow_uniform_small`, and `EhrV_inf` allow every real terminal time
`T` with time in the interval [0,T]. This interval contains only zero at
`T = 0` and is empty for negative `T`. The parabolic minimum principle
keeps its positive terminal-time domain.

`Submission/Commons/Analysis/GaussianMeasure/l2_cauchy_schwarz_grad.lean`
retains the upstream theorem `Commons.Analysis.GaussianMeasure.weighted_cauchy_schwarz`
and supplies `Commons.Analysis.GaussianMeasure.sq_integral_mul_le_integral_sq_mul_meas`.
`Submission/BConjDiagonal.lean` uses the first theorem. The Brascamp–Lieb proofs use
the second. The Mehler contraction module imports the file and uses the second theorem
in `mehler_square_integrable_and_le`. The square-integrability proof in
`Submission/Fix/IntegrableMehlerSq.lean` imports the contraction module and uses
that shared Mehler lemma. The distinct upstream theorem
`Commons.Analysis.GaussianMeasure.l2_cauchy_schwarz_grad` is omitted.

The Gaussian coordinate moments use the existing quadratic-moment theorem.
The remaining Gaussian integrability calls use the general Gaussian theorem.
The following repeated import lines are omitted.

| File | Imported modules whose repeated lines were removed |
| --- | --- |
| `Submission/QuotientLattice.lean` | `Submission.Commons.LinearAlgebra.Projection.linearIndependent_proj_complement`, `Submission.Commons.LinearAlgebra.Independence.linearIndependent_of_ambient` |
| `Submission/KConvex.lean` | `Submission.Commons.GeometryOfNumbers.EllNorm.sSup_inner_image_eq_gauge_polar` |
| `Submission/Uncrossing.lean` | `Submission.Commons.LinearAlgebra.Matrix.det_mono_posSemidef_sub`, `Submission.Commons.Analysis.InnerProductSpace.gram_sub_gram_of_contraction` |

`Submission/QuotientLattice.lean` also drops the imports of `Mathlib`,
`Submission.Poisson`, `Submission.VoronoiMeasure`,
`Submission.Commons.Lattice.PoissonSummation.lattice_psf` and
`Submission.Commons.Lattice.Module.basis_extension_pure`. Neither of the two
repeated imports for this file appears in the retained module.

`Submission.StableOpen` imports the full-rank criterion directly
from `Submission.MainStable`. The reflection proof in
`Submission/Commons/Analysis/GaussianMeasure/laplacian_weighted_comp_neg.lean`
omits the Borel-space import and its namespace opening.
`Submission.BConjDiagonal` obtains those definitions through its
measurable Lp imports.

The upstream licence, applicable attribution notices, and copyright headers are preserved.

The selection checks compiled theorem types and proof values,
elaborated source references, typeclass instances and simplifier
registrations. It retains declarations that supply attributes or that
the proof or verification sources still reference.

The removals below are relative to the Lean 4.36 port described above.
The original upstream source still comes from the two commits listed
above.

### Shared definitions and proofs

- Local notation for `EuclideanSpace ℝ (Fin n)` replaces
  `Commons.Analysis.Fourier.EuE`, `Commons.Analysis.GaussianMeasure.E`,
  `Commons.Lattice.Counting.Eu`, `Commons.Lattice.Determinant.Eu`,
  `Commons.Lattice.Discrete.E`, `Commons.Lattice.Minkowski.EuBB`,
  `Commons.Lattice.Minkowski.bbbr.EuBB`, `Commons.Lattice.PoissonSummation.Eu`,
  `Commons.Lattice.PoissonSummation.lmassE` and `Commons.Lattice.PoissonSummation.lsmE`.
  The shifted-mass proof uses local notation for the real span in place
  of `Commons.Lattice.PoissonSummation.lsmSpan`.
- `Submission.Poisson.rhoVal` and `Submission.QuotientLattice.mass` use
  `ReverseMinkowski.ρ` directly. `Submission.Poisson.IsInt` uses
  `Commons.Lattice.PoissonSummation.IntZ` directly.
- `Submission.ShapeDeriv.fA` is replaced by `Submission.ShapeDeriv.mvec`.
  `Submission.StableOpen.csMatℤ` is replaced by
  `Commons.Lattice.Counting.famMatrix`.
- The Hermite integral proof uses `hermMulti` in place of `hermPoly`.
  `ehrhard_inequality_one_convex.lean` uses the existing `gaussMeasure`
  in place of the removed `gauss1`, and renames `integral_gauss1` to
  `integral_gauss_density`, proved from `gaussMeasure_integral`.
- The full-rank criterion and the transport proof use
  `Commons.Lattice.Discrete.finrank_span_eq_finrank`. The alias theorem
  `Submission.Transport.realSpan_finrank` is removed.
- The Brascamp–Lieb proof uses the measure-parametric
  `Commons.Analysis.GaussianMeasure.sq_integral_mul_le_integral_sq_mul_meas`
  with Lebesgue measure. The real-only duplicate file and theorem
  `Submission/Commons/Analysis/Integral/sq_integral_mul_le_integral_sq_mul.lean`
  and `Commons.Analysis.Integral.sq_integral_mul_le_integral_sq_mul` are omitted.
- The real-valued local mollification estimate follows from the
  vector-valued estimate by an isometric inclusion. The private lemma
  `norm_sq_ofReal_cast_local` is omitted.
- `Submission.Filtration.hull_of_minimizers` is omitted. The proofs using
  `lmassCoordFun_apply` and `pre_zero` use those equations by definition.

The hypotheses on volume positivity, integrability, convexity,
differentiability, parity, derivative growth and the upper bound on the
deleted vertex index are omitted where the proofs do not use them. The
affected declarations are `growth_fderiv2_logLaplace`,
`brascamp_lieb_one_dim_sharp`, `fderiv_moll_weakGrad`,
`fderiv_mollS_weakGrad`, `ehrhard_inequality_one_convex`,
`even_poincare_smooth_of_range_dense`, `even_poincare_smooth_of_density_mean`,
`laplacian_weighted_comp_neg`, `memLp_weightedLaplacian_c2`,
`integral_smul_add_eq`, `delChain`, `delChain_lt`, `delChain_ge`,
`segBelow_del_before` and `segBelow_del_after`.

The diagonal change of variables for an arbitrary integrand is proved in
`Submission/Commons/Analysis/GaussianMeasure/integral_diag_image.lean`.
The Gaussian formula is an instance of it, and the even Poincaré proof
imports the same formula. The diagonal map, injectivity and norm identities
are defined in the same file.

The vector mollification proof keeps `lintegral_ofReal_eq_one` and imports
`map_sub_prod_absolutelyContinuous` from its renamed module.
The upstream file
`Submission/Commons/Analysis/Convolution/aemeasurable_uncurry_ofReal_mul_enorm_sq.lean`
is retained at
`Submission/Commons/Analysis/Convolution/map_sub_prod_absolutelyContinuous.lean`.
The unused complex-scalar route is omitted. This removes
`tendsto_lintegral_convolution_sub_sq.lean`, `enorm_convolution_sub_le.lean`,
and the theorem `aemeasurable_uncurry_ofReal_mul_enorm_sq` from the renamed file.
The omitted declarations in the two removed files are
`ofReal_norm_sq_eq`, `tendsto_lintegral_translate_sub`,
`tendsto_lintegral_convolution_sub_sq`, `lintegral_enorm_rpow_two_lt_top`,
`ae_lintegral_enorm_mul_enorm_rpow_two_lt_top`,
`ae_integrable_smul_convolution` and `enorm_convolution_sub_le`.
The scalar mollification proof imports the integral identity for linear
isometries, and the weighted energy proof imports its bump function,
derivative and dual space facts directly.

The shifted Gaussian mass proof uses `coord_latticeComb` and
`normSq_latticeComb` from the lattice Poisson proof. It omits
`lmass_coord_of_basis`, `lmassCoordFun` and `lmass_norm_sq`.
The shifted sum and the Hermite norm formula use
`EuclideanSpace.real_norm_sq_eq` in place of `lmass_norm_sq_sum_sq`
and `norm_sq_eq_sum_sq`.

The bounded basis and quotient proofs share
`Commons.Lattice.Discrete.fullrank_finrank` and `proj_orth_eq_zero_of_mem`.
This removes `Submission.QuotientLattice.fullrank_finrank`,
`finrank_lattice_euclid`, `starProjection_orthogonal_eq_zero_of_mem`
and `proj_orth_eq_zero_of_mem'` from their original locations.
`Submission.StableOpen` drops the import of `Submission.Transport`.
The unused `rho_eq_ambient_sum`, `continuous_gradF`,
`integrable_condMean_mul_sliceMass` and `integrable_condMean_mul_exp_neg_marg`
are omitted.

The subtraction pushforward proof imports `Mathlib.MeasureTheory.Measure.Haar.OfBasis`.
It drops the C-star, measurable `Lp`, and integrability imports.
`Submission.VoronoiMeasure` drops the import of `ChallengeDeps`.

The Fourier, pure-sublattice, and integer-sublattice counts use local notation for coordinate functions
in place of `Commons.Analysis.Fourier.ZpowSummableGaussMatrix.E` and
`Commons.Lattice.Counting.E` and `Q`. The filtration uses
`Commons.Geometry.LowerHull.chord` in place of `Submission.Filtration.chordv`.

The Gaussian analysis uses one coordinate domination proof for the
local and fundamental boxes in `gaussian_psf_core.lean`. The five
estimates in `gaussian_kernel_partial_bounds.lean` use one bound for
two monomials times the Gaussian. The helpers `one_le_w`, `sq_le_w`,
`pow4_le_w` and `abs_le_w` are omitted.

In `brascamp_lieb_truncated.lean`, the inverse Hessian uses the inverse
family continuity theorem. The two limits of the slice mass use the
same Gaussian comparison. Reflection of the argument gives the
negative Gaussian tail from the positive tail. The two growth
transfer lemmas share the power bound for the norm after applying
`WithLp.toLp`.

The left half-line integral in `integrableOn_deriv2_exp_neg_div_sq.lean`
uses reflection and the right half-line theorem. Its direct proofs of
the derivative, integral bound and convergence are omitted. The file
imports the right half-line theorem, the derivative rule for
reflection and the measure-preserving reflection of Lebesgue measure.

In `Submission/Poisson.lean`, the covolume formula uses
`abs_det_reindexed_eq_det`. The latter omits its unused construction
of the coordinate matrix from a reindexed basis.

The Fourier files share `Commons.Analysis.Fourier.intToReal` in
`zpow_summable_gauss_matrix.lean`. The specialized definition
`Commons.Analysis.Fourier.ZpowSummableGaussMatrix.intVec` is omitted.
The shifted mass proof uses local notation in place of
`Commons.Lattice.PoissonSummation.lsmCoord`.

The shared `WithLp.toLp` norm bound omits the inner product instance.
The two polar integrals use one proof for positively homogeneous
functions. The interior Voronoi proof uses one ball argument after
bounding the slack in each lattice constraint. The distance and
integrand oscillation proofs share the norm bound for the scaled
Voronoi cell. The trace-zero argument uses symmetry under scaling
and subtraction in place of entrywise proofs for the two matrices.

### Excluded upstream files

These 34 upstream proof files have no counterpart in the supplement.
The renamed convolution file is listed above.

- `Submission/Commons/Analysis/Calculus/FDeriv/hessianWithin_eq_hessian.lean`
- `Submission/Commons/Analysis/Calculus/fderiv_comp_toLp_prod.lean`
- `Submission/Commons/Analysis/Calculus/localMin_second_deriv_nonneg.lean`
- `Submission/Commons/Analysis/Convex/convex_mollification_exists.lean`
- `Submission/Commons/Analysis/Convex/convex_potential_one_dim_poincare.lean`
- `Submission/Commons/Analysis/Convex/logconcave_marginal_prod.lean`
- `Submission/Commons/Analysis/Convolution/contDiff_integral_smul_sub.lean`
- `Submission/Commons/Analysis/Convolution/enorm_convolution_sub_le.lean`
- `Submission/Commons/Analysis/Convolution/tendsto_lintegral_convolution_sub_sq.lean`
- `Submission/Commons/Analysis/Gaussian/euclidean_gaussian_integral_pi.lean`
- `Submission/Commons/Analysis/GaussianMeasure/gaussian_ball_quantile_asymptotic.lean`
- `Submission/Commons/Analysis/GaussianMeasure/integral_gauge_sq_exp_pi_eq.lean`
- `Submission/Commons/Analysis/InnerProductSpace/exteriorPower_norm_wedge_le_prod.lean`
- `Submission/Commons/Analysis/InnerProductSpace/norm_iMulti_orthonormal.lean`
- `Submission/Commons/Analysis/InnerProductSpace/weighted_cauchy_schwarz.lean`
- `Submission/Commons/Analysis/Integral/sq_integral_mul_le_integral_sq_mul.lean`
- `Submission/Commons/Analysis/MeasureTheory/lintegral_ofReal_le_of_tendsto_of_nonneg.lean`
- `Submission/Commons/Analysis/Sobolev/integral_heatKernel_conv_mul_self.lean`
- `Submission/Commons/Geometry/Convex/john_frame.lean`
- `Submission/Commons/GroupTheory/Hopfian/finite_addSubgroups_of_index_le.lean`
- `Submission/Commons/Lattice/Counting/card_inter_closedBall_tendsto.lean`
- `Submission/Commons/Lattice/Counting/finite_sublattices_int.lean`
- `Submission/Commons/Lattice/Minkowski/ball_packing.lean`
- `Submission/Commons/Lattice/Minkowski/closedBall_packing.lean`
- `Submission/Commons/Lattice/Minkowski/covol_span_wedge.lean`
- `Submission/Commons/Lattice/Minkowski/covolume_eq_of_eq.lean`
- `Submission/Commons/Lattice/Minkowski/covolume_le_covolume_of_le.lean`
- `Submission/Commons/Lattice/Minkowski/lower_product_bound.lean`
- `Submission/Commons/LinearAlgebra/ExteriorPower/iMulti_det_smul.lean`
- `Submission/Commons/Measure/Integral/integrable_exp_neg_mul_sq_norm_scaled.lean`
- `Submission/GaugeNormed.lean`
- `Submission/GaussIsoperimetricBlowup.lean`
- `Submission/Helpers.lean`
- `Submission/TailBounds.lean`

### Excluded upstream declarations

This list gives 553 removals. The two sections that follow give
63 consolidations and one declaration made local. Together they
record 617 source removals. Entries give the original source file
and qualified name. They mark visibility where it distinguishes
declarations.

- `Submission/BConjDiagonal.lean`
  - `Commons.Analysis.GaussianMeasure.BCD.cplxF`
  - `Commons.Analysis.GaussianMeasure.BCD.cplxF_apply`
  - `Commons.Analysis.GaussianMeasure.BCD.cut_le_one`
  - `Commons.Analysis.GaussianMeasure.BCD.cut_tendsto`
  - `Commons.Analysis.GaussianMeasure.BCD.cut_zero`
  - `Commons.Analysis.GaussianMeasure.BCD.fderiv_cplxF`
  - `Commons.Analysis.GaussianMeasure.BCD.laplacian_cplxF`
  - `Commons.Analysis.GaussianMeasure.BCD.memLp_gmu_integrable`
  - `Commons.Analysis.GaussianMeasure.BCD.sum_fderiv_mul_eq_inner`
- `Submission/CellGamma.lean`
  - `Submission.CellGamma.box_mem_nhds`
  - `Submission.CellGamma.continuousAt_gammaMass_of_matrix`
  - `Submission.CellGamma.gammaMass_tendsto_of_lattices`
  - `Submission.CellGamma.stable_seq_repr_in_compact`
- `Submission/CellTransport.lean`
  - `voronoi_cylinder`