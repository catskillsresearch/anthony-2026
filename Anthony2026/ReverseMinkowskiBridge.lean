module

public import Anthony2026.ApproximationProfile
public import Submission
public import Submission.Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bridge from Vendored Regev–Stephens-Davidowitz Theorem 1.2 to `ReverseMinkowskiHypothesis`

This module discharges `ReverseMinkowskiHypothesis` (Node H3a, previously an explicit
hypothesis in Section 3, the formal-ball bridge, and the approximation-profile tree)
outright by bridging to `Submission.theorem_1_2` in the vendored `annals_reverse_minkowski`
library (Regev & Stephens-Davidowitz, *Annals of Mathematics* 199(1), 2024, Theorem 1.2).

## Exact constant match
`Submission.theorem_1_2` proves that for any full-rank `ℤ`-lattice
`ℒ ≤ EuclideanSpace ℝ (Fin r)` whose sublattices all satisfy `ReverseMinkowski.determinant ℒ' ≥ 1`,
the Gaussian mass at scale `1 / t` with `t = 10 * (Real.log r + 2)` satisfies
`ReverseMinkowski.ρ (1 / t) ℒ ≤ 3 / 2`.
Separating the zero vector (which contributes `1`) gives
`∑ v ∈ F, exp (-π * t² * ‖v‖²) ≤ 1 / 2` for every finite set `F ⊆ ℒ \ {0}`.
Rescaling a rank-`r` lattice `Λ ≤ IntFun n` by `Δ⁻¹` and mapping its real span
isometrically onto `EuclideanSpace ℝ (Fin r)` matches every constant (`10`, `2`, `π`, `1 / 2`)
and every determinant hypothesis of `ReverseMinkowskiHypothesis` verbatim.

## Unconditional theorems
All earlier conditional theorems taking `(hRM : ReverseMinkowskiHypothesis)` are preserved
unchanged; this module adds unconditional counterparts:
- `reverseMinkowskiHypothesis`
- `lemma_weighted_unconditional`
- `tendsto_prob_detDeg_le_upperDeg_unconditional`
- `location_bounds_unconditional`
- `thm_A_unconditional`
- `cor_gap_unconditional`
- `thm_A_formalBall_unconditional`
- `thm_A_approximationProfile_unconditional`
- `rmShortVectors_sum_le`
- `subthresholdLatticeTheta_of_tail`
- `thm_approximationProfile_lower_of_tail`
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter

private lemma inner_toLp_eq_dotR {n : ℕ} (u v : RealFun n) :
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Cube n))
            (WithLp.toLp 2 v : EuclideanSpace ℝ (Cube n)) = dotR u v := by
  rw [PiLp.inner_apply]
  unfold dotR
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_comm]

private lemma normSqR_intToReal_ge_one {n : ℕ} {v : IntFun n} (hv : v ≠ 0) :
    1 ≤ normSqR (intToReal n v) := by
  have hex : ∃ x : Cube n, v x ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  have h1 : (1 : ℝ) ≤ (v x₀ : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |v x₀| := Int.one_le_abs hx₀
    have hsq : (1 : ℤ) ≤ v x₀ * v x₀ := by
      have : |v x₀| * |v x₀| = v x₀ * v x₀ := abs_mul_abs_self (v x₀)
      nlinarith
    have hsqR : (1 : ℝ) ≤ (v x₀ : ℝ) * (v x₀ : ℝ) := by exact_mod_cast hsq
    linarith [sq (v x₀ : ℝ)]
  unfold normSqR dotR intToReal
  have hterm : (v x₀ : ℝ) * (v x₀ : ℝ) ≤ ∑ x : Cube n, (v x : ℝ) * (v x : ℝ) :=
    Finset.single_le_sum (f := fun x : Cube n => (v x : ℝ) * (v x : ℝ))
      (fun x _ => mul_self_nonneg _) (Finset.mem_univ x₀)
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  linarith [sq (v x₀ : ℝ)]

private lemma discreteTopology_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ y : L, y ≠ 0 → c ≤ ‖(y : E)‖) : DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hball : ({(0 : L)} : Set L) = Subtype.val ⁻¹' Metric.ball (0 : E) c := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro rfl; simpa using hc
    · intro hlt
      by_contra hne
      linarith [hsep y hne]
  rw [hball]
  exact Metric.isOpen_ball.preimage continuous_subtypeVal

private lemma gramMatrix_eq_B_transpose_mul_B {r : ℕ}
    (ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology ℒ'] :
    ((ReverseMinkowski.B ℒ').transpose * ReverseMinkowski.B ℒ') =
      Matrix.of (fun i j : Fin (Module.finrank ℤ ℒ') =>
        inner ℝ ((Module.finBasis ℤ ℒ' i : ℒ') : EuclideanSpace ℝ (Fin r))
                ((Module.finBasis ℤ ℒ' j : ℒ') : EuclideanSpace ℝ (Fin r))) := by
  ext i j
  simp only [Matrix.mul_apply, ReverseMinkowski.B, Matrix.transpose_transpose,
    Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Scaled `ℤ`-linear embedding `v ↦ Δ⁻¹ • intToReal n v` into `EuclideanSpace ℝ (Cube n)`. -/
private noncomputable def scaledEmbed (n : ℕ) (Δ : ℝ) :
    IntFun n →ₗ[ℤ] EuclideanSpace ℝ (Cube n) where
  toFun v := Δ⁻¹ • (WithLp.toLp 2 (intToReal n v) : EuclideanSpace ℝ (Cube n))
  map_add' u v := by
    rw [map_add]
    change Δ⁻¹ • (WithLp.toLp 2 (intToReal n u + intToReal n v)) = _
    rw [WithLp.toLp_add, smul_add]
  map_smul' c v := by
    rw [map_smul, RingHom.id_apply]
    change Δ⁻¹ • (WithLp.toLp 2 (c • intToReal n v)) =
      c • (Δ⁻¹ • (WithLp.toLp 2 (intToReal n v) : EuclideanSpace ℝ (Cube n)))
    have hsmul : (WithLp.toLp 2 (c • intToReal n v) : EuclideanSpace ℝ (Cube n)) =
        (c : ℝ) • (WithLp.toLp 2 (intToReal n v) : EuclideanSpace ℝ (Cube n)) := by
      ext x; simp [Pi.smul_apply, zsmul_eq_mul]
    rw [hsmul, smul_comm, Int.cast_smul_eq_zsmul ℝ c]

private lemma scaledEmbed_inner {n : ℕ} {Δ : ℝ} (u v : IntFun n) :
    inner ℝ (scaledEmbed n Δ u) (scaledEmbed n Δ v) =
      Δ⁻¹ ^ 2 * dotR (intToReal n u) (intToReal n v) := by
  dsimp [scaledEmbed]
  rw [inner_smul_left, inner_smul_right, inner_toLp_eq_dotR]
  simp only [conj_trivial]; ring

private lemma scaledEmbed_norm_sq {n : ℕ} {Δ : ℝ} (v : IntFun n) :
    ‖scaledEmbed n Δ v‖ ^ 2 = normSqR (intToReal n v) / Δ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scaledEmbed_inner, inv_pow, div_eq_inv_mul]
  rfl

/-- Pullback determinant inequality from a semistable `Λ ≤ IntFun n` along an injective
    `ℤ`-linear map `ψ : Λ →ₗ[ℤ] EuclideanSpace ℝ (Fin r)` satisfying
    `⟪ψ x, ψ y⟫ = Δ⁻² * dotR x y`. -/
private lemma determinant_ge_one_of_semistable {n r : ℕ}
    {Λ : Submodule ℤ (IntFun n)} {Δ : ℝ} (hΔ : 0 < Δ)
    (hdet : ∀ P : Submodule ℤ (IntFun n), P ≤ Λ → 0 < latticeRank P →
      Δ ^ (latticeRank P) ≤ latticeDet P)
    (ψ : Λ →ₗ[ℤ] EuclideanSpace ℝ (Fin r))
    (hψ_inj : Function.Injective ψ)
    (hψ_inner : ∀ x y : Λ, inner ℝ (ψ x) (ψ y) = Δ⁻¹ ^ 2 * dotR (intToReal n x.1) (intToReal n y.1))
    (ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin r))) (hℒ' : ℒ' ≤ LinearMap.range ψ)
    [DiscreteTopology ℒ'] :
    ReverseMinkowski.determinant ℒ' ≥ 1 := by
  classical
  by_cases hr0 : Module.finrank ℤ ℒ' = 0
  · unfold ReverseMinkowski.determinant
    have hdet1 : ((ReverseMinkowski.B ℒ').transpose * ReverseMinkowski.B ℒ').det = 1 := by
      have : IsEmpty (Fin (Module.finrank ℤ ℒ')) := by rw [hr0]; infer_instance
      exact Matrix.det_isEmpty
    rw [hdet1, Real.sqrt_one]
  · have hrpos : 0 < Module.finrank ℤ ℒ' := Nat.pos_of_ne_zero hr0
    let P' : Submodule ℤ Λ := ℒ'.comap ψ
    let P : Submodule ℤ (IntFun n) := P'.map Λ.subtype
    have hPL : P ≤ Λ := by rintro _ ⟨x, _, rfl⟩; exact x.2
    let eP : P ≃ₗ[ℤ] ℒ' :=
      { toFun := fun v => ⟨ψ ⟨v.1, hPL v.2⟩, by
          obtain ⟨x, hx, hxv⟩ := v.2
          have : (⟨v.1, hPL v.2⟩ : Λ) = x := Subtype.ext hxv.symm
          rw [this]; exact hx⟩
        invFun := fun y =>
          let x := Classical.choose (hℒ' y.2)
          have hx : ψ x = y.1 := Classical.choose_spec (hℒ' y.2)
          ⟨x.1, ⟨x, by show ψ x ∈ ℒ'; rw [hx]; exact y.2, rfl⟩⟩
        map_add' := fun u v => by
          apply Subtype.ext; exact map_add ψ ⟨u.1, hPL u.2⟩ ⟨v.1, hPL v.2⟩
        map_smul' := fun c u => by
          apply Subtype.ext; exact map_zsmul ψ c ⟨u.1, hPL u.2⟩
        left_inv := fun v => by
          apply Subtype.ext
          dsimp only
          have hx := Classical.choose_spec (hℒ' (by
            obtain ⟨x, hx, hxv⟩ := v.2
            have : (⟨v.1, hPL v.2⟩ : Λ) = x := Subtype.ext hxv.symm
            rw [this]; exact hx : ψ ⟨v.1, hPL v.2⟩ ∈ ℒ'))
          exact congrArg Subtype.val (hψ_inj hx)
        right_inv := fun y => by
          apply Subtype.ext; dsimp only; exact Classical.choose_spec (hℒ' y.2) }
    have hrankP : latticeRank P = Module.finrank ℤ ℒ' := eP.finrank_eq
    have hdetP_ge : Δ ^ latticeRank P ≤ latticeDet P := hdet P hPL (hrankP ▸ hrpos)
    let b' : Module.Basis (Fin (Module.finrank ℤ ℒ')) ℤ ℒ' := Module.finBasis ℤ ℒ'
    let bP : Module.Basis (Fin (Module.finrank ℤ ℒ')) ℤ P := b'.map eP.symm
    have hGram_eq : ((ReverseMinkowski.B ℒ').transpose * ReverseMinkowski.B ℒ') =
        (Δ⁻¹ ^ 2) • gramMatrix (fun i => intToReal n (bP i : IntFun n)) := by
      rw [gramMatrix_eq_B_transpose_mul_B ℒ']
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, gramMatrix]
      have heq_i : ((b' i : ℒ') : EuclideanSpace ℝ (Fin r)) =
          ψ ⟨(bP i : IntFun n), hPL (bP i).2⟩ := by
        exact (congrArg Subtype.val (eP.apply_symm_apply (b' i))).symm
      have heq_j : ((b' j : ℒ') : EuclideanSpace ℝ (Fin r)) =
          ψ ⟨(bP j : IntFun n), hPL (bP j).2⟩ := by
        exact (congrArg Subtype.val (eP.apply_symm_apply (b' j))).symm
      rw [heq_i, heq_j, hψ_inner]
    have hdet_mat : ((ReverseMinkowski.B ℒ').transpose * ReverseMinkowski.B ℒ').det =
        (Δ⁻¹ ^ 2) ^ Module.finrank ℤ ℒ' *
          (gramMatrix (fun i => intToReal n (bP i : IntFun n))).det := by
      rw [hGram_eq, Matrix.det_smul, Fintype.card_fin]
    have hlatDet : latticeDet P =
        Real.sqrt (gramMatrix (fun i => intToReal n (bP i : IntFun n))).det :=
      latticeDet_eq_of_basis bP
    have hgram_nn : 0 ≤ (gramMatrix (fun i => intToReal n (bP i : IntFun n))).det := by
      have hliZ : LinearIndependent ℤ (fun i => (bP i : IntFun n)) :=
        LinearIndependent.map' bP.linearIndependent P.subtype (Submodule.ker_subtype P)
      exact (gramMatrix_det_pos_of_linearIndependent (linearIndependent_intToReal hliZ)).le
    have hgram_ge : (Δ ^ latticeRank P) ^ 2 ≤
        (gramMatrix (fun i => intToReal n (bP i : IntFun n))).det := by
      rw [← Real.sq_sqrt hgram_nn, ← hlatDet]
      nlinarith [pow_nonneg hΔ.le (latticeRank P)]
    have hdet_ge_one : 1 ≤ ((ReverseMinkowski.B ℒ').transpose * ReverseMinkowski.B ℒ').det := by
      rw [hdet_mat, show (Δ⁻¹ ^ 2) ^ Module.finrank ℤ ℒ' = (Δ⁻¹ ^ 2) ^ latticeRank P from congrArg _ hrankP.symm]
      have hinv_cancel : (Δ⁻¹ ^ 2) ^ latticeRank P * (Δ ^ latticeRank P) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_mul, mul_comm 2 (latticeRank P), ← mul_pow,
            inv_mul_cancel₀ hΔ.ne', one_pow]
      have hpos : 0 ≤ (Δ⁻¹ ^ 2) ^ latticeRank P := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hgram_ge hpos]
    unfold ReverseMinkowski.determinant
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((ReverseMinkowski.B ℒ').transpose * ReverseMinkowski.B ℒ').det :=
        Real.sqrt_le_sqrt hdet_ge_one

/-- **Bridge theorem (PROVED OUTRIGHT from vendored Regev–Stephens-Davidowitz Theorem 1.2)**:
    Discharges `ReverseMinkowskiHypothesis` using `Submission.theorem_1_2`. -/
theorem reverseMinkowskiHypothesis : ReverseMinkowskiHypothesis := by
  classical
  intro n Λ Δ hΔ hdet F hF
  let r : ℕ := latticeRank Λ
  let φ := scaledEmbed n Δ
  let V : Submodule ℝ (EuclideanSpace ℝ (Cube n)) :=
    Submodule.span ℝ (φ '' (Λ : Set (IntFun n)))
  let bΛ : Module.Basis (Fin r) ℤ Λ := Module.finBasis ℤ Λ
  let bV_vec : Fin r → V := fun i =>
    ⟨φ (bΛ i : IntFun n), Submodule.subset_span ⟨(bΛ i : IntFun n), (bΛ i).2, rfl⟩⟩
  have hφb_li : LinearIndependent ℝ bV_vec := by
    have hliZ : LinearIndependent ℤ (fun i : Fin r => (bΛ i : IntFun n)) :=
      LinearIndependent.map' bΛ.linearIndependent Λ.subtype (Submodule.ker_subtype Λ)
    have hliR : LinearIndependent ℝ (fun i : Fin r => intToReal n (bΛ i : IntFun n)) :=
      linearIndependent_intToReal hliZ
    rw [Fintype.linearIndependent_iff] at hliR ⊢
    intro c hc
    apply hliR c
    funext x
    have hcE : ∑ i : Fin r, c i • φ (bΛ i : IntFun n) = 0 := by
      have h := congrArg (fun v : V => (v : EuclideanSpace ℝ (Cube n))) hc
      simpa [bV_vec] using h
    have hx := congrArg (fun w : EuclideanSpace ℝ (Cube n) => w.ofLp x) hcE
    have hx' : ∑ i : Fin r, c i * (Δ⁻¹ * intToReal n (bΛ i : IntFun n) x) = 0 := by
      simpa [φ, scaledEmbed] using hx
    have hfactor : Δ⁻¹ * (∑ i : Fin r, c i * intToReal n (bΛ i : IntFun n) x) = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hx'
      ring
    have hsum0 : ∑ i : Fin r, c i * intToReal n (bΛ i : IntFun n) x = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left (inv_ne_zero hΔ.ne')
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum0
  have hφb_span : ⊤ ≤ Submodule.span ℝ (Set.range bV_vec) := by
    intro w _
    have hwV : (w : EuclideanSpace ℝ (Cube n)) ∈ V := w.2
    have hgen : ∀ (v : IntFun n) (hv : v ∈ Λ),
        (⟨φ v, Submodule.subset_span ⟨v, hv, rfl⟩⟩ : V) ∈ Submodule.span ℝ (Set.range bV_vec) := by
      intro v hv
      have hrepr : ∑ i : Fin r, (bΛ.repr ⟨v, hv⟩ i) • bΛ i = ⟨v, hv⟩ := bΛ.sum_repr ⟨v, hv⟩
      have hv_eq : v = ∑ i : Fin r, (bΛ.repr ⟨v, hv⟩ i) • (bΛ i : IntFun n) := by
        have h := congrArg (fun x : Λ => (x : IntFun n)) hrepr.symm
        rw [Submodule.coe_sum] at h
        simpa only [Submodule.coe_smul_of_tower] using h
      have hφv : (⟨φ v, Submodule.subset_span ⟨v, hv, rfl⟩⟩ : V) =
          ∑ i : Fin r, ((bΛ.repr ⟨v, hv⟩ i : ℤ) : ℝ) • bV_vec i := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
        conv_lhs => rw [hv_eq]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
      rw [hφv]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmap : V ≤ (Submodule.span ℝ (Set.range bV_vec)).map V.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨φ v, Submodule.subset_span ⟨v, hv, rfl⟩⟩, hgen v hv, rfl⟩
    obtain ⟨u, hu, huw⟩ := hmap hwV
    have : u = w := Subtype.ext huw
    rwa [← this]
  have hfinrankV : Module.finrank ℝ V = r := by
    let bV : Module.Basis (Fin r) ℝ V := Module.Basis.mk hφb_li hφb_span
    rw [Module.finrank_eq_card_basis bV, Fintype.card_fin]
  let ob : OrthonormalBasis (Fin r) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hfinrankV)
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := ob.repr
  let ψ : Λ →ₗ[ℤ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun x => e ⟨φ x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => by
        have h : (⟨φ (x + y).1, Submodule.subset_span ⟨(x + y).1, (x + y).2, rfl⟩⟩ : V) =
            ⟨φ x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩ +
            ⟨φ y.1, Submodule.subset_span ⟨y.1, y.2, rfl⟩⟩ := by
          apply Subtype.ext; exact map_add φ x.1 y.1
        rw [h, map_add]
      map_smul' := fun c x => by
        have h : (⟨φ (c • x).1, Submodule.subset_span ⟨(c • x).1, (c • x).2, rfl⟩⟩ : V) =
            c • ⟨φ x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩ := by
          apply Subtype.ext; exact map_zsmul φ c x.1
        rw [h, RingHom.id_apply, map_zsmul] }
  have hψ_inner : ∀ x y : Λ,
      inner ℝ (ψ x) (ψ y) = Δ⁻¹ ^ 2 * dotR (intToReal n x.1) (intToReal n y.1) := by
    intro x y; dsimp [ψ]; rw [e.inner_map_map]; exact scaledEmbed_inner x.1 y.1
  have hψ_norm_sq : ∀ x : Λ, ‖ψ x‖ ^ 2 = normSqR (intToReal n x.1) / Δ ^ 2 := by
    intro x; dsimp [ψ]; rw [e.norm_map]; exact scaledEmbed_norm_sq x.1
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hsub : ψ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm : ‖ψ (x - y)‖ ^ 2 = 0 := by rw [hsub, norm_zero, zero_pow (by norm_num)]
    rw [hψ_norm_sq] at hnorm
    have hns0 : normSqR (intToReal n (x - y).1) = 0 :=
      (div_eq_zero_iff.mp hnorm).resolve_right (pow_ne_zero 2 hΔ.ne')
    have hir0 : intToReal n (x - y).1 = 0 := (normSqR_eq_zero_iff _).mp hns0
    have hxy0 : (x - y).1 = 0 := by
      funext a; exact Int.cast_eq_zero.mp (congrFun hir0 a)
    exact sub_eq_zero.mp (Subtype.ext hxy0)
  let ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin r)) := LinearMap.range ψ
  have hℒ_disc : DiscreteTopology ℒ := by
    apply discreteTopology_of_norm_ge ℒ (inv_pos.mpr hΔ)
    rintro ⟨y, ⟨x, rfl⟩⟩ hyne
    have hxne : x.1 ≠ 0 := by
      intro hx0
      apply hyne
      apply Subtype.ext
      have hx_eq : x = 0 := Subtype.ext hx0
      change ψ x = 0
      rw [hx_eq, map_zero]
    have hns1 : 1 ≤ normSqR (intToReal n x.1) := normSqR_intToReal_ge_one hxne
    have hsq : (Δ⁻¹) ^ 2 ≤ ‖ψ x‖ ^ 2 := by
      rw [hψ_norm_sq, inv_pow, div_eq_inv_mul]
      nlinarith [inv_nonneg.mpr (sq_nonneg Δ)]
    have hnn : 0 ≤ ‖ψ x‖ := norm_nonneg _
    nlinarith [inv_pos.mpr hΔ]
  have hℒ_span : Submodule.span ℝ (ℒ : Set (EuclideanSpace ℝ (Fin r))) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let u : V := e.symm w
    have hu : u ∈ Submodule.span ℝ (Set.range bV_vec) := hφb_span trivial
    have hmap : e u ∈ Submodule.span ℝ (ℒ : Set (EuclideanSpace ℝ (Fin r))) := by
      have h1 : e u ∈ (Submodule.span ℝ (Set.range bV_vec)).map e.toLinearMap :=
        Submodule.mem_map_of_mem hu
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨bΛ i, rfl⟩
    simpa [u] using hmap
  have hℒ_zl : IsZLattice ℝ ℒ := ⟨hℒ_span⟩
  have hℒ_det : ∀ (ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin r))) (_hℒ' : ℒ' ≤ ℒ)
      [DiscreteTopology ℒ'], ReverseMinkowski.determinant ℒ' ≥ 1 :=
    fun ℒ' hℒ' _ => determinant_ge_one_of_semistable hΔ hdet ψ hψ_inj hψ_inner ℒ' hℒ'
  have hRSD := Submission.theorem_1_2 ℒ hℒ_zl hℒ_det
  dsimp only at hRSD
  let τ : ℝ := 10 * (Real.log (r : ℝ) + 2)
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_natCast_nonneg r
    linarith
  have hterm_eq : ∀ y : ℒ,
      Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2 / (1 / τ) ^ 2) =
        Real.exp (-Real.pi * τ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2) := by
    intro y; congr 1; field_simp [hτ_pos.ne']
  have hsum : Summable (fun y : ℒ => Real.exp (-Real.pi * τ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2)) := by
    have hc : 0 < Real.pi * τ ^ 2 := by positivity
    simpa [neg_mul] using
      (Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq (L := ℒ) hc)
  let fMap : {v // v ∈ F} → ℒ := fun v => ⟨ψ ⟨v.1, (hF v.1 v.2).1⟩, ⟨⟨v.1, (hF v.1 v.2).1⟩, rfl⟩⟩
  have hfMap_inj : Function.Injective fMap := by
    intro u v huv
    have h1 : ψ ⟨u.1, (hF u.1 u.2).1⟩ = ψ ⟨v.1, (hF v.1 v.2).1⟩ := congrArg Subtype.val huv
    exact Subtype.ext (congrArg (fun x : Λ => (x : IntFun n)) (hψ_inj h1))
  let S_nz : Finset ℒ := F.attach.image fMap
  have h0_not_mem : (0 : ℒ) ∉ S_nz := by
    intro h0
    obtain ⟨v, _, hv0⟩ := Finset.mem_image.mp h0
    have h1 : ψ ⟨v.1, (hF v.1 v.2).1⟩ = ψ 0 := by
      rw [map_zero]; exact congrArg Subtype.val hv0
    exact (hF v.1 v.2).2 (congrArg Subtype.val (hψ_inj h1))
  have hS_le : ∑ y ∈ insert (0 : ℒ) S_nz,
      Real.exp (-Real.pi * τ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2) ≤ 3 / 2 := by
    calc ∑ y ∈ insert (0 : ℒ) S_nz,
          Real.exp (-Real.pi * τ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2)
        ≤ ∑' y : ℒ, Real.exp (-Real.pi * τ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2) :=
          hsum.sum_le_tsum (insert 0 S_nz) (fun y _ => (Real.exp_pos _).le)
      _ = ReverseMinkowski.ρ (1 / τ) ℒ := by
          unfold ReverseMinkowski.ρ
          congr 1; funext y; exact (hterm_eq y).symm
      _ ≤ 3 / 2 := hRSD
  rw [Finset.sum_insert h0_not_mem] at hS_le
  have h0_val : Real.exp (-Real.pi * τ ^ 2 * ‖((0 : ℒ) : EuclideanSpace ℝ (Fin r))‖ ^ 2) = 1 := by
    simp
  rw [h0_val] at hS_le
  have hSnz_eq : ∑ y ∈ S_nz, Real.exp (-Real.pi * τ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin r))‖ ^ 2) =
      ∑ v ∈ F, Real.exp (-Real.pi * τ ^ 2 * (normSqR (intToReal n v) / Δ ^ 2)) := by
    dsimp [S_nz]
    rw [Finset.sum_image (fun a _ b _ h => hfMap_inj h)]
    conv_rhs => rw [← Finset.sum_attach F]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [fMap]
    rw [hψ_norm_sq]
  rw [hSnz_eq] at hS_le
  linarith

/-! ## Unconditional versions of Anthony (2026) and Approximation Profile theorems -/

/-- **Unconditional Lemma 3.1**: if `0 ≤ d(n) < n` eventually and
    `A_{n, d(n)} / 2^n - log_2 n → ∞`, then `expectedRivals n (d n) → 0`. -/
theorem lemma_weighted_unconditional {d : ℕ → ℕ}
    (hd : ∀ᶠ n in atTop, d n < n)
    (hA : Tendsto (fun n : ℕ => A_nd n (d n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => expectedRivals n (d n)) atTop (nhds 0) :=
  lemma_weighted reverseMinkowskiHypothesis hd hA

/-- **Unconditional upper bound of Theorem 1**: `Pr(D_B(f) ≤ u_n) → 1`. -/
theorem tendsto_prob_detDeg_le_upperDeg_unconditional :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  tendsto_prob_detDeg_le_upperDeg reverseMinkowskiHypothesis

/-- **Unconditional Equation (3.2)**: `Pr(l_n ≤ D_B(f) ≤ u_n) → 1`. -/
theorem location_bounds_unconditional :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
        lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  location_bounds reverseMinkowskiHypothesis

/-- **Unconditional Theorem 1 (Anthony 2026)**:
    `(n / 2 - D_B(f)) / √(n ln n) → 1 / 2` in probability, with no external hypothesis. -/
theorem thm_A_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
        |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  thm_A reverseMinkowskiHypothesis hε

/-- **Corollary 1.1 (discharging `ReverseMinkowskiHypothesis`)**:
    assuming only `ThresholdDegreeCentralHypothesis`,
    `(td(f) - D_B(f)) / √(n ln n) → 1 / 2` in probability. -/
theorem cor_gap_unconditional (hTD : ThresholdDegreeCentralHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
        |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  cor_gap reverseMinkowskiHypothesis hTD hε

/-- **Unconditional Theorem 1 in formal-ball language** (no `ReverseMinkowskiHypothesis`). -/
theorem thm_A_formalBall_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (ballIsolationIndex f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  thm_A_formalBall reverseMinkowskiHypothesis hε

/-- **Unconditional Theorem 1 at the approximation-profile endpoint** (no `ReverseMinkowskiHypothesis`). -/
theorem thm_A_approximationProfile_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (profileEndpoint f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  thm_A_approximationProfile reverseMinkowskiHypothesis hε

/-- **Unconditional short-vector bound** (discharging `ReverseMinkowskiHypothesis`). -/
theorem rmShortVectors_sum_le {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (hsemi : ∀ P : Submodule ℤ (IntFun n), P ≤ Λ → 0 < latticeRank P →
      ((2 : ℝ) ^ (A / ((2 ^ n - m : ℕ) : ℝ))) ^ (latticeRank P) ≤ latticeDet P)
    (F : Finset (IntFun n)) (hF : ∀ v ∈ F, v ∈ Λ ∧ v ≠ 0) :
    ∑ v ∈ rmShortVectors Λ A m F, (2 : ℝ) ^ (-normSqR (intToReal n v)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ n - A) :=
  rmShortVectors_sum_le_of_reverseMinkowski reverseMinkowskiHypothesis Λ A m hsemi F hF

/-- **Node H2b from H3b alone** (with H3a discharged via vendored RSD Theorem 1.2). -/
theorem subthresholdLatticeTheta_of_tail
    (hTail : SubthresholdLargeWeightTailHypothesis) :
    SubthresholdLatticeThetaHypothesis :=
  subthresholdLatticeTheta_of_reverseMinkowski_and_tail reverseMinkowskiHypothesis hTail

/-- **End-to-end approximation-profile lower bound from the single remaining open leaf H3b**
    (`SubthresholdLargeWeightTailHypothesis`), with H3a discharged via vendored RSD Theorem 1.2. -/
theorem thm_approximationProfile_lower_of_tail
    (hTail : SubthresholdLargeWeightTailHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) :=
  thm_approximationProfile_lower_of_reverseMinkowski_and_tail
    reverseMinkowskiHypothesis hTail hd hε

end Anthony2026
