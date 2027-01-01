module

public import Anthony2026.BinomialAsymptotics
public import Anthony2026.MedianConcentration
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Appendix A: Lattice Determinant Inequality

Formalizes Appendix A of Martin Anthony (2026):
- Integer-valued functions `IntFun n = Cube n → ℤ` and their sublattices `P : Submodule ℤ (IntFun n)`.
- Basis-independent Euclidean determinant `latticeDet P` via the Gram matrix.
- Face restriction lattices `Qpos`, `Qneg`, `Kpos`, `Kneg` and **Lemma A.2** (face determinant inequality).
- **Theorem A.1** (semistability of `L_{n,k}`): for every positive-rank sublattice `P ≤ L_{n,k}`,
  `log₂ (det P) / rank(P) ≥ A_{n,k} / m_{n,k}`.
- Exact determinant `det L_{n,k} = 2^{A_{n,k}}` via the indicator basis `b_S` and Möbius inversion.
- Sign-flip isometry `Λ_d ≃ L_{n, n-d-1}` transferring the determinant bound to `Λ_d`.
-/

@[expose] public section

namespace Anthony2026

open scoped BigOperators Matrix

/-- Integer-valued functions on the Boolean cube `Cube n`. -/
abbrev IntFun (n : ℕ) := Cube n → ℤ

/-- Real-valued functions on the Boolean cube `Cube n`. -/
abbrev RealFun (n : ℕ) := Cube n → ℝ

/-- Canonical embedding of `IntFun n` into `RealFun n`. -/
def intToReal (n : ℕ) : IntFun n →ₗ[ℤ] RealFun n where
  toFun v x := (v x : ℝ)
  map_add' u v := by funext x; simp
  map_smul' c v := by funext x; simp

/-- Standard Euclidean inner product on `RealFun n`. -/
def dotR {n : ℕ} (u v : RealFun n) : ℝ := ∑ x : Cube n, u x * v x

/-- Squared Euclidean norm on `RealFun n`. -/
def normSqR {n : ℕ} (u : RealFun n) : ℝ := dotR u u

lemma dotR_comm {n : ℕ} (u v : RealFun n) : dotR u v = dotR v u := by
  unfold dotR; apply Finset.sum_congr rfl; intro x _; ring

lemma dotR_add_left {n : ℕ} (u₁ u₂ v : RealFun n) : dotR (u₁ + u₂) v = dotR u₁ v + dotR u₂ v := by
  unfold dotR; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; simp [add_mul]

lemma dotR_smul_left {n : ℕ} (c : ℝ) (u v : RealFun n) : dotR (c • u) v = c * dotR u v := by
  unfold dotR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; simp [mul_assoc]

lemma dotR_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealFun n) (v : RealFun n) :
    dotR (∑ i ∈ s, f i) v = ∑ i ∈ s, dotR (f i) v := by
  unfold dotR
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma dotR_sum_right {n : ℕ} {ι : Type*} (u : RealFun n) (s : Finset ι) (f : ι → RealFun n) :
    dotR u (∑ i ∈ s, f i) = ∑ i ∈ s, dotR u (f i) := by
  rw [dotR_comm, dotR_sum_left]
  exact Finset.sum_congr rfl (fun i _ => dotR_comm _ _)

lemma normSqR_nonneg {n : ℕ} (u : RealFun n) : 0 ≤ normSqR u := by
  unfold normSqR dotR
  exact Finset.sum_nonneg (fun x _ => mul_self_nonneg (u x))

lemma normSqR_eq_zero_iff {n : ℕ} (u : RealFun n) : normSqR u = 0 ↔ u = 0 := by
  unfold normSqR dotR
  constructor
  · intro h
    funext x
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_self_nonneg (u y))).mp h x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp

/-- Gram matrix of a family of vectors in `RealFun n`. -/
def gramMatrix {n : ℕ} {ι : Type*} (b : ι → RealFun n) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => dotR (b i) (b j))

lemma gramMatrix_isHermitian {n : ℕ} {ι : Type*} (b : ι → RealFun n) :
    (gramMatrix b).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, gramMatrix, dotR_comm]

lemma gramMatrix_quadForm {n : ℕ} {ι : Type*} [Fintype ι] (b : ι → RealFun n) (c : ι → ℝ) :
    star c ⬝ᵥ (gramMatrix b).mulVec c = normSqR (∑ i : ι, c i • b i) := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply, star_trivial,
    normSqR, dotR_sum_left, dotR_sum_right, dotR_smul_left, dotR_comm (b _) (_ • _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma gramMatrix_posSemidef {n : ℕ} {ι : Type*} [Fintype ι] (b : ι → RealFun n) :
    (gramMatrix b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isHermitian b, fun c => ?_⟩
  rw [gramMatrix_quadForm]
  exact normSqR_nonneg _

lemma gramMatrix_posDef_of_linearIndependent {n : ℕ} {ι : Type*} [Fintype ι]
    {b : ι → RealFun n} (hb : LinearIndependent ℝ b) :
    (gramMatrix b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isHermitian b, fun c hc => ?_⟩
  rw [gramMatrix_quadForm]
  have hne : ∑ i : ι, c i • b i ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.mp hb c h0
    exact hc (funext this)
  have hnn := normSqR_nonneg (∑ i : ι, c i • b i)
  have hne0 : normSqR (∑ i : ι, c i • b i) ≠ 0 := fun h => hne ((normSqR_eq_zero_iff _).mp h)
  exact lt_of_le_of_ne hnn hne0.symm

lemma gramMatrix_det_pos_of_linearIndependent {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → RealFun n} (hb : LinearIndependent ℝ b) :
    0 < (gramMatrix b).det :=
  (gramMatrix_posDef_of_linearIndependent hb).det_pos

/-- Change-of-basis formula for Gram matrices: if `b' i = ∑ j, M i j • b j`,
then `gramMatrix b' = M * gramMatrix b * Mᵀ`. -/
lemma gramMatrix_change_of_basis {n : ℕ} {ι κ : Type*} [Fintype κ]
    (b : κ → RealFun n) (M : Matrix ι κ ℝ) :
    gramMatrix (fun i => ∑ j : κ, M i j • b j) = M * gramMatrix b * Mᵀ := by
  ext i j
  simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotR_sum_left, dotR_sum_right, dotR_smul_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [dotR_comm (b l) (M j k • b k), dotR_smul_left, dotR_comm (b k) (b l)]
  ring

lemma gramMatrix_det_change_of_basis {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → RealFun n) (M : Matrix ι ι ℝ) :
    (gramMatrix (fun i => ∑ j : ι, M i j • b j)).det = (M.det) ^ 2 * (gramMatrix b).det := by
  rw [gramMatrix_change_of_basis, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Every submodule of `IntFun n` is a free finitely generated `ℤ`-module. -/
instance instModuleFiniteSubmoduleIntFun (n : ℕ) (P : Submodule ℤ (IntFun n)) :
    Module.Finite ℤ P :=
  Module.Finite.of_injective P.subtype Subtype.val_injective

instance instModuleFreeSubmoduleIntFun (n : ℕ) (P : Submodule ℤ (IntFun n)) :
    Module.Free ℤ P :=
  Module.free_of_finite_type_torsion_free'

/-- A `ℤ`-linearly independent family in `IntFun n` remains `ℝ`-linearly independent in `RealFun n`. -/
lemma linearIndependent_intToReal {n : ℕ} {ι : Type*} [Fintype ι]
    {b : ι → IntFun n} (hb : LinearIndependent ℤ b) :
    LinearIndependent ℝ (fun i => intToReal n (b i)) := by
  -- Use Q-linear independence? Even simpler: b is a ℤ-linearly independent family in (Cube n → ℤ),
  -- so the matrix B_{x, i} = (b i x : ℚ) has injective column map over ℚ, hence over ℝ!
  -- Actually, if ∑ c_i (b i x : ℝ) = 0 for c : ι → ℝ, the rational linear system B c = 0 has a
  -- nonzero solution over ℝ iff it has a nonzero solution over ℚ iff over ℤ!
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Consider the ℚ-linear map L : (ι → ℚ) →ₗ[ℚ] (Cube n → ℚ), L(q)(x) = ∑ i, q i * (b i x : ℚ)
  let Bq : Matrix (Cube n) ι ℚ := Matrix.of (fun x i => (b i x : ℚ))
  have hBq_inj : Function.Injective Bq.mulVec := by
    intro q₁ q₂ hq
    have hsub : Bq.mulVec (q₁ - q₂) = 0 := by rw [Matrix.mulVec_sub, hq, sub_self]
    -- Clear denominators of q₁ - q₂ to get an integer vector z with B z = 0
    let d : ℕ := ∏ i : ι, (q₁ i - q₂ i).den
    have hd_pos : 0 < d := Finset.prod_pos (fun i _ => (q₁ i - q₂ i).pos)
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
    let z : ι → ℤ := fun i => (q₁ i - q₂ i).num * ((d / (q₁ i - q₂ i).den : ℕ) : ℤ)
    have hz_eq : ∀ i, (z i : ℚ) = (d : ℚ) * (q₁ i - q₂ i) := by
      intro i
      have hdvd : (q₁ i - q₂ i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hmul : (q₁ i - q₂ i).den * (d / (q₁ i - q₂ i).den) = d := Nat.mul_div_cancel' hdvd
      have hden_ne : ((q₁ i - q₂ i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (q₁ i - q₂ i).pos)
      have hcast : ((q₁ i - q₂ i).den : ℚ) * ((d / (q₁ i - q₂ i).den : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast hmul
      calc (z i : ℚ)
          = ((q₁ i - q₂ i).num : ℚ) * ((d / (q₁ i - q₂ i).den : ℕ) : ℚ) := by simp only [z, Int.cast_mul, Int.cast_natCast]
        _ = ((q₁ i - q₂ i).num : ℚ) / ((q₁ i - q₂ i).den : ℚ) * (d : ℚ) := by
            field_simp; rw [← hcast]; ring
        _ = (d : ℚ) * (q₁ i - q₂ i) := by rw [Rat.num_div_den, mul_comm]
    have hz_sum : ∑ i : ι, z i • b i = 0 := by
      funext x
      have hx : ((∑ i : ι, z i • b i) x : ℚ) = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hz_eq]
        have hx0 := congrFun hsub x
        simp only [Matrix.mulVec, dotProduct, Bq, Matrix.of_apply, Pi.zero_apply, Pi.sub_apply] at hx0
        calc ∑ i : ι, (d : ℚ) * (q₁ i - q₂ i) * (b i x : ℚ)
            = (d : ℚ) * ∑ i : ι, (b i x : ℚ) * (q₁ i - q₂ i) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ = (d : ℚ) * 0 := by rw [hx0]
          _ = 0 := mul_zero _
      exact Int.cast_eq_zero.mp hx
    have hz0 := Fintype.linearIndependent_iff.mp hb z hz_sum
    funext i
    have hzi : (d : ℚ) * (q₁ i - q₂ i) = 0 := by rw [← hz_eq i, hz0 i, Int.cast_zero]
    have hdiff : q₁ i - q₂ i = 0 := (mul_eq_zero.mp hzi).resolve_left hd_ne
    exact sub_eq_zero.mp hdiff
  -- Since Bq.mulVec is injective over ℚ, Bqᵀ * Bq is invertible over ℚ!
  have hG_inj : Function.Injective (Bqᵀ * Bq).mulVec := by
    intro q₁ q₂ hq
    have hsub : (Bqᵀ * Bq).mulVec (q₁ - q₂) = 0 := by rw [Matrix.mulVec_sub, hq, sub_self]
    have hdot : (q₁ - q₂) ⬝ᵥ (Bqᵀ * Bq).mulVec (q₁ - q₂) = 0 := by rw [hsub, dotProduct_zero]
    have hsq : ∑ x : Cube n, (Bq.mulVec (q₁ - q₂) x) ^ 2 = 0 := by
      rw [← hdot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    have h0 : Bq.mulVec (q₁ - q₂) = 0 := by
      funext x
      have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp hsq x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hx
    exact sub_eq_zero.mp (hBq_inj (by rw [h0, Matrix.mulVec_zero]))
  classical
  have hdet_ne : (Bqᵀ * Bq).det ≠ 0 := by
    intro hdet0
    have hnot : ¬ IsUnit (Bqᵀ * Bq).det := by rw [hdet0]; exact not_isUnit_zero
    have hker : ∃ v ≠ 0, (Bqᵀ * Bq).mulVec v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨v, hv_ne, hv0⟩ := hker
    exact hv_ne (hG_inj (by rw [hv0, Matrix.mulVec_zero]))
  -- Map (Bqᵀ * Bq) to ℝ: its determinant is nonzero, and (Brᵀ * Br).mulVec c = 0!
  let Br : Matrix (Cube n) ι ℝ := Bq.map (Rat.cast : ℚ → ℝ)
  have hdetR_ne : (Brᵀ * Br).det ≠ 0 := by
    have hmap : Brᵀ * Br = (Bqᵀ * Bq).map (Rat.cast : ℚ → ℝ) := by
      ext i j; simp [Br, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmap]
    change ((Rat.castHom ℝ).mapMatrix (Bqᵀ * Bq)).det ≠ 0
    rw [← RingHom.map_det (Rat.castHom ℝ)]
    exact Rat.cast_ne_zero.mpr hdet_ne
  have hBr_c : Br.mulVec c = 0 := by
    funext x
    have hx := congrFun hc x
    simp only [Matrix.mulVec, dotProduct, Br, Bq, Matrix.map_apply, Matrix.of_apply,
      Rat.cast_intCast, Pi.zero_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.zero_apply] at hx
    rw [← hx]
    apply Finset.sum_congr rfl; intro i _; ring
  have hGc : (Brᵀ * Br).mulVec c = 0 := by
    rw [← Matrix.mulVec_mulVec, hBr_c, Matrix.mulVec_zero]
  have hc0 : c = 0 := by
    by_contra hne
    exact hdetR_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hGc⟩)
  intro i
  exact congrFun hc0 i

/-- The rank of a sublattice `P ≤ IntFun n`. -/
noncomputable def latticeRank {n : ℕ} (P : Submodule ℤ (IntFun n)) : ℕ :=
  Module.finrank ℤ P

/-- Basis-independent Euclidean determinant of a sublattice `P ≤ IntFun n`:
the square root of the Gram determinant of any `ℤ`-basis of `P`. -/
noncomputable def latticeDet {n : ℕ} (P : Submodule ℤ (IntFun n)) : ℝ :=
  let b := Module.Free.chooseBasis ℤ P
  Real.sqrt (gramMatrix (fun i => intToReal n (b i : IntFun n))).det

/-- `latticeDet P` can be computed from ANY finite `ℤ`-basis of `P`. -/
theorem latticeDet_eq_of_basis {n : ℕ} {P : Submodule ℤ (IntFun n)} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ P) :
    latticeDet P = Real.sqrt (gramMatrix (fun i => intToReal n (b i : IntFun n))).det := by
  classical
  unfold latticeDet
  set b₀ := Module.Free.chooseBasis ℤ P
  -- Since b₀ and b are both ℤ-bases of P, their index sets have the same cardinality
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ P) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b]
  let e : Module.Free.ChooseBasisIndex ℤ P ≃ ι := Fintype.equivOfCardEq hcard
  let b' : Module.Basis (Module.Free.ChooseBasisIndex ℤ P) ℤ P := b.reindex e.symm
  -- Express b₀ in terms of b' via an integer matrix M, and b' in terms of b₀ via M'
  let M : Matrix (Module.Free.ChooseBasisIndex ℤ P) (Module.Free.ChooseBasisIndex ℤ P) ℤ :=
    Matrix.of (fun i j => b'.repr (b₀ i) j)
  let M' : Matrix (Module.Free.ChooseBasisIndex ℤ P) (Module.Free.ChooseBasisIndex ℤ P) ℤ :=
    Matrix.of (fun i j => b₀.repr (b' i) j)
  have hMM' : M * M' = 1 := by
    ext i j
    simp only [Matrix.mul_apply, M, M', Matrix.of_apply, Matrix.one_apply]
    have h1 : b₀ i = ∑ k, b'.repr (b₀ i) k • b' k := (b'.sum_repr (b₀ i)).symm
    have h2 : b₀.repr (b₀ i) j = ∑ k, b'.repr (b₀ i) k * b₀.repr (b' k) j := by
      conv_lhs => rw [h1]
      rw [map_sum]
      change (FunLike.evalAddMonoidHom (Module.Free.ChooseBasisIndex ℤ P →₀ ℤ) j) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl; intro k _; simp [map_smul]
    rw [← h2, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hdet_sq : ((M.map (Int.cast : ℤ → ℝ)).det) ^ 2 = 1 := by
    have hdetZ : M.det * M'.det = 1 := by rw [← Matrix.det_mul, hMM', Matrix.det_one]
    have hpm : M.det = 1 ∨ M.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ |>.imp And.left And.left
    have hmap : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [hmap]
    rcases hpm with h | h <;> simp [h]
  have hrel : (fun i => intToReal n (b₀ i : IntFun n)) =
      (fun i => ∑ j, (M.map (Int.cast : ℤ → ℝ)) i j • intToReal n (b' j : IntFun n)) := by
    funext i
    have h1 : b₀ i = ∑ j, M i j • b' j := (b'.sum_repr (b₀ i)).symm
    have h2 := congrArg (fun x : P => intToReal n (x : IntFun n)) h1
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul,
      Matrix.map_apply, Int.cast_smul_eq_zsmul] using h2
  have hdet_eq1 : (gramMatrix (fun i => intToReal n (b₀ i : IntFun n))).det =
      (gramMatrix (fun i => intToReal n (b' i : IntFun n))).det := by
    rw [hrel, gramMatrix_det_change_of_basis, hdet_sq, one_mul]
  have hdet_eq2 : (gramMatrix (fun i => intToReal n (b' i : IntFun n))).det =
      (gramMatrix (fun i => intToReal n (b i : IntFun n))).det := by
    have hsub : gramMatrix (fun i => intToReal n (b' i : IntFun n)) =
        (gramMatrix (fun i => intToReal n (b i : IntFun n))).submatrix e e := by
      ext i j; simp [gramMatrix, b']
    rw [hsub, Matrix.det_submatrix_equiv_self]
  dsimp only
  rw [hdet_eq1, hdet_eq2]

/-- Every sublattice `P ≤ IntFun n` has strictly positive determinant. -/
theorem latticeDet_pos {n : ℕ} (P : Submodule ℤ (IntFun n)) : 0 < latticeDet P := by
  classical
  unfold latticeDet
  apply Real.sqrt_pos.mpr
  apply gramMatrix_det_pos_of_linearIndependent
  have hb := (Module.Free.chooseBasis ℤ P).linearIndependent
  have hb' : LinearIndependent ℤ (fun i => ((Module.Free.chooseBasis ℤ P i : P) : IntFun n)) :=
    hb.map' P.subtype (Submodule.ker_subtype P)
  exact linearIndependent_intToReal hb'

/-- The zero lattice has determinant `1`. -/
theorem latticeDet_bot (n : ℕ) : latticeDet (⊥ : Submodule ℤ (IntFun n)) = 1 := by
  have hfin : Module.finrank ℤ (⊥ : Submodule ℤ (IntFun n)) = 0 := by simp
  let b : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℤ (IntFun n)) :=
    Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type) (by
      intro x _; have hx : x = 0 := Subtype.ext ((Submodule.mem_bot ℤ).mp x.2); simp [hx])
  rw [latticeDet_eq_of_basis b]
  simp

/-- A rank-1 sublattice `ℤ • v` (for `v ≠ 0`) has determinant `‖v‖`. -/
theorem latticeDet_span_singleton {n : ℕ} {v : IntFun n} (hv : v ≠ 0) :
    latticeDet (Submodule.span ℤ ({v} : Set (IntFun n))) = Real.sqrt (normSqR (intToReal n v)) := by
  let P := Submodule.span ℤ ({v} : Set (IntFun n))
  let vP : P := ⟨v, Submodule.subset_span rfl⟩
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => vP) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 • v = 0 := by
      have := congrArg Subtype.val hc
      simpa [vP] using this
    have hc0 : c 0 = 0 := by
      by_contra hne
      have : ∃ x, v x ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨x, hx⟩ := this
      have := congrFun h0 x
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).elim hne hx
    fin_cases i; exact hc0
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (fun _ : Fin 1 => vP)) := by
    intro ⟨w, hw⟩ _
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun _ => c, by simp [vP]⟩
  let b : Module.Basis (Fin 1) ℤ P := Module.Basis.mk hli hsp
  rw [latticeDet_eq_of_basis b]
  congr 1
  rw [Matrix.det_fin_one]
  simp [gramMatrix, b, vP, normSqR]

/-- **Spectral determinant inequality**: for any Hermitian matrix `A` with `0 ≤ A ≤ I`,
`det(A) * det(1 - A) ≤ (1 / 4) ^ r`. -/
lemma det_mul_det_one_sub_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (hB : (1 - A).PosSemidef) :
    A.det * (1 - A).det ≤ (1 / 4 : ℝ) ^ r := by
  have hH : A.IsHermitian := hA.isHermitian
  -- By spectral theorem, A = U * diag(λ) * U^*, so 1 - A = U * diag(1 - λ) * U^*
  have hdetA : A.det = ∏ i : Fin r, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  have hdetB : (1 - A).det = ∏ i : Fin r, (1 - hH.eigenvalues i) := by
    let U := hH.eigenvectorUnitary
    have hspec : A = (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal hH.eigenvalues *
        star (U : Matrix (Fin r) (Fin r) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    have hUU : (U : Matrix (Fin r) (Fin r) ℝ) * star (U : Matrix (Fin r) (Fin r) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have h1mA : 1 - A = (U : Matrix (Fin r) (Fin r) ℝ) *
        Matrix.diagonal (fun i => 1 - hH.eigenvalues i) *
        star (U : Matrix (Fin r) (Fin r) ℝ) := by
      have hdiag : Matrix.diagonal (fun i : Fin r => (1 : ℝ) - hH.eigenvalues i) =
          1 - Matrix.diagonal hH.eigenvalues := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUU, ← hspec]
    have hdetU : (U : Matrix (Fin r) (Fin r) ℝ).det *
        (star (U : Matrix (Fin r) (Fin r) ℝ)).det = 1 := by
      rw [← Matrix.det_mul, hUU, Matrix.det_one]
    rw [h1mA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc (U : Matrix (Fin r) (Fin r) ℝ).det * (∏ i, (1 - hH.eigenvalues i)) *
          (star (U : Matrix (Fin r) (Fin r) ℝ)).det
        = ((U : Matrix (Fin r) (Fin r) ℝ).det * (star (U : Matrix (Fin r) (Fin r) ℝ)).det) *
            ∏ i, (1 - hH.eigenvalues i) := by ring
      _ = ∏ i, (1 - hH.eigenvalues i) := by rw [hdetU, one_mul]
  rw [hdetA, hdetB, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin r, 0 ≤ hH.eigenvalues i * (1 - hH.eigenvalues i) ∧
      hH.eigenvalues i * (1 - hH.eigenvalues i) ≤ 1 / 4 := by
    intro i
    have h0 : 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg i
    have h1 : hH.eigenvalues i ≤ 1 := by
      -- Evaluate quadratic form of (1 - A) on eigenvector v_i
      let v : Fin r → ℝ := (hH.eigenvectorBasis i : EuclideanSpace ℝ (Fin r))
      have hv_norm : v ⬝ᵥ v = 1 := by
        have h := hH.eigenvectorBasis.orthonormal.1 i
        rw [EuclideanSpace.norm_eq] at h
        have hsq : ∑ j : Fin r, ‖v j‖ ^ 2 = 1 := by
          have := congrArg (· ^ 2) h
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => by positivity))] at this
          simpa using this
        simpa [dotProduct, sq] using hsq
      have hAv : A.mulVec v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
      have hqf : 0 ≤ star v ⬝ᵥ (1 - A).mulVec v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAv, dotProduct_sub, dotProduct_smul,
        star_trivial, hv_norm, smul_eq_mul, mul_one] at hqf
      linarith
    refine ⟨mul_nonneg h0 (by linarith), ?_⟩
    nlinarith [sq_nonneg (hH.eigenvalues i - 1 / 2)]
  have hprod_le : ∀ s : Finset (Fin r),
      ∏ i ∈ s, hH.eigenvalues i * (1 - hH.eigenvalues i) ≤ ∏ _i ∈ s, (1 / 4 : ℝ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hterm a).2 ih (Finset.prod_nonneg (fun i _ => (hterm i).1)) (by norm_num)
  calc ∏ i : Fin r, hH.eigenvalues i * (1 - hH.eigenvalues i)
      ≤ ∏ _i : Fin r, (1 / 4 : ℝ) := hprod_le Finset.univ
    _ = (1 / 4 : ℝ) ^ r := by simp


/-! ### Face restrictions and Lemma A.2 -/

/-- Restriction of `v : IntFun (n + 1)` to the positive face `x_n = true`. -/
def resPos (n : ℕ) : IntFun (n + 1) →ₗ[ℤ] IntFun n where
  toFun v x := v (Fin.snoc x true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of `v : IntFun (n + 1)` to the negative face `x_n = false`. -/
def resNeg (n : ℕ) : IntFun (n + 1) →ₗ[ℤ] IntFun n where
  toFun v x := v (Fin.snoc x false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Combine two face functions `u, v : IntFun n` into `IntFun (n + 1)`. -/
def combineInt {n : ℕ} (u v : IntFun n) : IntFun (n + 1) :=
  fun x => if x (Fin.last n) then u (Fin.init x) else v (Fin.init x)

/-- Combine two real face functions `u, v : RealFun n` into `RealFun (n + 1)`. -/
def combineReal {n : ℕ} (u v : RealFun n) : RealFun (n + 1) :=
  fun x => if x (Fin.last n) then u (Fin.init x) else v (Fin.init x)

/-- Real face restriction `x_n = true`. -/
def resPosR (n : ℕ) : RealFun (n + 1) →ₗ[ℝ] RealFun n where
  toFun v x := v (Fin.snoc x true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Real face restriction `x_n = false`. -/
def resNegR (n : ℕ) : RealFun (n + 1) →ₗ[ℝ] RealFun n where
  toFun v x := v (Fin.snoc x false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma combineReal_res {n : ℕ} (w : RealFun (n + 1)) :
    combineReal (resPosR n w) (resNegR n w) = w := by
  funext x
  simp only [combineReal, resPosR, resNegR, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : x (Fin.last n)
  · simp [← h, Fin.snoc_init_self]
  · simp [← h, Fin.snoc_init_self]

lemma resPosR_combineReal {n : ℕ} (u v : RealFun n) : resPosR n (combineReal u v) = u := by
  funext x; simp [resPosR, combineReal]

lemma resNegR_combineReal {n : ℕ} (u v : RealFun n) : resNegR n (combineReal u v) = v := by
  funext x; simp [resNegR, combineReal]

lemma dotR_combineReal {n : ℕ} (u₁ v₁ u₂ v₂ : RealFun n) :
    dotR (combineReal u₁ v₁) (combineReal u₂ v₂) = dotR u₁ u₂ + dotR v₁ v₂ := by
  unfold dotR
  rw [Fintype.sum_equiv (cubeSplitEquiv n)
      (fun x : Cube (n + 1) => combineReal u₁ v₁ x * combineReal u₂ v₂ x)
      (fun p : Cube n × Bool =>
        combineReal u₁ v₁ (Fin.snoc p.1 p.2) * combineReal u₂ v₂ (Fin.snoc p.1 p.2))
      (fun x => by simp [cubeSplitEquiv, combineReal])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp [combineReal]

lemma dotR_split {n : ℕ} (w₁ w₂ : RealFun (n + 1)) :
    dotR w₁ w₂ = dotR (resPosR n w₁) (resPosR n w₂) + dotR (resNegR n w₁) (resNegR n w₂) := by
  conv_lhs => rw [← combineReal_res w₁, ← combineReal_res w₂]
  exact dotR_combineReal _ _ _ _

/-- Positive face projection lattice `Q_+ = {u : ∃ v, (u, v) ∈ P}`. -/
def Qpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : Submodule ℤ (IntFun n) :=
  P.map (resPos n)

/-- Negative face projection lattice `Q_- = {v : ∃ u, (u, v) ∈ P}`. -/
def Qneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : Submodule ℤ (IntFun n) :=
  P.map (resNeg n)

/-- Positive face kernel lattice `K_+ = {u : (u, 0) ∈ P}`. -/
def Kpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : Submodule ℤ (IntFun n) :=
  (P ⊓ LinearMap.ker (resNeg n)).map (resPos n)

/-- Negative face kernel lattice `K_- = {v : (0, v) ∈ P}`. -/
def Kneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : Submodule ℤ (IntFun n) :=
  (P ⊓ LinearMap.ker (resPos n)).map (resNeg n)

lemma Kpos_le_Qpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : Kpos P ≤ Qpos P :=
  Submodule.map_mono inf_le_left

lemma Kneg_le_Qneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : Kneg P ≤ Qneg P :=
  Submodule.map_mono inf_le_left

lemma latticeRank_mono {n : ℕ} {P₁ P₂ : Submodule ℤ (IntFun n)} (h : P₁ ≤ P₂) :
    latticeRank P₁ ≤ latticeRank P₂ :=
  Submodule.finrank_mono h

/-- Exact sequence `0 → Kneg P → P → Qpos P → 0` gives `rank(Qpos P) + rank(Kneg P) = rank(P)`. -/
lemma rank_Qpos_add_rank_Kneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    latticeRank (Qpos P) + latticeRank (Kneg P) = latticeRank P := by
  let f : P →ₗ[ℤ] Qpos P :=
    { toFun := fun w => ⟨resPos n w.1, Submodule.mem_map_of_mem w.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf_surj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨w, hwP, rfl⟩ := Submodule.mem_map.mp hu
    exact ⟨⟨w, hwP⟩, rfl⟩
  -- Kernel of f is isomorphic to Kneg P via resNeg
  let eKerMap : LinearMap.ker f →ₗ[ℤ] Kneg P :=
    { toFun := fun w => ⟨resNeg n w.1.1, Submodule.mem_map.mpr
        ⟨w.1.1, ⟨w.1.2, congrArg Subtype.val w.2⟩, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let eKer : LinearMap.ker f ≃ₗ[ℤ] Kneg P :=
    LinearEquiv.ofBijective eKerMap
      ⟨by
        intro w₁ w₂ h
        apply Subtype.ext; apply Subtype.ext
        have hneg : resNeg n w₁.1.1 = resNeg n w₂.1.1 := congrArg Subtype.val h
        have hpos1 : resPos n w₁.1.1 = 0 := congrArg Subtype.val w₁.2
        have hpos2 : resPos n w₂.1.1 = 0 := congrArg Subtype.val w₂.2
        funext x
        cases hx : x (Fin.last n)
        · have := congrFun hneg (Fin.init x)
          simpa [resNeg, ← hx, Fin.snoc_init_self] using this
        · have := congrFun (hpos1.trans hpos2.symm) (Fin.init x)
          simpa [resPos, ← hx, Fin.snoc_init_self] using this,
       by
        rintro ⟨v, hv⟩
        obtain ⟨w, ⟨hwP, hw0⟩, rfl⟩ := Submodule.mem_map.mp hv
        refine ⟨⟨⟨w, hwP⟩, Subtype.ext hw0⟩, rfl⟩⟩
  -- Since Qpos P is free, f splits: P ≃ₗ[ℤ] Qpos P × LinearMap.ker f
  let bQ := Module.Free.chooseBasis ℤ (Qpos P)
  have hsplit : ∃ s : Qpos P →ₗ[ℤ] P, f.comp s = LinearMap.id := by
    refine ⟨bQ.constr ℤ (fun i => Classical.choose (hf_surj (bQ i))), ?_⟩
    apply bQ.ext
    intro i
    simp [Classical.choose_spec (hf_surj (bQ i))]
  obtain ⟨s, hs⟩ := hsplit
  let eP : P ≃ₗ[ℤ] Qpos P × Kneg P :=
    { toFun := fun w => (f w, eKer ⟨w - s (f w), by
        change f (w - s (f w)) = 0
        rw [map_sub, show f (s (f w)) = f w from LinearMap.congr_fun hs (f w), sub_self]⟩)
      invFun := fun p => s p.1 + (eKer.symm p.2).1
      left_inv := fun w => by
        simp only [LinearEquiv.symm_apply_apply]
        abel
      right_inv := fun ⟨q, k⟩ => by
        ext1
        · simp only [map_add, show f (s q) = q from LinearMap.congr_fun hs q,
            show f (eKer.symm k).1 = 0 from (eKer.symm k).2, add_zero]
        · apply eKer.symm.injective
          simp only [LinearEquiv.symm_apply_apply]
          apply Subtype.ext
          simp only [map_add, show f (s q) = q from LinearMap.congr_fun hs q,
            show f (eKer.symm k).1 = 0 from (eKer.symm k).2, add_zero, add_sub_cancel_left]
      map_add' := fun w₁ w₂ => by
        ext1
        · simp [map_add]
        · simp only [Prod.snd_add, ← map_add]
          congr 1; apply Subtype.ext; simp [map_add]; abel
      map_smul' := fun c w => by
        ext1
        · simp [map_smul]
        · simp only [Prod.smul_snd, ← map_smul]
          congr 1; apply Subtype.ext; simp [map_smul, smul_sub] }
  unfold latticeRank
  rw [eP.finrank_eq, Module.finrank_prod]

/-- Exact sequence `0 → Kpos P → P → Qneg P → 0` gives `rank(Qneg P) + rank(Kpos P) = rank(P)`. -/
lemma rank_Qneg_add_rank_Kpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    latticeRank (Qneg P) + latticeRank (Kpos P) = latticeRank P := by
  let f : P →ₗ[ℤ] Qneg P :=
    { toFun := fun w => ⟨resNeg n w.1, Submodule.mem_map_of_mem w.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hwP, rfl⟩ := Submodule.mem_map.mp hv
    exact ⟨⟨w, hwP⟩, rfl⟩
  let eKerMap : LinearMap.ker f →ₗ[ℤ] Kpos P :=
    { toFun := fun w => ⟨resPos n w.1.1, Submodule.mem_map.mpr
        ⟨w.1.1, ⟨w.1.2, congrArg Subtype.val w.2⟩, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let eKer : LinearMap.ker f ≃ₗ[ℤ] Kpos P :=
    LinearEquiv.ofBijective eKerMap
      ⟨by
        intro w₁ w₂ h
        apply Subtype.ext; apply Subtype.ext
        have hpos : resPos n w₁.1.1 = resPos n w₂.1.1 := congrArg Subtype.val h
        have hneg1 : resNeg n w₁.1.1 = 0 := congrArg Subtype.val w₁.2
        have hneg2 : resNeg n w₂.1.1 = 0 := congrArg Subtype.val w₂.2
        funext x
        cases hx : x (Fin.last n)
        · have := congrFun (hneg1.trans hneg2.symm) (Fin.init x)
          simpa [resNeg, ← hx, Fin.snoc_init_self] using this
        · have := congrFun hpos (Fin.init x)
          simpa [resPos, ← hx, Fin.snoc_init_self] using this,
       by
        rintro ⟨u, hu⟩
        obtain ⟨w, ⟨hwP, hw0⟩, rfl⟩ := Submodule.mem_map.mp hu
        refine ⟨⟨⟨w, hwP⟩, Subtype.ext hw0⟩, rfl⟩⟩
  let bQ := Module.Free.chooseBasis ℤ (Qneg P)
  have hsplit : ∃ s : Qneg P →ₗ[ℤ] P, f.comp s = LinearMap.id := by
    refine ⟨bQ.constr ℤ (fun i => Classical.choose (hf_surj (bQ i))), ?_⟩
    apply bQ.ext
    intro i
    simp [Classical.choose_spec (hf_surj (bQ i))]
  obtain ⟨s, hs⟩ := hsplit
  let eP : P ≃ₗ[ℤ] Qneg P × Kpos P :=
    { toFun := fun w => (f w, eKer ⟨w - s (f w), by
        change f (w - s (f w)) = 0
        rw [map_sub, show f (s (f w)) = f w from LinearMap.congr_fun hs (f w), sub_self]⟩)
      invFun := fun p => s p.1 + (eKer.symm p.2).1
      left_inv := fun w => by simp only [LinearEquiv.symm_apply_apply]; abel
      right_inv := fun ⟨q, k⟩ => by
        ext1
        · simp only [map_add, show f (s q) = q from LinearMap.congr_fun hs q,
            show f (eKer.symm k).1 = 0 from (eKer.symm k).2, add_zero]
        · apply eKer.symm.injective
          simp only [LinearEquiv.symm_apply_apply]
          apply Subtype.ext
          simp only [map_add, show f (s q) = q from LinearMap.congr_fun hs q,
            show f (eKer.symm k).1 = 0 from (eKer.symm k).2, add_zero, add_sub_cancel_left]
      map_add' := fun w₁ w₂ => by
        ext1
        · simp [map_add]
        · simp only [Prod.snd_add, ← map_add]
          congr 1; apply Subtype.ext; simp [map_add]; abel
      map_smul' := fun c w => by
        ext1
        · simp [map_smul]
        · simp only [Prod.smul_snd, ← map_smul]
          congr 1; apply Subtype.ext; simp [map_smul, smul_sub] }
  unfold latticeRank
  rw [eP.finrank_eq, Module.finrank_prod]

/-- The overlap rank `r = rank(Q_+) - rank(K_+) = rank(Q_-) - rank(K_-)`. -/
noncomputable def faceOverlapRank {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) : ℕ :=
  latticeRank (Qpos P) - latticeRank (Kpos P)

lemma faceOverlapRank_eq_neg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    faceOverlapRank P = latticeRank (Qneg P) - latticeRank (Kneg P) := by
  have h1 := rank_Qpos_add_rank_Kneg P
  have h2 := rank_Qneg_add_rank_Kpos P
  have h3 : latticeRank (Kpos P) ≤ latticeRank (Qpos P) := latticeRank_mono (Kpos_le_Qpos P)
  have h4 : latticeRank (Kneg P) ≤ latticeRank (Qneg P) := latticeRank_mono (Kneg_le_Qneg P)
  unfold faceOverlapRank
  omega


/-- Block-diagonal Gram determinant for two mutually orthogonal families. -/
lemma gramMatrix_det_block_ortho {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (b : ι → RealFun n) (c : κ → RealFun n) (horth : ∀ i j, dotR (b i) (c j) = 0) :
    (gramMatrix (Sum.elim b c)).det = (gramMatrix b).det * (gramMatrix c).det := by
  have hblk : gramMatrix (Sum.elim b c) = Matrix.fromBlocks (gramMatrix b) 0 0 (gramMatrix c) := by
    ext i j
    cases i <;> cases j <;> simp [gramMatrix, horth, dotR_comm]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂]

/-- Adding linear combinations of the second family to the first does not change the Gram determinant. -/
lemma gramMatrix_det_shear {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (b : ι → RealFun n) (c : κ → RealFun n) (C : Matrix ι κ ℝ) :
    (gramMatrix (Sum.elim (fun i => b i + ∑ j, C i j • c j) c)).det =
      (gramMatrix (Sum.elim b c)).det := by
  let M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 C 0 1
  have hdetM : M.det = 1 := by simp [M, Matrix.det_fromBlocks_zero₂₁]
  have hrel : Sum.elim (fun i => b i + ∑ j, C i j • c j) c =
      fun x => ∑ y : ι ⊕ κ, M x y • Sum.elim b c y := by
    funext x
    cases x with
    | inl i =>
      rw [Fintype.sum_sum_type]
      simp [M, Matrix.one_apply]
    | inr j =>
      rw [Fintype.sum_sum_type]
      simp [M, Matrix.one_apply]
  rw [hrel, gramMatrix_det_change_of_basis, hdetM]
  ring

/-- Canonical linear equivalence `RealFun m ≃ₗ[ℝ] EuclideanSpace ℝ (Cube m)`. -/
noncomputable def toEuc (m : ℕ) : RealFun m ≃ₗ[ℝ] EuclideanSpace ℝ (Cube m) :=
  (EuclideanSpace.equiv (Cube m) ℝ).symm.toLinearEquiv

lemma inner_toEuc {m : ℕ} (u v : RealFun m) :
    @inner ℝ (EuclideanSpace ℝ (Cube m)) _ (toEuc m u) (toEuc m v) = dotR u v := by
  simp only [toEuc, dotR, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_comm]


/-- Real span of `Kpos P` in `EuclideanSpace ℝ (Cube n)`. -/
noncomputable def faceWpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Cube n)) :=
  Submodule.span ℝ (Set.range (fun u : Kpos P => toEuc n (intToReal n u.1)))

/-- Real span of `Kneg P` in `EuclideanSpace ℝ (Cube n)`. -/
noncomputable def faceWneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Cube n)) :=
  Submodule.span ℝ (Set.range (fun v : Kneg P => toEuc n (intToReal n v.1)))

/-- Orthogonal projection onto `faceWpos P` in `RealFun n`. -/
noncomputable def faceProjPos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    RealFun n →ₗ[ℝ] RealFun n :=
  (toEuc n).symm.toLinearMap.comp
    ((faceWpos P).starProjection.toLinearMap.comp (toEuc n).toLinearMap)

/-- Orthogonal projection onto `faceWneg P` in `RealFun n`. -/
noncomputable def faceProjNeg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    RealFun n →ₗ[ℝ] RealFun n :=
  (toEuc n).symm.toLinearMap.comp
    ((faceWneg P).starProjection.toLinearMap.comp (toEuc n).toLinearMap)

/-- Linear map `T_+(u, v) = (u, π_-(v))` from Appendix A. -/
noncomputable def faceTpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    RealFun (n + 1) →ₗ[ℝ] RealFun (n + 1) where
  toFun w := combineReal (resPosR n w) (faceProjNeg P (resNegR n w))
  map_add' _ _ := by funext x; simp only [combineReal, Pi.add_apply, map_add]; split_ifs <;> rfl
  map_smul' _ _ := by
    funext x; simp only [combineReal, Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
    split_ifs <;> rfl

/-- Linear map `T_-(u, v) = (π_+(u), v)` from Appendix A. -/
noncomputable def faceTneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    RealFun (n + 1) →ₗ[ℝ] RealFun (n + 1) where
  toFun w := combineReal (faceProjPos P (resPosR n w)) (resNegR n w)
  map_add' _ _ := by funext x; simp only [combineReal, Pi.add_apply, map_add]; split_ifs <;> rfl
  map_smul' _ _ := by
    funext x; simp only [combineReal, Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
    split_ifs <;> rfl

private lemma det_faceTpos {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ P) :
    (gramMatrix (fun i => faceTpos P (intToReal (n + 1) (b i : IntFun (n + 1))))).det =
        (latticeDet (Qpos P)) ^ 2 * (latticeDet (Kneg P)) ^ 2 := by
  classical
    -- First construct the split basis bSplit : Basis (ιQ ⊕ ιK) ℤ P
    let bQ := Module.Free.chooseBasis ℤ (Qpos P)
    let bK := Module.Free.chooseBasis ℤ (Kneg P)
    have hliftQ : ∀ i, ∃ w : P, resPos n w.1 = (bQ i : IntFun n) := fun i => by
      obtain ⟨w, hwP, hw⟩ := Submodule.mem_map.mp (bQ i).2
      exact ⟨⟨w, hwP⟩, hw⟩
    have hliftK : ∀ j, ∃ w : P, resPos n w.1 = 0 ∧ resNeg n w.1 = (bK j : IntFun n) := fun j => by
      obtain ⟨w, ⟨hwP, hw0⟩, hw⟩ := Submodule.mem_map.mp (bK j).2
      exact ⟨⟨w, hwP⟩, hw0, hw⟩
    let wQ : Module.Free.ChooseBasisIndex ℤ (Qpos P) → P := fun i => Classical.choose (hliftQ i)
    let wK : Module.Free.ChooseBasisIndex ℤ (Kneg P) → P := fun j => Classical.choose (hliftK j)
    have hwQ_pos : ∀ i, resPos n (wQ i).1 = (bQ i : IntFun n) := fun i => Classical.choose_spec (hliftQ i)
    have hwK_pos : ∀ j, resPos n (wK j).1 = 0 := fun j => (Classical.choose_spec (hliftK j)).1
    have hwK_neg : ∀ j, resNeg n (wK j).1 = (bK j : IntFun n) := fun j => (Classical.choose_spec (hliftK j)).2
    have hli : LinearIndependent ℤ (Sum.elim wQ wK) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hpos : ∑ i, c (Sum.inl i) • bQ i = 0 := by
        apply Subtype.ext
        have h1 := congrArg (fun w : P => resPos n w.1) hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Submodule.coe_add,
          Submodule.coe_sum, Submodule.coe_smul_of_tower, map_add, map_sum, map_smul,
          hwQ_pos, hwK_pos, smul_zero, Finset.sum_const_zero, add_zero, Submodule.coe_zero, map_zero] at h1
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
      have hcQ : ∀ i, c (Sum.inl i) = 0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hpos
      have hneg : ∑ j, c (Sum.inr j) • bK j = 0 := by
        apply Subtype.ext
        have h1 := congrArg (fun w : P => resNeg n w.1) hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hcQ, zero_smul,
          Finset.sum_const_zero, zero_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          map_sum, map_smul, hwK_neg, Submodule.coe_zero, map_zero] at h1
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
      have hcK : ∀ j, c (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hneg
      rintro (i | j)
      · exact hcQ i
      · exact hcK j
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (Sum.elim wQ wK)) := by
      intro w _
      let q : Qpos P := ⟨resPos n w.1, Submodule.mem_map_of_mem w.2⟩
      let w₁ : P := ∑ i, bQ.repr q i • wQ i
      have hdiff_pos : resPos n (w - w₁).1 = 0 := by
        simp only [w₁, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          map_sub, map_sum, map_smul, hwQ_pos]
        have hq : q = ∑ i, bQ.repr q i • bQ i := (bQ.sum_repr q).symm
        have hqv := congrArg Subtype.val hq
        simp only [q, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hqv
        rw [← hqv, sub_self]
      let k : Kneg P := ⟨resNeg n (w - w₁).1, Submodule.mem_map.mpr ⟨(w - w₁).1, ⟨(w - w₁).2, hdiff_pos⟩, rfl⟩⟩
      have hw_eq : w = w₁ + ∑ j, bK.repr k j • wK j := by
        apply Subtype.ext; funext x
        have hdiff_eq : (w - w₁).1 = (∑ j, bK.repr k j • wK j).1 := by
          funext y
          cases hy : y (Fin.last n)
          · have hk : k = ∑ j, bK.repr k j • bK j := (bK.sum_repr k).symm
            have hkv := congrArg (fun u : Kneg P => u.1 (Fin.init y)) hk
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] at hkv
            have hLHS : k.1 (Fin.init y) = (w - w₁).1 y := by
              simp [k, resNeg, ← hy, Fin.snoc_init_self]
            rw [← hLHS, hkv]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            apply Finset.sum_congr rfl; intro j _
            have hj := congrFun (hwK_neg j) (Fin.init y)
            simp only [resNeg, LinearMap.coe_mk, AddHom.coe_mk, ← hy, Fin.snoc_init_self] at hj
            rw [hj]
          · have h1 := congrFun hdiff_pos (Fin.init y)
            simp only [resPos, LinearMap.coe_mk, AddHom.coe_mk, ← hy, Fin.snoc_init_self, Pi.zero_apply] at h1
            rw [h1]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            symm; apply Finset.sum_eq_zero; intro j _
            have hj := congrFun (hwK_pos j) (Fin.init y)
            simp only [resPos, LinearMap.coe_mk, AddHom.coe_mk, ← hy, Fin.snoc_init_self, Pi.zero_apply] at hj
            rw [hj, mul_zero]
        have := congrFun hdiff_eq x
        simp only [Submodule.coe_sub, Submodule.coe_add, Pi.sub_apply, Pi.add_apply] at this ⊢
        omega
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨Sum.elim (fun i => bQ.repr q i) (fun j => bK.repr k j), ?_⟩
      rw [Fintype.sum_sum_type]
      simpa [w₁] using hw_eq.symm
    let bSplit := Module.Basis.mk hli hsp
    -- Now compute det(gramMatrix (faceTpos P ∘ bSplit)) via shear + block-ortho!
    have hsplit_det : (gramMatrix (fun x => faceTpos P (intToReal (n + 1) (bSplit x : IntFun (n + 1))))).det =
        (latticeDet (Qpos P)) ^ 2 * (latticeDet (Kneg P)) ^ 2 := by
      -- For each i, faceProjNeg P (resNegR (wQ i)) ∈ (faceWneg P) = span {intToReal n (bK j)}
      have hmemW : ∀ i, ∃ C : Module.Free.ChooseBasisIndex ℤ (Kneg P) → ℝ,
          faceProjNeg P (resNegR n (intToReal (n + 1) (wQ i).1)) =
            ∑ j, C j • intToReal n (bK j).1 := by
        intro i
        have hmem : (faceWneg P).starProjection (toEuc n (resNegR n (intToReal (n + 1) (wQ i).1))) ∈ (faceWneg P) :=
          (faceWneg P).starProjection_apply_mem _
        -- (faceWneg P) is spanned by {toEuc n (intToReal n (bK j))}
        have hWsp : (faceWneg P) ≤ Submodule.span ℝ (Set.range (fun j => toEuc n (intToReal n (bK j).1))) := by
          unfold faceWneg; rw [Submodule.span_le]
          rintro _ ⟨u, rfl⟩
          have hu : u = ∑ j, bK.repr u j • bK j := (bK.sum_repr u).symm
          have h1 : toEuc n (intToReal n u.1) =
              ∑ j, (bK.repr u j : ℝ) • toEuc n (intToReal n (bK j).1) := by
            have hu1 : u.1 = (∑ j, bK.repr u j • bK j : _).1 := congrArg Subtype.val hu
            rw [hu1]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul,
              Int.cast_smul_eq_zsmul]
          dsimp only
          rw [h1]
          exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        obtain ⟨C, hC⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hWsp hmem)
        refine ⟨C, ?_⟩
        have h2 := congrArg (toEuc n).symm hC
        simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at h2
        exact h2.symm
      let C : Matrix (Module.Free.ChooseBasisIndex ℤ (Qpos P))
          (Module.Free.ChooseBasisIndex ℤ (Kneg P)) ℝ :=
        Matrix.of (fun i j => Classical.choose (hmemW i) j)
      have hC : ∀ i, faceProjNeg P (resNegR n (intToReal (n + 1) (wQ i).1)) =
          ∑ j, C i j • intToReal n (bK j).1 := fun i => Classical.choose_spec (hmemW i)
      -- Express faceTpos P ∘ bSplit as Sum.elim (u_i + ∑ C_ij y_j) y_j
      let uVec : Module.Free.ChooseBasisIndex ℤ (Qpos P) → RealFun (n + 1) :=
        fun i => combineReal (intToReal n (bQ i).1) 0
      let yVec : Module.Free.ChooseBasisIndex ℤ (Kneg P) → RealFun (n + 1) :=
        fun j => combineReal 0 (intToReal n (bK j).1)
      have hT_eq : (fun x => faceTpos P (intToReal (n + 1) (bSplit x : IntFun (n + 1)))) =
          Sum.elim (fun i => uVec i + ∑ j, C i j • yVec j) yVec := by
        funext x
        cases x with
        | inl i =>
          simp only [bSplit, Module.Basis.coe_mk, Sum.elim_inl, faceTpos, LinearMap.coe_mk, AddHom.coe_mk]
          have hr1 : resPosR n (intToReal (n + 1) (wQ i).1) = intToReal n (bQ i).1 := by
            funext z; have := congrFun (hwQ_pos i) z; simpa [resPosR, resPos, intToReal] using this
          rw [hr1, hC i]
          funext z
          simp only [combineReal, uVec, yVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.zero_apply]
          cases z (Fin.last n) <;> simp
        | inr j =>
          simp only [bSplit, Module.Basis.coe_mk, Sum.elim_inr, faceTpos, LinearMap.coe_mk, AddHom.coe_mk]
          have hr1 : resPosR n (intToReal (n + 1) (wK j).1) = 0 := by
            funext z; have := congrFun (hwK_pos j) z; simpa [resPosR, resPos, intToReal] using this
          have hr2 : resNegR n (intToReal (n + 1) (wK j).1) = intToReal n (bK j).1 := by
            funext z; have := congrFun (hwK_neg j) z; simpa [resNegR, resNeg, intToReal] using this
          have hfix : faceProjNeg P (intToReal n (bK j).1) = intToReal n (bK j).1 := by
            have hmem : toEuc n (intToReal n (bK j).1) ∈ (faceWneg P) :=
              Submodule.subset_span ⟨bK j, rfl⟩
            simp only [faceProjNeg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
            rw [(faceWneg P).starProjection_eq_self_iff.mpr hmem]
            exact (toEuc n).symm_apply_apply _
          rw [hr1, hr2, hfix]
      rw [hT_eq, gramMatrix_det_shear, gramMatrix_det_block_ortho]
      · have hG1 : gramMatrix uVec = gramMatrix (fun i => intToReal n (bQ i).1) := by
          ext i j; simp only [gramMatrix, Matrix.of_apply, uVec, dotR_combineReal]; simp [dotR]
        have hG2 : gramMatrix yVec = gramMatrix (fun j => intToReal n (bK j).1) := by
          ext i j; simp only [gramMatrix, Matrix.of_apply, yVec, dotR_combineReal]; simp [dotR]
        rw [hG1, hG2, latticeDet_eq_of_basis bQ, latticeDet_eq_of_basis bK,
          Real.sq_sqrt (gramMatrix_posSemidef _).det_nonneg,
          Real.sq_sqrt (gramMatrix_posSemidef _).det_nonneg]
      · intro i j; simp only [uVec, yVec, dotR_combineReal]; simp [dotR]
    -- Any ℤ-basis b of P has the same Gram det under faceTpos P as bSplit (unimodular change of basis!)
    have hcard : Fintype.card ι = Fintype.card (Module.Free.ChooseBasisIndex ℤ (Qpos P) ⊕
        Module.Free.ChooseBasisIndex ℤ (Kneg P)) := by
      rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bSplit]
    let e := Fintype.equivOfCardEq hcard
    let b' := bSplit.reindex e.symm
    let M : Matrix ι ι ℤ := Matrix.of (fun i j => b'.repr (b i) j)
    let M' : Matrix ι ι ℤ := Matrix.of (fun i j => b.repr (b' i) j)
    have hMM' : M * M' = 1 := by
      ext i j
      simp only [Matrix.mul_apply, M, M', Matrix.of_apply, Matrix.one_apply]
      have h1 : b i = ∑ k, b'.repr (b i) k • b' k := (b'.sum_repr (b i)).symm
      have h2 : b.repr (b i) j = ∑ k, b'.repr (b i) k * b.repr (b' k) j := by
        conv_lhs => rw [h1]
        rw [map_sum]
        change (FunLike.evalAddMonoidHom (ι →₀ ℤ) j) _ = _
        rw [map_sum]
        apply Finset.sum_congr rfl; intro k _; simp [map_smul]
      rw [← h2, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    have hdet_sq : ((M.map (Int.cast : ℤ → ℝ)).det) ^ 2 = 1 := by
      have hdetZ : M.det * M'.det = 1 := by rw [← Matrix.det_mul, hMM', Matrix.det_one]
      have hpm : M.det = 1 ∨ M.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ |>.imp And.left And.left
      have hmap : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) M).symm
      rw [hmap]
      rcases hpm with h | h <;> simp [h]
    have hrel : (fun i => faceTpos P (intToReal (n + 1) (b i : IntFun (n + 1)))) =
        (fun i => ∑ j, (M.map (Int.cast : ℤ → ℝ)) i j • faceTpos P (intToReal (n + 1) (b' j : IntFun (n + 1)))) := by
      funext i
      have h1 : b i = ∑ j, M i j • b' j := (b'.sum_repr (b i)).symm
      have h2 := congrArg (fun x : P => faceTpos P (intToReal (n + 1) (x : IntFun (n + 1)))) h1
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul,
        Matrix.map_apply, Int.cast_smul_eq_zsmul] using h2
    rw [hrel, gramMatrix_det_change_of_basis, hdet_sq, one_mul]
    have hsub : gramMatrix (fun i => faceTpos P (intToReal (n + 1) (b' i : IntFun (n + 1)))) =
        (gramMatrix (fun x => faceTpos P (intToReal (n + 1) (bSplit x : IntFun (n + 1))))).submatrix e e := by
      ext i j; simp [gramMatrix, b']
    rw [hsub, Matrix.det_submatrix_equiv_self, hsplit_det]

private lemma det_faceTneg {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ P) :
    (gramMatrix (fun i => faceTneg P (intToReal (n + 1) (b i : IntFun (n + 1))))).det =
        (latticeDet (Kpos P)) ^ 2 * (latticeDet (Qneg P)) ^ 2 := by
  classical
    let bQ := Module.Free.chooseBasis ℤ (Qneg P)
    let bK := Module.Free.chooseBasis ℤ (Kpos P)
    have hliftQ : ∀ i, ∃ w : P, resNeg n w.1 = (bQ i : IntFun n) := fun i => by
      obtain ⟨w, hwP, hw⟩ := Submodule.mem_map.mp (bQ i).2
      exact ⟨⟨w, hwP⟩, hw⟩
    have hliftK : ∀ j, ∃ w : P, resNeg n w.1 = 0 ∧ resPos n w.1 = (bK j : IntFun n) := fun j => by
      obtain ⟨w, ⟨hwP, hw0⟩, hw⟩ := Submodule.mem_map.mp (bK j).2
      exact ⟨⟨w, hwP⟩, hw0, hw⟩
    let wQ : Module.Free.ChooseBasisIndex ℤ (Qneg P) → P := fun i => Classical.choose (hliftQ i)
    let wK : Module.Free.ChooseBasisIndex ℤ (Kpos P) → P := fun j => Classical.choose (hliftK j)
    have hwQ_neg : ∀ i, resNeg n (wQ i).1 = (bQ i : IntFun n) := fun i => Classical.choose_spec (hliftQ i)
    have hwK_neg : ∀ j, resNeg n (wK j).1 = 0 := fun j => (Classical.choose_spec (hliftK j)).1
    have hwK_pos : ∀ j, resPos n (wK j).1 = (bK j : IntFun n) := fun j => (Classical.choose_spec (hliftK j)).2
    have hli : LinearIndependent ℤ (Sum.elim wQ wK) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hneg : ∑ i, c (Sum.inl i) • bQ i = 0 := by
        apply Subtype.ext
        have h1 := congrArg (fun w : P => resNeg n w.1) hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Submodule.coe_add,
          Submodule.coe_sum, Submodule.coe_smul_of_tower, map_add, map_sum, map_smul,
          hwQ_neg, hwK_neg, smul_zero, Finset.sum_const_zero, add_zero, Submodule.coe_zero, map_zero] at h1
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
      have hcQ : ∀ i, c (Sum.inl i) = 0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hneg
      have hpos : ∑ j, c (Sum.inr j) • bK j = 0 := by
        apply Subtype.ext
        have h1 := congrArg (fun w : P => resPos n w.1) hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hcQ, zero_smul,
          Finset.sum_const_zero, zero_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          map_sum, map_smul, hwK_pos, Submodule.coe_zero, map_zero] at h1
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
      have hcK : ∀ j, c (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hpos
      rintro (i | j)
      · exact hcQ i
      · exact hcK j
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (Sum.elim wQ wK)) := by
      intro w _
      let q : Qneg P := ⟨resNeg n w.1, Submodule.mem_map_of_mem w.2⟩
      let w₁ : P := ∑ i, bQ.repr q i • wQ i
      have hdiff_neg : resNeg n (w - w₁).1 = 0 := by
        simp only [w₁, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          map_sub, map_sum, map_smul, hwQ_neg]
        have hq : q = ∑ i, bQ.repr q i • bQ i := (bQ.sum_repr q).symm
        have hqv := congrArg Subtype.val hq
        simp only [q, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hqv
        rw [← hqv, sub_self]
      let k : Kpos P := ⟨resPos n (w - w₁).1, Submodule.mem_map.mpr ⟨(w - w₁).1, ⟨(w - w₁).2, hdiff_neg⟩, rfl⟩⟩
      have hw_eq : w = w₁ + ∑ j, bK.repr k j • wK j := by
        apply Subtype.ext; funext x
        have hdiff_eq : (w - w₁).1 = (∑ j, bK.repr k j • wK j).1 := by
          funext y
          cases hy : y (Fin.last n)
          · have h1 := congrFun hdiff_neg (Fin.init y)
            simp only [resNeg, LinearMap.coe_mk, AddHom.coe_mk, ← hy, Fin.snoc_init_self, Pi.zero_apply] at h1
            rw [h1]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            symm; apply Finset.sum_eq_zero; intro j _
            have hj := congrFun (hwK_neg j) (Fin.init y)
            simp only [resNeg, LinearMap.coe_mk, AddHom.coe_mk, ← hy, Fin.snoc_init_self, Pi.zero_apply] at hj
            rw [hj, mul_zero]
          · have hk : k = ∑ j, bK.repr k j • bK j := (bK.sum_repr k).symm
            have hkv := congrArg (fun u : Kpos P => u.1 (Fin.init y)) hk
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] at hkv
            have hLHS : k.1 (Fin.init y) = (w - w₁).1 y := by
              simp [k, resPos, ← hy, Fin.snoc_init_self]
            rw [← hLHS, hkv]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            apply Finset.sum_congr rfl; intro j _
            have hj := congrFun (hwK_pos j) (Fin.init y)
            simp only [resPos, LinearMap.coe_mk, AddHom.coe_mk, ← hy, Fin.snoc_init_self] at hj
            rw [hj]
        have := congrFun hdiff_eq x
        simp only [Submodule.coe_sub, Submodule.coe_add, Pi.sub_apply, Pi.add_apply] at this ⊢
        omega
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨Sum.elim (fun i => bQ.repr q i) (fun j => bK.repr k j), ?_⟩
      rw [Fintype.sum_sum_type]
      simpa [w₁] using hw_eq.symm
    let bSplit := Module.Basis.mk hli hsp
    have hsplit_det : (gramMatrix (fun x => faceTneg P (intToReal (n + 1) (bSplit x : IntFun (n + 1))))).det =
        (latticeDet (Kpos P)) ^ 2 * (latticeDet (Qneg P)) ^ 2 := by
      have hmemW : ∀ i, ∃ C : Module.Free.ChooseBasisIndex ℤ (Kpos P) → ℝ,
          faceProjPos P (resPosR n (intToReal (n + 1) (wQ i).1)) =
            ∑ j, C j • intToReal n (bK j).1 := by
        intro i
        have hmem : (faceWpos P).starProjection (toEuc n (resPosR n (intToReal (n + 1) (wQ i).1))) ∈ (faceWpos P) :=
          (faceWpos P).starProjection_apply_mem _
        have hWsp : (faceWpos P) ≤ Submodule.span ℝ (Set.range (fun j => toEuc n (intToReal n (bK j).1))) := by
          unfold faceWpos; rw [Submodule.span_le]
          rintro _ ⟨u, rfl⟩
          have hu : u = ∑ j, bK.repr u j • bK j := (bK.sum_repr u).symm
          have h1 : toEuc n (intToReal n u.1) =
              ∑ j, (bK.repr u j : ℝ) • toEuc n (intToReal n (bK j).1) := by
            have hu1 : u.1 = (∑ j, bK.repr u j • bK j : _).1 := congrArg Subtype.val hu
            rw [hu1]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul,
              Int.cast_smul_eq_zsmul]
          dsimp only
          rw [h1]
          exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        obtain ⟨C, hC⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hWsp hmem)
        refine ⟨C, ?_⟩
        have h2 := congrArg (toEuc n).symm hC
        simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at h2
        exact h2.symm
      let C : Matrix (Module.Free.ChooseBasisIndex ℤ (Qneg P))
          (Module.Free.ChooseBasisIndex ℤ (Kpos P)) ℝ :=
        Matrix.of (fun i j => Classical.choose (hmemW i) j)
      have hC : ∀ i, faceProjPos P (resPosR n (intToReal (n + 1) (wQ i).1)) =
          ∑ j, C i j • intToReal n (bK j).1 := fun i => Classical.choose_spec (hmemW i)
      let vVec : Module.Free.ChooseBasisIndex ℤ (Qneg P) → RealFun (n + 1) :=
        fun i => combineReal 0 (intToReal n (bQ i).1)
      let xVec : Module.Free.ChooseBasisIndex ℤ (Kpos P) → RealFun (n + 1) :=
        fun j => combineReal (intToReal n (bK j).1) 0
      have hT_eq : (fun x => faceTneg P (intToReal (n + 1) (bSplit x : IntFun (n + 1)))) =
          Sum.elim (fun i => vVec i + ∑ j, C i j • xVec j) xVec := by
        funext x
        cases x with
        | inl i =>
          simp only [bSplit, Module.Basis.coe_mk, Sum.elim_inl, faceTneg, LinearMap.coe_mk, AddHom.coe_mk]
          have hr2 : resNegR n (intToReal (n + 1) (wQ i).1) = intToReal n (bQ i).1 := by
            funext z; have := congrFun (hwQ_neg i) z; simpa [resNegR, resNeg, intToReal] using this
          rw [hr2, hC i]
          funext z
          simp only [combineReal, vVec, xVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.zero_apply]
          cases z (Fin.last n) <;> simp
        | inr j =>
          simp only [bSplit, Module.Basis.coe_mk, Sum.elim_inr, faceTneg, LinearMap.coe_mk, AddHom.coe_mk]
          have hr2 : resNegR n (intToReal (n + 1) (wK j).1) = 0 := by
            funext z; have := congrFun (hwK_neg j) z; simpa [resNegR, resNeg, intToReal] using this
          have hr1 : resPosR n (intToReal (n + 1) (wK j).1) = intToReal n (bK j).1 := by
            funext z; have := congrFun (hwK_pos j) z; simpa [resPosR, resPos, intToReal] using this
          have hfix : faceProjPos P (intToReal n (bK j).1) = intToReal n (bK j).1 := by
            have hmem : toEuc n (intToReal n (bK j).1) ∈ (faceWpos P) :=
              Submodule.subset_span ⟨bK j, rfl⟩
            simp only [faceProjPos, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
            rw [(faceWpos P).starProjection_eq_self_iff.mpr hmem]
            exact (toEuc n).symm_apply_apply _
          rw [hr1, hr2, hfix]
      rw [hT_eq, gramMatrix_det_shear, gramMatrix_det_block_ortho]
      · have hG1 : gramMatrix vVec = gramMatrix (fun i => intToReal n (bQ i).1) := by
          ext i j; simp only [gramMatrix, Matrix.of_apply, vVec, dotR_combineReal]; simp [dotR]
        have hG2 : gramMatrix xVec = gramMatrix (fun j => intToReal n (bK j).1) := by
          ext i j; simp only [gramMatrix, Matrix.of_apply, xVec, dotR_combineReal]; simp [dotR]
        rw [hG1, hG2, latticeDet_eq_of_basis bQ, latticeDet_eq_of_basis bK,
          Real.sq_sqrt (gramMatrix_posSemidef _).det_nonneg,
          Real.sq_sqrt (gramMatrix_posSemidef _).det_nonneg]
        ring
      · intro i j; simp only [vVec, xVec, dotR_combineReal]; simp [dotR]
    have hcard : Fintype.card ι = Fintype.card (Module.Free.ChooseBasisIndex ℤ (Qneg P) ⊕
        Module.Free.ChooseBasisIndex ℤ (Kpos P)) := by
      rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bSplit]
    let e := Fintype.equivOfCardEq hcard
    let b' := bSplit.reindex e.symm
    let M : Matrix ι ι ℤ := Matrix.of (fun i j => b'.repr (b i) j)
    let M' : Matrix ι ι ℤ := Matrix.of (fun i j => b.repr (b' i) j)
    have hMM' : M * M' = 1 := by
      ext i j
      simp only [Matrix.mul_apply, M, M', Matrix.of_apply, Matrix.one_apply]
      have h1 : b i = ∑ k, b'.repr (b i) k • b' k := (b'.sum_repr (b i)).symm
      have h2 : b.repr (b i) j = ∑ k, b'.repr (b i) k * b.repr (b' k) j := by
        conv_lhs => rw [h1]
        rw [map_sum]
        change (FunLike.evalAddMonoidHom (ι →₀ ℤ) j) _ = _
        rw [map_sum]
        apply Finset.sum_congr rfl; intro k _; simp [map_smul]
      rw [← h2, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    have hdet_sq : ((M.map (Int.cast : ℤ → ℝ)).det) ^ 2 = 1 := by
      have hdetZ : M.det * M'.det = 1 := by rw [← Matrix.det_mul, hMM', Matrix.det_one]
      have hpm : M.det = 1 ∨ M.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ |>.imp And.left And.left
      have hmap : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) M).symm
      rw [hmap]
      rcases hpm with h | h <;> simp [h]
    have hrel : (fun i => faceTneg P (intToReal (n + 1) (b i : IntFun (n + 1)))) =
        (fun i => ∑ j, (M.map (Int.cast : ℤ → ℝ)) i j • faceTneg P (intToReal (n + 1) (b' j : IntFun (n + 1)))) := by
      funext i
      have h1 : b i = ∑ j, M i j • b' j := (b'.sum_repr (b i)).symm
      have h2 := congrArg (fun x : P => faceTneg P (intToReal (n + 1) (x : IntFun (n + 1)))) h1
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul,
        Matrix.map_apply, Int.cast_smul_eq_zsmul] using h2
    rw [hrel, gramMatrix_det_change_of_basis, hdet_sq, one_mul]
    have hsub : gramMatrix (fun i => faceTneg P (intToReal (n + 1) (b' i : IntFun (n + 1)))) =
        (gramMatrix (fun x => faceTneg P (intToReal (n + 1) (bSplit x : IntFun (n + 1))))).submatrix e e := by
      ext i j; simp [gramMatrix, b']
    rw [hsub, Matrix.det_submatrix_equiv_self, hsplit_det]

/-- **Lemma A.2 (Face determinant inequality, Appendix A)**:
for any sublattice `P ≤ IntFun (n + 1)`,
`2 ^ (faceOverlapRank P) * det(Q_+) * det(Q_-) * det(K_+) * det(K_-) ≤ (det P) ^ 2`. -/
theorem lemma_face_det {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    (2 : ℝ) ^ (faceOverlapRank P) *
      latticeDet (Qpos P) * latticeDet (Qneg P) * latticeDet (Kpos P) * latticeDet (Kneg P) ≤
      (latticeDet P) ^ 2 := by
  classical
  let V : Submodule ℝ (EuclideanSpace ℝ (Cube (n + 1))) :=
    Submodule.span ℝ (Set.range (fun w : P => toEuc (n + 1) (intToReal (n + 1) w.1)))
  -- Step 2: Build orthonormal basis of V extending (faceWpos P) × {0} and {0} × (faceWneg P)
  let Vpos : Submodule ℝ (EuclideanSpace ℝ (Cube (n + 1))) :=
    Submodule.span ℝ (Set.range (fun u : Kpos P => toEuc (n + 1) (combineReal (intToReal n u.1) 0)))
  let Vneg : Submodule ℝ (EuclideanSpace ℝ (Cube (n + 1))) :=
    Submodule.span ℝ (Set.range (fun v : Kneg P => toEuc (n + 1) (combineReal 0 (intToReal n v.1))))
  have hVpos_le : Vpos ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, ⟨hwP, hw0⟩, hwu⟩ := Submodule.mem_map.mp u.2
    have hw_eq : combineReal (intToReal n u.1) 0 = intToReal (n + 1) w := by
      funext x
      cases hx : x (Fin.last n)
      · have h0 := congrFun hw0 (Fin.init x)
        simp only [resNeg, LinearMap.coe_mk, AddHom.coe_mk, ← hx, Fin.snoc_init_self, Pi.zero_apply] at h0
        simp [combineReal, hx, intToReal, h0]
      · have h1 := congrFun hwu (Fin.init x)
        simp only [resPos, LinearMap.coe_mk, AddHom.coe_mk, ← hx, Fin.snoc_init_self] at h1
        simp [combineReal, hx, intToReal, ← h1]
    dsimp only
    rw [hw_eq]
    exact Submodule.subset_span ⟨⟨w, hwP⟩, rfl⟩
  have hVneg_le : Vneg ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, ⟨hwP, hw0⟩, hwv⟩ := Submodule.mem_map.mp v.2
    have hw_eq : combineReal 0 (intToReal n v.1) = intToReal (n + 1) w := by
      funext x
      cases hx : x (Fin.last n)
      · have h1 := congrFun hwv (Fin.init x)
        simp only [resNeg, LinearMap.coe_mk, AddHom.coe_mk, ← hx, Fin.snoc_init_self] at h1
        simp [combineReal, hx, intToReal, ← h1]
      · have h0 := congrFun hw0 (Fin.init x)
        simp only [resPos, LinearMap.coe_mk, AddHom.coe_mk, ← hx, Fin.snoc_init_self, Pi.zero_apply] at h0
        simp [combineReal, hx, intToReal, h0]
    dsimp only
    rw [hw_eq]
    exact Submodule.subset_span ⟨⟨w, hwP⟩, rfl⟩
  have hVpos_orth_Vneg : ∀ x ∈ Vpos, ∀ y ∈ Vneg, @inner ℝ _ _ x y = 0 := by
    intro x hx y hy
    refine Submodule.span_induction (p := fun x _ => @inner ℝ _ _ x y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, rfl⟩
      dsimp only
      refine Submodule.span_induction (p := fun y _ => @inner ℝ _ _ (toEuc (n + 1) (combineReal (intToReal n u.1) 0)) y = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨v, rfl⟩
        dsimp only
        rw [inner_toEuc, dotR_combineReal]; simp [dotR]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  -- Dimensions of V, Vpos, Vneg
  let bP := Module.Free.chooseBasis ℤ P
  have hV_dim : Module.finrank ℝ V = latticeRank P := by
    have hli : LinearIndependent ℝ (fun i => toEuc (n + 1) (intToReal (n + 1) (bP i).1)) :=
      (linearIndependent_intToReal (bP.linearIndependent.map' P.subtype (Submodule.ker_subtype P))).map'
        (toEuc (n + 1)).toLinearMap (toEuc (n + 1)).ker
    have hsp : V = Submodule.span ℝ (Set.range (fun i => toEuc (n + 1) (intToReal (n + 1) (bP i).1))) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        have hw : w = ∑ i, bP.repr w i • bP i := (bP.sum_repr w).symm
        have h1 : toEuc (n + 1) (intToReal (n + 1) w.1) =
            ∑ i, (bP.repr w i : ℝ) • toEuc (n + 1) (intToReal (n + 1) (bP i).1) := by
          have hw1 : w.1 = (∑ i, bP.repr w i • bP i : P).1 := congrArg Subtype.val hw
          rw [hw1]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul,
            Int.cast_smul_eq_zsmul]
        dsimp only
        rw [h1]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨bP i, rfl⟩
    rw [hsp, finrank_span_eq_card hli, ← Module.finrank_eq_card_chooseBasisIndex]
    rfl
  have hVpos_dim : Module.finrank ℝ Vpos = latticeRank (Kpos P) := by
    let bK := Module.Free.chooseBasis ℤ (Kpos P)
    have hli : LinearIndependent ℝ (fun i => toEuc (n + 1) (combineReal (intToReal n (bK i).1) 0)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : ∑ i, c i • intToReal n (bK i).1 = 0 := by
        have h2 := congrArg (fun z => resPosR n ((toEuc (n + 1)).symm z)) hc
        simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, resPosR_combineReal, map_zero] at h2
        exact h2
      exact Fintype.linearIndependent_iff.mp
        (linearIndependent_intToReal (bK.linearIndependent.map' (Kpos P).subtype (Submodule.ker_subtype _))) c h1
    have hsp : Vpos = Submodule.span ℝ (Set.range (fun i => toEuc (n + 1) (combineReal (intToReal n (bK i).1) 0))) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        have hu : u = ∑ i, bK.repr u i • bK i := (bK.sum_repr u).symm
        have h1 : toEuc (n + 1) (combineReal (intToReal n u.1) 0) =
            ∑ i, (bK.repr u i : ℝ) • toEuc (n + 1) (combineReal (intToReal n (bK i).1) 0) := by
          apply (toEuc (n + 1)).symm.injective
          simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul]
          funext x
          cases hx : x (Fin.last n)
          · simp [combineReal, hx]
          · simp only [combineReal, hx, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hu1 : u.1 = (∑ i, bK.repr u i • bK i : Kpos P).1 := congrArg Subtype.val hu
            simp only [intToReal, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hu1]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        dsimp only
        rw [h1]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨bK i, rfl⟩
    rw [hsp, finrank_span_eq_card hli, ← Module.finrank_eq_card_chooseBasisIndex]
    rfl
  have hVneg_dim : Module.finrank ℝ Vneg = latticeRank (Kneg P) := by
    let bK := Module.Free.chooseBasis ℤ (Kneg P)
    have hli : LinearIndependent ℝ (fun i => toEuc (n + 1) (combineReal 0 (intToReal n (bK i).1))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : ∑ i, c i • intToReal n (bK i).1 = 0 := by
        have h2 := congrArg (fun z => resNegR n ((toEuc (n + 1)).symm z)) hc
        simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, resNegR_combineReal, map_zero] at h2
        exact h2
      exact Fintype.linearIndependent_iff.mp
        (linearIndependent_intToReal (bK.linearIndependent.map' (Kneg P).subtype (Submodule.ker_subtype _))) c h1
    have hsp : Vneg = Submodule.span ℝ (Set.range (fun i => toEuc (n + 1) (combineReal 0 (intToReal n (bK i).1)))) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨v, rfl⟩
        have hv : v = ∑ i, bK.repr v i • bK i := (bK.sum_repr v).symm
        have h1 : toEuc (n + 1) (combineReal 0 (intToReal n v.1)) =
            ∑ i, (bK.repr v i : ℝ) • toEuc (n + 1) (combineReal 0 (intToReal n (bK i).1)) := by
          apply (toEuc (n + 1)).symm.injective
          simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul]
          funext x
          cases hx : x (Fin.last n)
          · simp only [combineReal, hx, Bool.false_eq_true, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hv1 : v.1 = (∑ i, bK.repr v i • bK i : Kneg P).1 := congrArg Subtype.val hv
            simp only [intToReal, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hv1]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
          · simp [combineReal, hx]
        dsimp only
        rw [h1]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨bK i, rfl⟩
    rw [hsp, finrank_span_eq_card hli, ← Module.finrank_eq_card_chooseBasisIndex]
    rfl
  -- Orthogonal complement U = V ⊓ (Vpos ⊔ Vneg)ᗮ has dimension r = faceOverlapRank P
  let Vsum : Submodule ℝ (EuclideanSpace ℝ (Cube (n + 1))) := Vpos ⊔ Vneg
  let U : Submodule ℝ (EuclideanSpace ℝ (Cube (n + 1))) := V ⊓ Vsumᗮ
  have hdisj : Disjoint Vpos Vneg := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    exact inner_self_eq_zero.mp (hVpos_orth_Vneg x hx1 x hx2)
  have hVsum_le : Vsum ≤ V := sup_le hVpos_le hVneg_le
  have hVsum_dim : Module.finrank ℝ Vsum = latticeRank (Kpos P) + latticeRank (Kneg P) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
    rw [hdisj.eq_bot, finrank_bot, add_zero, hVpos_dim, hVneg_dim] at hadd
    exact hadd
  have hU_dim : Module.finrank ℝ U = faceOverlapRank P := by
    have hsup : Vsum ⊔ U = V := by
      apply le_antisymm (sup_le hVsum_le inf_le_left)
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := Vsum) x
      exact Submodule.mem_sup.mpr ⟨y, hy, z, ⟨(Submodule.add_mem_iff_right V (hVsum_le hy)).mp hx, hz⟩, rfl⟩
    have hinf : Vsum ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, ⟨_, hx2⟩⟩
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (hx2 x hx1))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Vsum U
    rw [hsup, hinf, finrank_bot, add_zero, hV_dim, hVsum_dim] at hadd
    have hr := rank_Qpos_add_rank_Kneg P
    have hle := latticeRank_mono (Kpos_le_Qpos P)
    unfold faceOverlapRank
    omega
  -- Pick orthonormal bases of Vpos, Vneg, U
  let obPos := stdOrthonormalBasis ℝ Vpos
  let obNeg := stdOrthonormalBasis ℝ Vneg
  let obU := stdOrthonormalBasis ℝ U
  let eVec : (Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕ Fin (Module.finrank ℝ U) →
      RealFun (n + 1) :=
    Sum.elim (Sum.elim (fun i => (toEuc (n + 1)).symm (obPos i : EuclideanSpace ℝ (Cube (n + 1))))
                       (fun j => (toEuc (n + 1)).symm (obNeg j : EuclideanSpace ℝ (Cube (n + 1)))))
             (fun k => (toEuc (n + 1)).symm (obU k : EuclideanSpace ℝ (Cube (n + 1))))
  have heVec_orth : gramMatrix eVec = 1 := by
    ext x y
    simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply]
    rw [← inner_toEuc]
    rcases x with (i | j) | k <;> rcases y with (i' | j') | k' <;>
      simp only [eVec, Sum.elim_inl, Sum.elim_inr, LinearEquiv.apply_symm_apply]
    · have h := orthonormal_iff_ite.mp obPos.orthonormal i i'
      simpa [Submodule.coe_inner] using h
    · simp [hVpos_orth_Vneg _ (obPos i).2 _ (obNeg j').2]
    · have h := (obU k').2.2 (obPos i : EuclideanSpace ℝ (Cube (n + 1))) (Submodule.mem_sup_left (obPos i).2)
      simp [h]
    · have h := hVpos_orth_Vneg _ (obPos i').2 _ (obNeg j).2
      rw [real_inner_comm, h]; simp
    · have h := orthonormal_iff_ite.mp obNeg.orthonormal j j'
      simpa [Submodule.coe_inner] using h
    · have h := (obU k').2.2 (obNeg j : EuclideanSpace ℝ (Cube (n + 1))) (Submodule.mem_sup_right (obNeg j).2)
      simp [h]
    · have h := (obU k).2.2 (obPos i' : EuclideanSpace ℝ (Cube (n + 1))) (Submodule.mem_sup_left (obPos i').2)
      rw [real_inner_comm, h]; simp
    · have h := (obU k).2.2 (obNeg j' : EuclideanSpace ℝ (Cube (n + 1))) (Submodule.mem_sup_right (obNeg j').2)
      rw [real_inner_comm, h]; simp
    · have h := orthonormal_iff_ite.mp obU.orthonormal k k'
      simpa [Submodule.coe_inner] using h
  have heVec_memV : ∀ x, toEuc (n + 1) (eVec x) ∈ V := by
    rintro ((i | j) | k)
    · simp only [eVec, Sum.elim_inl, LinearEquiv.apply_symm_apply]; exact hVpos_le (obPos i).2
    · simp only [eVec, Sum.elim_inl, Sum.elim_inr, LinearEquiv.apply_symm_apply]; exact hVneg_le (obNeg j).2
    · simp only [eVec, Sum.elim_inr, LinearEquiv.apply_symm_apply]; exact (obU k).2.1
  let eV : (Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕ Fin (Module.finrank ℝ U) → V :=
    fun x => ⟨toEuc (n + 1) (eVec x), heVec_memV x⟩
  have heV_li : LinearIndependent ℝ eV := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have h0 : ∑ y, c y • eVec y = 0 := by
      have h1 := congrArg (fun z : V => (toEuc (n + 1)).symm z.1) hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
        LinearEquiv.symm_apply_apply, Submodule.coe_zero, map_zero, eV] using h1
    have hdot : dotR (∑ y, c y • eVec y) (eVec x) = 0 := by rw [h0]; simp [dotR]
    rw [dotR_sum_left] at hdot
    have h1 : ∀ y, dotR (c y • eVec y) (eVec x) = if y = x then c x else 0 := by
      intro y
      rw [dotR_smul_left]
      have hij := congrFun (congrFun heVec_orth y) x
      simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply] at hij
      rw [hij]
      by_cases hyx : y = x <;> simp [hyx]
    simpa [h1] using hdot
  have hcard_e : Fintype.card ((Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕
      Fin (Module.finrank ℝ U)) = Module.finrank ℝ V := by
    simp only [Fintype.card_sum, Fintype.card_fin, hV_dim, hVpos_dim, hVneg_dim, hU_dim]
    have hr := rank_Qpos_add_rank_Kneg P
    have hle := latticeRank_mono (Kpos_le_Qpos P)
    unfold faceOverlapRank
    omega
  let basisV : Module.Basis ((Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕
      Fin (Module.finrank ℝ U)) ℝ V :=
    Module.Basis.mk heV_li (by
      by_cases hne : Nonempty ((Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕ Fin (Module.finrank ℝ U))
      · have _ := hne
        exact (heV_li.span_eq_top_of_card_eq_finrank hcard_e).ge
      · have hcard0 : Fintype.card ((Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕ Fin (Module.finrank ℝ U)) = 0 :=
          Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        have hfin0 : Module.finrank ℝ V = 0 := by omega
        have : Subsingleton V := Module.finrank_zero_iff.mp hfin0
        intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
  have hcard_bP : Fintype.card (Module.Free.ChooseBasisIndex ℤ P) =
      Fintype.card ((Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) ⊕
        Fin (Module.finrank ℝ U)) := by
    rw [hcard_e, hV_dim, ← Module.finrank_eq_card_chooseBasisIndex]
    rfl
  let eqIdx := Fintype.equivOfCardEq hcard_bP
  let bP' := bP.reindex eqIdx
  let R : Matrix _ _ ℝ := Matrix.of (fun i j => basisV.repr
    ⟨toEuc (n + 1) (intToReal (n + 1) (bP' i).1), Submodule.subset_span ⟨bP' i, rfl⟩⟩ j)
  have hbP'_rel : (fun i => intToReal (n + 1) (bP' i).1) = fun i => ∑ j, R i j • eVec j := by
    funext i
    have h1 := (basisV.sum_repr ⟨toEuc (n + 1) (intToReal (n + 1) (bP' i).1),
      Submodule.subset_span ⟨bP' i, rfl⟩⟩).symm
    have h2 := congrArg (fun z : V => (toEuc (n + 1)).symm z.1) h1
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      LinearEquiv.symm_apply_apply, basisV, Module.Basis.coe_mk, eV, R,
      Matrix.of_apply] using h2
  have hR_det_sq : (R.det) ^ 2 = (latticeDet P) ^ 2 := by
    have h1 : (gramMatrix (fun i => intToReal (n + 1) (bP' i).1)).det = (R.det) ^ 2 := by
      rw [hbP'_rel, gramMatrix_det_change_of_basis, heVec_orth, Matrix.det_one, mul_one]
    rw [← h1, latticeDet_eq_of_basis bP', Real.sq_sqrt (gramMatrix_posSemidef _).det_nonneg]
  let pVec : Fin (Module.finrank ℝ U) → RealFun n := fun k => resPosR n (eVec (Sum.inr k))
  let qVec : Fin (Module.finrank ℝ U) → RealFun n := fun k => resNegR n (eVec (Sum.inr k))
  have hTpos_on_e : ∀ x, faceTpos P (eVec x) = match x with
      | Sum.inl (Sum.inl i) => eVec (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inr j) => eVec (Sum.inl (Sum.inr j))
      | Sum.inr k => combineReal (pVec k) 0 := by
    rintro ((i | j) | k)
    · have hneg0 : resNegR n (eVec (Sum.inl (Sum.inl i))) = 0 := by
        have hmem := (obPos i).2
        refine Submodule.span_induction (p := fun z _ => resNegR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨u, rfl⟩; simp [resNegR_combineReal]
        · simp
        · intro a b _ _ ha hb; simp [map_add, ha, hb]
        · intro c a _ ha; simp [map_smul, ha]
      simp only [faceTpos, LinearMap.coe_mk, AddHom.coe_mk, hneg0, map_zero]
      conv_rhs => rw [← combineReal_res (eVec (Sum.inl (Sum.inl i)))]
      rw [hneg0]
    · have hnegW : toEuc n (resNegR n (eVec (Sum.inl (Sum.inr j)))) ∈ (faceWneg P) := by
        have hmem := (obNeg j).2
        refine Submodule.span_induction (p := fun z _ => toEuc n (resNegR n ((toEuc (n + 1)).symm z)) ∈ (faceWneg P)) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨v, rfl⟩
          simp only [LinearEquiv.symm_apply_apply, resNegR_combineReal]
          exact Submodule.subset_span ⟨v, rfl⟩
        · simp
        · intro a b _ _ ha hb; simpa [map_add] using Submodule.add_mem (faceWneg P) ha hb
        · intro c a _ ha; simpa [map_smul] using Submodule.smul_mem (faceWneg P) c ha
      have hfix : faceProjNeg P (resNegR n (eVec (Sum.inl (Sum.inr j)))) = resNegR n (eVec (Sum.inl (Sum.inr j))) := by
        simp only [faceProjNeg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
        rw [(faceWneg P).starProjection_eq_self_iff.mpr hnegW]
        exact (toEuc n).symm_apply_apply _
      simp only [faceTpos, LinearMap.coe_mk, AddHom.coe_mk, hfix, combineReal_res]
    · have hq_orth : toEuc n (qVec k) ∈ (faceWneg P)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        refine Submodule.span_induction (p := fun y _ => @inner ℝ _ _ y (toEuc n (qVec k)) = 0) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨v, rfl⟩
          dsimp only
          have h0 := (obU k).2.2 (toEuc (n + 1) (combineReal 0 (intToReal n v.1)))
            (Submodule.mem_sup_right (Submodule.subset_span ⟨v, rfl⟩))
          rw [← LinearEquiv.apply_symm_apply (toEuc (n + 1)) (obU k : EuclideanSpace ℝ (Cube (n + 1))),
            inner_toEuc, dotR_split, resPosR_combineReal, resNegR_combineReal] at h0
          rw [inner_toEuc]
          simpa [qVec, eVec, dotR] using h0
        · simp
        · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
      have hproj0 : faceProjNeg P (qVec k) = 0 := by
        simp only [faceProjNeg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
        have h0 : (faceWneg P).starProjection (toEuc n (qVec k)) = 0 :=
          Submodule.eq_starProjection_of_mem_orthogonal (K := faceWneg P) (u := toEuc n (qVec k)) (v := 0)
            (Submodule.zero_mem _) (by simpa only [sub_zero] using hq_orth)
        simp [h0]
      simp only [faceTpos, LinearMap.coe_mk, AddHom.coe_mk]
      change combineReal (pVec k) (faceProjNeg P (qVec k)) = combineReal (pVec k) 0
      rw [hproj0]
  have hTneg_on_e : ∀ x, faceTneg P (eVec x) = match x with
      | Sum.inl (Sum.inl i) => eVec (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inr j) => eVec (Sum.inl (Sum.inr j))
      | Sum.inr k => combineReal 0 (qVec k) := by
    rintro ((i | j) | k)
    · have hposW : toEuc n (resPosR n (eVec (Sum.inl (Sum.inl i)))) ∈ (faceWpos P) := by
        have hmem := (obPos i).2
        refine Submodule.span_induction (p := fun z _ => toEuc n (resPosR n ((toEuc (n + 1)).symm z)) ∈ (faceWpos P)) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨u, rfl⟩
          simp only [LinearEquiv.symm_apply_apply, resPosR_combineReal]
          exact Submodule.subset_span ⟨u, rfl⟩
        · simp
        · intro a b _ _ ha hb; simpa [map_add] using Submodule.add_mem (faceWpos P) ha hb
        · intro c a _ ha; simpa [map_smul] using Submodule.smul_mem (faceWpos P) c ha
      have hfix : faceProjPos P (resPosR n (eVec (Sum.inl (Sum.inl i)))) = resPosR n (eVec (Sum.inl (Sum.inl i))) := by
        simp only [faceProjPos, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
        rw [(faceWpos P).starProjection_eq_self_iff.mpr hposW]
        exact (toEuc n).symm_apply_apply _
      simp only [faceTneg, LinearMap.coe_mk, AddHom.coe_mk, hfix, combineReal_res]
    · have hpos0 : resPosR n (eVec (Sum.inl (Sum.inr j))) = 0 := by
        have hmem := (obNeg j).2
        refine Submodule.span_induction (p := fun z _ => resPosR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨v, rfl⟩; simp [resPosR_combineReal]
        · simp
        · intro a b _ _ ha hb; simp [map_add, ha, hb]
        · intro c a _ ha; simp [map_smul, ha]
      simp only [faceTneg, LinearMap.coe_mk, AddHom.coe_mk, hpos0, map_zero]
      conv_rhs => rw [← combineReal_res (eVec (Sum.inl (Sum.inr j)))]
      rw [hpos0]
    · have hp_orth : toEuc n (pVec k) ∈ (faceWpos P)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        refine Submodule.span_induction (p := fun y _ => @inner ℝ _ _ y (toEuc n (pVec k)) = 0) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨u, rfl⟩
          dsimp only
          have h0 := (obU k).2.2 (toEuc (n + 1) (combineReal (intToReal n u.1) 0))
            (Submodule.mem_sup_left (Submodule.subset_span ⟨u, rfl⟩))
          rw [← LinearEquiv.apply_symm_apply (toEuc (n + 1)) (obU k : EuclideanSpace ℝ (Cube (n + 1))),
            inner_toEuc, dotR_split, resPosR_combineReal, resNegR_combineReal] at h0
          rw [inner_toEuc]
          simpa [pVec, eVec, dotR] using h0
        · simp
        · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
      have hproj0 : faceProjPos P (pVec k) = 0 := by
        simp only [faceProjPos, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
        have h0 : (faceWpos P).starProjection (toEuc n (pVec k)) = 0 :=
          Submodule.eq_starProjection_of_mem_orthogonal (K := faceWpos P) (u := toEuc n (pVec k)) (v := 0)
            (Submodule.zero_mem _) (by simpa only [sub_zero] using hp_orth)
        simp [h0]
      simp only [faceTneg, LinearMap.coe_mk, AddHom.coe_mk]
      change combineReal (faceProjPos P (pVec k)) (qVec k) = combineReal 0 (qVec k)
      rw [hproj0]
  have hGpos_det : (gramMatrix (fun x => faceTpos P (eVec x))).det = (gramMatrix pVec).det := by
    have hblk : gramMatrix (fun x => faceTpos P (eVec x)) =
        Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) _ ℝ)
          0 0 (gramMatrix pVec) := by
      ext x y
      rcases x with (i | j) | k <;> rcases y with (i' | j') | k' <;>
        simp only [gramMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hTpos_on_e]
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl i'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inr j'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have hneg0 : resNegR n (eVec (Sum.inl (Sum.inl i))) = 0 := by
          have hmem := (obPos i).2
          refine Submodule.span_induction (p := fun z _ => resNegR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨u, rfl⟩; simp [resNegR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        have h0 := congrFun (congrFun heVec_orth (Sum.inl (Sum.inl i))) (Sum.inr k')
        simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h0
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hneg0]
        rw [dotR_split, hneg0] at h0
        simpa [pVec, dotR] using h0
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inl i'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inr j'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have hpos0 : resPosR n (eVec (Sum.inl (Sum.inr j))) = 0 := by
          have hmem := (obNeg j).2
          refine Submodule.span_induction (p := fun z _ => resPosR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨v, rfl⟩; simp [resPosR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hpos0]; simp [dotR]
      · rw [dotR_comm]
        have hneg0 : resNegR n (eVec (Sum.inl (Sum.inl i'))) = 0 := by
          have hmem := (obPos i').2
          refine Submodule.span_induction (p := fun z _ => resNegR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨u, rfl⟩; simp [resNegR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        have h0 := congrFun (congrFun heVec_orth (Sum.inl (Sum.inl i'))) (Sum.inr k)
        simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h0
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hneg0]
        rw [dotR_split, hneg0] at h0
        simpa [pVec, dotR] using h0
      · rw [dotR_comm]
        have hpos0 : resPosR n (eVec (Sum.inl (Sum.inr j'))) = 0 := by
          have hmem := (obNeg j').2
          refine Submodule.span_induction (p := fun z _ => resPosR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨v, rfl⟩; simp [resPosR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hpos0]; simp [dotR]
      · rw [dotR_combineReal]; simp [dotR]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hGneg_det : (gramMatrix (fun x => faceTneg P (eVec x))).det = (gramMatrix qVec).det := by
    have hblk : gramMatrix (fun x => faceTneg P (eVec x)) =
        Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank ℝ Vpos) ⊕ Fin (Module.finrank ℝ Vneg)) _ ℝ)
          0 0 (gramMatrix qVec) := by
      ext x y
      rcases x with (i | j) | k <;> rcases y with (i' | j') | k' <;>
        simp only [gramMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hTneg_on_e]
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl i'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inr j'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have hneg0 : resNegR n (eVec (Sum.inl (Sum.inl i))) = 0 := by
          have hmem := (obPos i).2
          refine Submodule.span_induction (p := fun z _ => resNegR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨u, rfl⟩; simp [resNegR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hneg0]; simp [dotR]
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inl i'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have := congrFun (congrFun heVec_orth (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inr j'))
        simpa [gramMatrix, Matrix.one_apply] using this
      · have hpos0 : resPosR n (eVec (Sum.inl (Sum.inr j))) = 0 := by
          have hmem := (obNeg j).2
          refine Submodule.span_induction (p := fun z _ => resPosR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨v, rfl⟩; simp [resPosR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        have h0 := congrFun (congrFun heVec_orth (Sum.inl (Sum.inr j))) (Sum.inr k')
        simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h0
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hpos0]
        rw [dotR_split, hpos0] at h0
        simpa [qVec, dotR] using h0
      · rw [dotR_comm]
        have hneg0 : resNegR n (eVec (Sum.inl (Sum.inl i'))) = 0 := by
          have hmem := (obPos i').2
          refine Submodule.span_induction (p := fun z _ => resNegR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨u, rfl⟩; simp [resNegR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hneg0]; simp [dotR]
      · rw [dotR_comm]
        have hpos0 : resPosR n (eVec (Sum.inl (Sum.inr j'))) = 0 := by
          have hmem := (obNeg j').2
          refine Submodule.span_induction (p := fun z _ => resPosR n ((toEuc (n + 1)).symm z) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨v, rfl⟩; simp [resPosR_combineReal]
          · simp
          · intro a b _ _ ha hb; simp [map_add, ha, hb]
          · intro c a _ ha; simp [map_smul, ha]
        have h0 := congrFun (congrFun heVec_orth (Sum.inl (Sum.inr j'))) (Sum.inr k)
        simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h0
        rw [dotR_split, resPosR_combineReal, resNegR_combineReal, hpos0]
        rw [dotR_split, hpos0] at h0
        simpa [qVec, dotR] using h0
      · rw [dotR_combineReal]; simp [dotR]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hAB : gramMatrix qVec = 1 - gramMatrix pVec := by
    ext k k'
    have h0 := congrFun (congrFun heVec_orth (Sum.inr k)) (Sum.inr k')
    simp only [gramMatrix, Matrix.of_apply, Matrix.one_apply, Sum.inr.injEq,
      Matrix.sub_apply] at h0 ⊢
    rw [dotR_split] at h0
    linarith
  have hspec0 := det_mul_det_one_sub_le (gramMatrix_posSemidef pVec) (by rw [← hAB]; exact gramMatrix_posSemidef qVec)
  rw [← hAB] at hspec0
  have hspec : (gramMatrix pVec).det * (gramMatrix qVec).det ≤ (1 / 4 : ℝ) ^ faceOverlapRank P := by
    rw [← hU_dim]; exact hspec0
  have hpos_eq : (latticeDet (Qpos P)) ^ 2 * (latticeDet (Kneg P)) ^ 2 =
      (latticeDet P) ^ 2 * (gramMatrix pVec).det := by
    rw [← det_faceTpos P bP']
    have hrel : (fun i => faceTpos P (intToReal (n + 1) (bP' i).1)) =
        fun i => ∑ j, R i j • faceTpos P (eVec j) := by
      funext i
      have h1 := congrFun hbP'_rel i
      rw [h1, map_sum]
      apply Finset.sum_congr rfl; intro j _; rw [map_smul]
    rw [hrel, gramMatrix_det_change_of_basis, hR_det_sq, hGpos_det]
  have hneg_eq : (latticeDet (Kpos P)) ^ 2 * (latticeDet (Qneg P)) ^ 2 =
      (latticeDet P) ^ 2 * (gramMatrix qVec).det := by
    rw [← det_faceTneg P bP']
    have hrel : (fun i => faceTneg P (intToReal (n + 1) (bP' i).1)) =
        fun i => ∑ j, R i j • faceTneg P (eVec j) := by
      funext i
      have h1 := congrFun hbP'_rel i
      rw [h1, map_sum]
      apply Finset.sum_congr rfl; intro j _; rw [map_smul]
    rw [hrel, gramMatrix_det_change_of_basis, hR_det_sq, hGneg_det]
  have hprod_sq : ((2 : ℝ) ^ (faceOverlapRank P) *
      latticeDet (Qpos P) * latticeDet (Qneg P) * latticeDet (Kpos P) * latticeDet (Kneg P)) ^ 2 ≤
      ((latticeDet P) ^ 2) ^ 2 := by
    have hpow : ((2 : ℝ) ^ (faceOverlapRank P)) ^ 2 * (1 / 4 : ℝ) ^ (faceOverlapRank P) = 1 := by
      rw [← pow_mul, mul_comm (faceOverlapRank P) 2, pow_mul, ← mul_pow]; norm_num
    have hmul : ((2 : ℝ) ^ (faceOverlapRank P) *
        latticeDet (Qpos P) * latticeDet (Qneg P) * latticeDet (Kpos P) * latticeDet (Kneg P)) ^ 2 =
        ((2 : ℝ) ^ (faceOverlapRank P)) ^ 2 *
          (((latticeDet (Qpos P)) ^ 2 * (latticeDet (Kneg P)) ^ 2) *
           ((latticeDet (Kpos P)) ^ 2 * (latticeDet (Qneg P)) ^ 2)) := by ring
    rw [hmul, hpos_eq, hneg_eq]
    calc ((2 : ℝ) ^ (faceOverlapRank P)) ^ 2 *
          (((latticeDet P) ^ 2 * (gramMatrix pVec).det) *
           ((latticeDet P) ^ 2 * (gramMatrix qVec).det))
        = ((latticeDet P) ^ 2) ^ 2 *
            (((2 : ℝ) ^ (faceOverlapRank P)) ^ 2 * ((gramMatrix pVec).det * (gramMatrix qVec).det)) := by ring
      _ ≤ ((latticeDet P) ^ 2) ^ 2 *
            (((2 : ℝ) ^ (faceOverlapRank P)) ^ 2 * (1 / 4 : ℝ) ^ (faceOverlapRank P)) := by
          gcongr
      _ = ((latticeDet P) ^ 2) ^ 2 := by rw [hpow, mul_one]
  exact le_of_sq_le_sq hprod_sq (sq_nonneg _)

end Anthony2026
