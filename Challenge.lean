module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic
/-!
# Palomar Challenge: Formalization of Fourier levels to determine a random Boolean function
Standalone statement module for the 78 compared theorems in `comparator.json`.
All definitions and instances below are verbatim copies of `Anthony2026/Defs.lean` and are
completely sorry-free. The only `sorry` terms are the 78 theorem proofs.
-/
@[expose] public section
namespace Anthony2026
open Finset BigOperators Real Filter
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev BoolFun (n : ℕ) := Cube n → Bool
def signInt (b : Bool) : ℤ := if b then 1 else -1
def signReal (b : Bool) : ℝ := if b then 1 else -1
def boolValZ {n : ℕ} (f : BoolFun n) (x : Cube n) : ℤ := signInt (f x)
def boolVal {n : ℕ} (f : BoolFun n) (x : Cube n) : ℝ := signReal (f x)
def chiZ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℤ :=
  ∏ i ∈ S, signInt (x i)
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, signReal (x i)
def fourierCoeffZ {n : ℕ} (v : Cube n → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Cube n, v x * chiZ S x
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, f x * chi S x
lemma sum_chi_dual_defs {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod : ∑ S : Finset (Fin n), chi S x * chi S y = ∏ i : Fin n, (signReal (x i) * signReal (y i) + 1) := by
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const_one, mul_one, chi, chi, ← Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, hxy]
    have h2 : ∀ i : Fin n, signReal (y i) * signReal (y i) + (1 : ℝ) = 2 := fun i => by
      cases y i
      · rw [signReal, ite_eq_right Bool.false_ne_true, neg_mul_neg, one_mul, one_add_one_eq_two]
      · rw [signReal, ite_eq_left rfl, one_mul, one_add_one_eq_two]
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; exact hxy (funext fun i => by_contra fun hne => h ⟨i, hne⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hxi : x i <;> cases hyi : y i
    · exact absurd (hxi.trans hyi.symm) hi
    · rw [signReal, signReal, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, neg_one_mul, neg_add_cancel]
    · rw [signReal, signReal, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, one_mul, neg_add_cancel]
    · exact absurd (hxi.trans hyi.symm) hi
lemma fourier_inversion_defs {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    ∑ S : Finset (Fin n), fourierCoeff f S * chi S x = f x := by
  have h1 : ∑ S : Finset (Fin n), fourierCoeff f S * chi S x =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    calc ∑ S : Finset (Fin n), fourierCoeff f S * chi S x
        = ∑ S : Finset (Fin n), ((2 : ℝ) ^ n)⁻¹ * ((∑ y : Cube n, f y * chi S y) * chi S x) :=
          Finset.sum_congr rfl fun S _ => by rw [fourierCoeff, mul_assoc]
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), ∑ y : Cube n, f y * (chi S y * chi S x) := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
          rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
  rw [h1]
  have h2 : ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x = f x * (2 : ℝ) ^ n := by
    calc ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x
        = ∑ y : Cube n, if y = x then f y * (2 : ℝ) ^ n else 0 :=
          Finset.sum_congr rfl fun y _ => by rw [sum_chi_dual_defs, mul_ite, mul_zero]
      _ = f x * (2 : ℝ) ^ n := by rw [Finset.sum_ite_eq' Finset.univ x (fun y => f y * (2 : ℝ) ^ n), ite_eq_left (Finset.mem_univ x)]
  rw [h2, ← mul_assoc, mul_comm ((2 : ℝ) ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
def chowCoeff {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) : ℤ :=
  fourierCoeffZ (boolValZ f) S
def SameChowUpTo {n : ℕ} (d : ℕ) (f g : BoolFun n) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ d → chowCoeff f S = chowCoeff g S
instance {n : ℕ} (d : ℕ) (f g : BoolFun n) : Decidable (SameChowUpTo d f g) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin n), S.card ≤ d → chowCoeff f S = chowCoeff g S))
def chowClass {n : ℕ} (d : ℕ) (f : BoolFun n) : Finset (BoolFun n) :=
  Finset.univ.filter (fun g => SameChowUpTo d f g)
def IsDeterminedAt {n : ℕ} (d : ℕ) (f : BoolFun n) : Prop :=
  ∀ g : BoolFun n, SameChowUpTo d f g → g = f
instance {n : ℕ} (d : ℕ) (f : BoolFun n) : Decidable (IsDeterminedAt d f) :=
  inferInstanceAs (Decidable (∀ g : BoolFun n, SameChowUpTo d f g → g = f))
lemma isDeterminedAt_n {n : ℕ} (f : BoolFun n) : IsDeterminedAt n f := by
  intro g hfg; funext x
  have hcast : ∀ (u : BoolFun n) S, fourierCoeff (boolVal u) S = ((2 : ℝ) ^ n)⁻¹ * (chowCoeff u S : ℝ) := fun u S => by
    unfold fourierCoeff chowCoeff fourierCoeffZ; push_cast
    congr 1; exact Finset.sum_congr rfl fun y _ => by simp [boolVal, boolValZ, chi, chiZ, signReal, signInt]
  have hval : boolVal f x = boolVal g x := by
    rw [← fourier_inversion_defs (boolVal f) x, ← fourier_inversion_defs (boolVal g) x]
    exact Finset.sum_congr rfl fun S _ => by rw [hcast, hcast, hfg S ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))]
  cases hf : f x <;> cases hg : g x <;> simp [boolVal, signReal, hf, hg] at hval ⊢ <;> norm_num at hval
def detDeg {n : ℕ} (f : BoolFun n) : ℕ :=
  Nat.find (⟨n, isDeterminedAt_n f⟩ : ∃ d, IsDeterminedAt d f)
def HasFourierDegLe {n : ℕ} (d : ℕ) (p : Cube n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → fourierCoeff p S = 0
def SignRepresents {n : ℕ} (d : ℕ) (p : Cube n → ℝ) (f : BoolFun n) : Prop :=
  HasFourierDegLe d p ∧ ∀ x : Cube n, 0 < boolVal f x * p x
lemma exists_signRepresents_n {n : ℕ} (f : BoolFun n) :
    ∃ p : Cube n → ℝ, SignRepresents n p f := by
  refine ⟨boolVal f, ?_, ?_⟩
  · intro S hS
    exact absurd ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)) (not_le_of_gt hS)
  · intro x; rw [boolVal, signReal]
    cases f x
    · rw [ite_eq_right Bool.false_ne_true, neg_mul_neg, one_mul]; exact zero_lt_one
    · rw [ite_eq_left rfl, one_mul]; exact zero_lt_one
noncomputable def threshDeg {n : ℕ} (f : BoolFun n) : ℕ :=
  by classical exact Nat.find (⟨n, exists_signRepresents_n f⟩ : ∃ d, ∃ p, SignRepresents d p f)
/-! ## 2. Concentration probabilities, binomial parameters, and lattices -/
def countDet (n d : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt d f)).card
noncomputable def probDet (n d : ℕ) : ℝ :=
  (countDet n d : ℝ) / (Fintype.card (BoolFun n) : ℝ)
noncomputable def probUndet (n d : ℕ) : ℝ :=
  1 - probDet n d
noncomputable def probLt (n k : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : BoolFun n => detDeg f < k)).card : ℝ) /
    (Fintype.card (BoolFun n) : ℝ)
lemma exists_probDet_ge_half (n : ℕ) : ∃ d : ℕ, (1 : ℝ) / 2 ≤ probDet n d := by
  refine ⟨n, ?_⟩
  unfold probDet countDet
  have hall : Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt n f) = Finset.univ := by
    ext f; simp [isDeterminedAt_n f]
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast (Fintype.card_pos (α := BoolFun n)).ne')]
  norm_num
noncomputable def lowerMedian (n : ℕ) : ℕ :=
  by classical exact Nat.find (exists_probDet_ge_half n)
def m_nd (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d + 1), Nat.choose n j
noncomputable def A_nd (n d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ((n : ℝ) / 2 - (j : ℝ)) * (Nat.choose n j : ℝ)
noncomputable def sParam (n : ℕ) : ℝ :=
  (1 / 2) * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)))
noncomputable def lowerDeg (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / 2 - sParam n)
noncomputable def upperDeg (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / 2 - (1 / 2) * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4)))
noncomputable def RParam (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
abbrev IntFun (n : ℕ) := Cube n → ℤ
abbrev RealFun (n : ℕ) := Cube n → ℝ
def intToReal (n : ℕ) : IntFun n →ₗ[ℤ] RealFun n where
  toFun v x := (v x : ℝ)
  map_add' _ _ := by funext x; simp
  map_smul' _ _ := by funext x; simp
def dotR {n : ℕ} (u v : RealFun n) : ℝ := ∑ x : Cube n, u x * v x
def normSqR {n : ℕ} (u : RealFun n) : ℝ := dotR u u
def gramMatrix {n : ℕ} {ι : Type*} (b : ι → RealFun n) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => dotR (b i) (b j))
noncomputable def latticeRank {n : ℕ} (P : Submodule ℤ (IntFun n)) : ℕ :=
  Module.finrank ℤ P
instance instModuleFiniteSubmoduleIntFun (n : ℕ) (P : Submodule ℤ (IntFun n)) :
    Module.Finite ℤ P :=
  Module.Finite.of_injective P.subtype Subtype.val_injective
instance instModuleFreeSubmoduleIntFun (n : ℕ) (P : Submodule ℤ (IntFun n)) :
    Module.Free ℤ P :=
  Module.free_of_finite_type_torsion_free'
noncomputable def latticeDet {n : ℕ} (P : Submodule ℤ (IntFun n)) : ℝ :=
  let b := Module.Free.chooseBasis ℤ P
  Real.sqrt (gramMatrix (fun i => intToReal n (b i : IntFun n))).det
def degLeLattice (n k : ℕ) : Submodule ℤ (IntFun n) where
  carrier := {v | ∀ S : Finset (Fin n), k < S.card → ∑ x : Cube n, v x * chiZ S x = 0}
  zero_mem' := fun _ _ => Finset.sum_eq_zero fun x _ => zero_mul (chiZ _ x)
  add_mem' := fun {u v} hu hv S hS =>
    (Finset.sum_congr rfl fun x _ => add_mul (u x) (v x) (chiZ S x)).trans
      (Finset.sum_add_distrib.trans (by rw [hu S hS, hv S hS, add_zero]))
  smul_mem' := fun c {v} hv S hS =>
    (Finset.sum_congr rfl fun x _ => mul_assoc c (v x) (chiZ S x)).trans
      ((Finset.mul_sum Finset.univ (fun x => v x * chiZ S x) c).symm.trans (by rw [hv S hS, mul_zero]))
def vanishChowLattice (n d : ℕ) : Submodule ℤ (IntFun n) where
  carrier := {v | ∀ S : Finset (Fin n), S.card ≤ d → ∑ x : Cube n, v x * chiZ S x = 0}
  zero_mem' := fun _ _ => Finset.sum_eq_zero fun x _ => zero_mul (chiZ _ x)
  add_mem' := fun {u v} hu hv S hS =>
    (Finset.sum_congr rfl fun x _ => add_mul (u x) (v x) (chiZ S x)).trans
      (Finset.sum_add_distrib.trans (by rw [hu S hS, hv S hS, add_zero]))
  smul_mem' := fun c {v} hv S hS =>
    (Finset.sum_congr rfl fun x _ => mul_assoc c (v x) (chiZ S x)).trans
      ((Finset.mul_sum Finset.univ (fun x => v x * chiZ S x) c).symm.trans (by rw [hv S hS, mul_zero]))
def supportWeight {n : ℕ} (φ : IntFun n) : ℕ :=
  (Finset.univ.filter (fun x : Cube n => φ x ≠ 0)).card
def fin3ToInt : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
noncomputable def T_d (n d : ℕ) : Finset (IntFun n) := by
  classical
  exact ((Finset.univ : Finset (Cube n → Fin 3)).image (fun c x => fin3ToInt (c x))).filter
    (fun φ => φ ≠ 0 ∧ φ ∈ vanishChowLattice n d)
noncomputable def expectedRivals (n d : ℕ) : ℝ :=
  (∑ f : BoolFun n, (((chowClass d f).card - 1 : ℕ) : ℝ)) / (Fintype.card (BoolFun n) : ℝ)
def ReverseMinkowskiHypothesis : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℤ (IntFun n)) (Δ : ℝ),
    0 < Δ →
    (∀ P : Submodule ℤ (IntFun n), P ≤ Λ → 0 < latticeRank P →
      Δ ^ (latticeRank P) ≤ latticeDet P) →
    ∀ F : Finset (IntFun n), (∀ v ∈ F, v ∈ Λ ∧ v ≠ 0) →
      ∑ v ∈ F, Real.exp (-Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 *
        (normSqR (intToReal n v) / Δ ^ 2)) ≤ 1 / 2
def ThresholdDegreeCentralHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1)
/-! ## 3. Formal-ball bridge definitions (Zhao–Xu, arXiv:2612.40920v1) -/
def agreeLevels {n : ℕ} (f g : BoolFun n) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun d => ∀ S : Finset (Fin n), S.card ≤ d → chowCoeff f S = chowCoeff g S)
def chowAgree {n : ℕ} (f g : BoolFun n) : ℤ :=
  if h : (agreeLevels f g).Nonempty then ((agreeLevels f g).max' h : ℤ) else -1
noncomputable def chowDist {n : ℕ} (f g : BoolFun n) : ℝ :=
  if f = g then 0 else (2 : ℝ) ^ (-chowAgree f g)
structure ChowSpace (n : ℕ) where
  val : BoolFun n
deriving DecidableEq
@[ext] lemma ChowSpace.ext {n : ℕ} {x y : ChowSpace n} (h : x.val = y.val) : x = y :=
  congrArg ChowSpace.mk h
instance (n : ℕ) : Fintype (ChowSpace n) :=
  Fintype.ofEquiv (BoolFun n)
    { toFun := ChowSpace.mk
      invFun := ChowSpace.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
lemma chowDist_symm {n : ℕ} (f g : BoolFun n) : chowDist f g = chowDist g f := by
  have heq : agreeLevels f g = agreeLevels g f := by
    ext d; rw [agreeLevels, agreeLevels, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, fun S hS => (h.2 S hS).symm⟩, fun h => ⟨h.1, fun S hS => (h.2 S hS).symm⟩⟩
  rw [chowDist, chowDist]
  by_cases h : f = g
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), chowAgree, chowAgree, heq]
lemma chowDist_triangle {n : ℕ} (f g h : BoolFun n) :
    chowDist f h ≤ chowDist f g + chowDist g h := by
  have hnn : ∀ u v : BoolFun n, 0 ≤ chowDist u v := fun u v => by
    rw [chowDist]; split_ifs
    · exact le_refl 0
    · exact zpow_nonneg zero_le_two _
  have hself : ∀ u : BoolFun n, chowDist u u = 0 := fun u => by rw [chowDist, ite_eq_left rfl]
  by_cases hfh : f = h
  · rw [hfh, hself]; exact add_nonneg (hnn h g) (hnn g h)
  by_cases hfg : f = g
  · rw [hfg, hself, zero_add]
  by_cases hgh : g = h
  · rw [hgh, hself, add_zero]
  have hmin : min (chowAgree f g) (chowAgree g h) ≤ chowAgree f h := by
    have hge1 : ∀ u v : BoolFun n, (-1 : ℤ) ≤ chowAgree u v := fun u v => by
      rw [chowAgree]; split_ifs
      · exact le_trans (Int.le.intro 1 rfl) (Int.natCast_nonneg _)
      · exact le_refl (-1)
    by_cases hm : min (chowAgree f g) (chowAgree g h) = -1
    · rw [hm]; exact hge1 f h
    have hm0 : 0 ≤ min (chowAgree f g) (chowAgree g h) :=
      Int.add_one_le_iff.mp (lt_of_le_of_ne (le_min (hge1 f g) (hge1 g h)) (Ne.symm hm))
    set m : ℕ := (min (chowAgree f g) (chowAgree g h)).toNat
    have hmeq : (m : ℤ) = min (chowAgree f g) (chowAgree g h) := Int.toNat_of_nonneg hm0
    have hget : ∀ u v : BoolFun n, (m : ℤ) ≤ chowAgree u v →
        m ≤ n ∧ ∀ S : Finset (Fin n), S.card ≤ m → chowCoeff u S = chowCoeff v S := fun u v hle => by
      rw [chowAgree] at hle; split_ifs at hle with hne
      · have hmem := Finset.mem_filter.mp (Finset.max'_mem (agreeLevels u v) hne)
        exact ⟨(Nat.cast_le.mp hle).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)),
          fun S hS => hmem.2 S (hS.trans (Nat.cast_le.mp hle))⟩
      · exact absurd (le_trans (Int.natCast_nonneg m) hle) (not_le_of_gt (neg_lt_zero.mpr Int.zero_lt_one))
    obtain ⟨hmn, hfg'⟩ := hget f g (hmeq ▸ min_le_left _ _)
    obtain ⟨_, hgh'⟩ := hget g h (hmeq ▸ min_le_right _ _)
    have hm_mem : m ∈ agreeLevels f h :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn),
        fun S hS => (hfg' S hS).trans (hgh' S hS)⟩
    rw [← hmeq, chowAgree, dite_eq_left ⟨m, hm_mem⟩]
    exact Nat.cast_le.mpr (Finset.le_max' (agreeLevels f h) m hm_mem)
  have hmax : chowDist f h ≤ max (chowDist f g) (chowDist g h) := by
    rw [chowDist, chowDist, chowDist, ite_eq_right hfh, ite_eq_right hfg, ite_eq_right hgh]
    rcases le_total (chowAgree f g) (chowAgree g h) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact (zpow_le_zpow_right₀ one_le_two (neg_le_neg hmin)).trans (le_max_left _ _)
    · rw [min_eq_right hle] at hmin
      exact (zpow_le_zpow_right₀ one_le_two (neg_le_neg hmin)).trans (le_max_right _ _)
  exact hmax.trans (max_le (le_add_of_nonneg_right (hnn g h)) (le_add_of_nonneg_left (hnn f g)))
noncomputable instance (n : ℕ) : MetricSpace (ChowSpace n) where
  dist x y := chowDist x.val y.val
  dist_self x := by simp [chowDist]
  dist_comm x y := chowDist_symm x.val y.val
  dist_triangle x y z := chowDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    apply ChowSpace.ext
    by_contra hne
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (chowAgree x.val y.val) := by positivity
    simp [chowDist, hne] at h
    linarith
structure FormalBall (X : Type*) (S : Set ℝ) where
  center : X
  radius : S
@[ext] lemma FormalBall.ext {X : Type*} {S : Set ℝ} {x y : FormalBall X S}
    (hc : x.center = y.center) (hr : x.radius = y.radius) : x = y :=
  congrArg₂ FormalBall.mk hc hr
instance {X : Type*} [MetricSpace X] {S : Set ℝ} : PartialOrder (FormalBall X S) where
  le a b := dist a.center b.center ≤ (a.radius : ℝ) - (b.radius : ℝ)
  le_refl a := by simp
  le_trans a b c hab hbc := by
    calc dist a.center c.center
        ≤ dist a.center b.center + dist b.center c.center := dist_triangle _ _ _
      _ ≤ ((a.radius : ℝ) - (b.radius : ℝ)) + ((b.radius : ℝ) - (c.radius : ℝ)) := add_le_add hab hbc
      _ = (a.radius : ℝ) - (c.radius : ℝ) := by ring
  le_antisymm a b hab hba := by
    have hnn : 0 ≤ dist a.center b.center := dist_nonneg
    have hsym : dist b.center a.center = dist a.center b.center := dist_comm _ _
    have hr : (a.radius : ℝ) = (b.radius : ℝ) := by linarith
    have hd : dist a.center b.center = 0 := by linarith
    exact FormalBall.ext (eq_of_dist_eq_zero hd) (Subtype.ext hr)
def maxShadow {X : Type*} [MetricSpace X] {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (b : FormalBall X S) : Set X :=
  {y : X | b ≤ ⟨y, ⟨0, h0⟩⟩}
noncomputable def chowRadii (n : ℕ) : Set ℝ :=
  {0} ∪ Set.range (fun d : Fin (n + 1) => (2 : ℝ) ^ (-(d.1 : ℤ)))
lemma zero_mem_chowRadii (n : ℕ) : (0 : ℝ) ∈ chowRadii n := Or.inl rfl
lemma pow_neg_mem_chowRadii {n d : ℕ} (hd : d ≤ n) :
    (2 : ℝ) ^ (-(d : ℤ)) ∈ chowRadii n :=
  Or.inr ⟨⟨d, Nat.lt_succ_of_le hd⟩, rfl⟩
noncomputable def chowBall {n : ℕ} (f : BoolFun n) (d : ℕ) (hd : d ≤ n) :
    FormalBall (ChowSpace n) (chowRadii n) :=
  ⟨⟨f⟩, ⟨(2 : ℝ) ^ (-(d : ℤ)), pow_neg_mem_chowRadii hd⟩⟩
noncomputable def ballIsolationIndex {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {d : ℕ | ∃ hd : d ≤ n, maxShadow (zero_mem_chowRadii n) (chowBall f d hd) = {⟨f⟩}}
noncomputable def chowBallCount (n d : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (ChowSpace n)).image
    (fun x => Metric.closedBall x ((2 : ℝ) ^ (-(d : ℤ))))).card
noncomputable def chowClassCount (n d : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (BoolFun n)).image (fun f => chowClass d f)).card
def IsDcpo (P : Type*) [PartialOrder P] : Prop :=
  ∀ D : Set P, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ s : P, IsLUB D s
def FinWayBelow {P : Type*} [PartialOrder P] (F : Finset P) (x : P) : Prop :=
  ∀ (D : Set P) (s : P), D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D s → x ≤ s →
    ∃ d ∈ D, ∃ y ∈ F, y ≤ d
def IsQuasicontinuousDcpo (P : Type*) [PartialOrder P] : Prop :=
  IsDcpo P ∧
  ∀ x : P,
    (∃ F : Finset P, F.Nonempty ∧ FinWayBelow F x) ∧
    (∀ F₁ F₂ : Finset P, F₁.Nonempty → F₂.Nonempty → FinWayBelow F₁ x → FinWayBelow F₂ x →
      ∃ F₃ : Finset P, F₃.Nonempty ∧ FinWayBelow F₃ x ∧
        ∀ z ∈ F₃, (∃ a ∈ F₁, a ≤ z) ∧ (∃ b ∈ F₂, b ≤ z)) ∧
    (∀ y : P, ¬ x ≤ y → ∃ F : Finset P, F.Nonempty ∧ FinWayBelow F x ∧ ∀ z ∈ F, ¬ z ≤ y)
def IsAdmissibleRadiusSet (S : Set ℝ) : Prop :=
  (0 : ℝ) ∈ S ∧ (∀ r ∈ S, (0 : ℝ) ≤ r) ∧
  ∀ r ∈ S, r ≠ 0 → ∃ ε > 0, ∀ s ∈ S, s ≠ r → ε ≤ |s - r|
def AdmissibleSpheresCompact (X : Type*) [MetricSpace X] (S : Set ℝ) : Prop :=
  ∀ (x : X) (r : ℝ), r ∈ S → 0 < r → IsCompact {y : X | dist x y = r}
def ZhaoXuQuasicontinuousHypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (S : Set ℝ),
    IsAdmissibleRadiusSet S → AdmissibleSpheresCompact X S →
    IsQuasicontinuousDcpo (FormalBall X S)
/-! ## 4. The approximation profile and a joint open question -/
/-- The degree-`d` Chow vector of `f`: its Chow coefficients on subsets of size at most `d`. -/
def chowVector {n : ℕ} (d : ℕ) (f : BoolFun n) : {S : Finset (Fin n) // S.card ≤ d} → ℤ :=
  fun S => chowCoeff f S.1
/-- The approximation profile `N_d(f)`: the number of distinct degree-`(d+1)` Chow vectors
    among the functions `g ∈ [f]_d`. -/
def approximationProfile {n : ℕ} (d : ℕ) (f : BoolFun n) : ℕ :=
  ((chowClass d f).image (chowVector (d + 1))).card
/-- The endpoint of the approximation profile: the least level from which `N_k(f) = 1`
    at every subsequent level `k`. -/
noncomputable def profileEndpoint {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {d : ℕ | ∀ k : ℕ, d ≤ k → approximationProfile k f = 1}
def isChangeFun {n : ℕ} (φ : IntFun n) : Prop :=
  ∀ x : Cube n, φ x = -1 ∨ φ x = 0 ∨ φ x = 1
noncomputable def uniformBoolProb (n : ℕ) (P : BoolFun n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
noncomputable def condCollisionProb {n : ℕ} (d : ℕ) (f : BoolFun n) : ℝ :=
  (∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)) / (((chowClass d f).card : ℝ) ^ 2)
def IsSubthresholdProfileSeq (d : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, 2 * (d n + 1) < n) ∧
  Tendsto (fun n : ℕ => (n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) atTop atTop ∧
  Tendsto (fun n : ℕ => (m_nd n (d n) : ℝ) / (A_nd n (d n + 1) - A_nd n (d n))) atTop (nhds 0)
def ConditionalAntiConcentrationHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      condCollisionProb (d n) f ≤
        (2 : ℝ) ^ (-(1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)))))
      atTop (nhds 1)
def SubthresholdExpectedRivalsHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      1 + expectedRivals n (d n + 1) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))
def SubthresholdLatticeThetaHypothesis : Prop :=
  ∀ (Λ : ∀ n : ℕ, Submodule ℤ (IntFun n)) (A s : ℕ → ℝ) (m : ℕ → ℕ)
    (F : ∀ n : ℕ, Finset (IntFun n)),
    (∀ᶠ n in atTop, m n < 2 ^ n ∧ 0 < s n) →
    Tendsto (fun n : ℕ => (m n : ℝ) / s n) atTop (nhds 0) →
    (∀ᶠ n in atTop, ∀ P : Submodule ℤ (IntFun n), P ≤ Λ n → 0 < latticeRank P →
      ((2 : ℝ) ^ (A n / ((2 ^ n - m n : ℕ) : ℝ))) ^ (latticeRank P) ≤ latticeDet P) →
    (∀ᶠ n in atTop, ∀ φ ∈ F n, isChangeFun φ ∧ φ ≠ 0 ∧ φ ∈ Λ n) →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop,
        1 + ∑ φ ∈ F n, (2 : ℝ) ^ (-normSqR (intToReal n φ)) ≤
          (2 : ℝ) ^ ((2 : ℝ) ^ n - A n + δ * s n)
def ChowCollisionHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) / ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))
noncomputable def rmDecayParam {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ) : ℝ :=
  Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 /
    ((2 : ℝ) ^ (A / ((2 ^ n - m : ℕ) : ℝ))) ^ 2
noncomputable def rmShortVectors {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (F : Finset (IntFun n)) : Finset (IntFun n) := by
  classical
  exact F.filter (fun v =>
    (rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v) ≤
      ((2 : ℝ) ^ n - A) * Real.log 2)
noncomputable def rmLargeWeightTail {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (F : Finset (IntFun n)) : Finset (IntFun n) := by
  classical
  exact F.filter (fun v =>
    ((2 : ℝ) ^ n - A) * Real.log 2 <
      (rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v))
def SubthresholdLargeWeightTailHypothesis : Prop :=
  ∀ (Λ : ∀ n : ℕ, Submodule ℤ (IntFun n)) (A s : ℕ → ℝ) (m : ℕ → ℕ)
    (F : ∀ n : ℕ, Finset (IntFun n)),
    (∀ᶠ n in atTop, m n < 2 ^ n ∧ 0 < s n) →
    Tendsto (fun n : ℕ => (m n : ℝ) / s n) atTop (nhds 0) →
    (∀ᶠ n in atTop, ∀ P : Submodule ℤ (IntFun n), P ≤ Λ n → 0 < latticeRank P →
      ((2 : ℝ) ^ (A n / ((2 ^ n - m n : ℕ) : ℝ))) ^ (latticeRank P) ≤ latticeDet P) →
    (∀ᶠ n in atTop, ∀ φ ∈ F n, isChangeFun φ ∧ φ ≠ 0 ∧ φ ∈ Λ n) →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop,
        1 + ∑ φ ∈ rmLargeWeightTail (Λ n) (A n) (m n) (F n),
            (2 : ℝ) ^ (-normSqR (intToReal n φ)) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ n - A n + δ * s n)
def coverBound (N m : ℕ) : ℕ :=
  2 * ∑ i ∈ Finset.range m, Nat.choose (N - 1) i
noncomputable def signPatterns {N m : ℕ} (v : Fin N → (Fin m → ℝ)) : Finset (Fin N → Bool) :=
  by classical
  exact Finset.univ.filter (fun f : Fin N → Bool =>
    ∃ w : Fin m → ℝ, ∀ i : Fin N, 0 < signReal (f i) * ∑ j : Fin m, w j * v i j)
def ThresholdDegreeUpperTailHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1)
def ThresholdDegreeUpperHalfCeilHypothesis : Prop :=
  Tendsto (fun n : ℕ =>
    ((Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ (n + 1) / 2)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ))
    atTop (nhds 1)
open MeasureTheory
abbrev SubsetsLe (n k : ℕ) := {S : Finset (Fin n) // S.card ≤ k}
noncomputable def torusCube (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ))
def torusPhase {n k : ℕ} (η : SubsetsLe n k → ℝ) (x : Cube n) : ℝ :=
  ∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0
noncomputable def torusKernel {n k : ℕ} (η : SubsetsLe n k → ℝ) : ℝ :=
  ∏ x : Cube n, (Real.cos (Real.pi * torusPhase η x)) ^ 2
noncomputable def majorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  {η ∈ torusCube n k | ∀ x : Cube n, |torusPhase η x| ≤ 1 / 2}
noncomputable def minorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  torusCube n k \ majorArc n k
def MinorArcIntegralHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ∫ η in minorArc n (d n + 1), torusKernel η ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))
noncomputable def distZ (y : ℝ) : ℝ := |y - (round y : ℝ)|
noncomputable def torusEnergy {n k : ℕ} (η : SubsetsLe n k → ℝ) : ℝ :=
  ∑ x : Cube n, (distZ (torusPhase η x)) ^ 2
noncomputable def farMinorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  {η ∈ minorArc n k | (Real.log 2 / Real.pi ^ 2) * A_nd n k ≤ torusEnergy η}
noncomputable def nearMinorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  minorArc n k \ farMinorArc n k
def NearIntegerMinorArcHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ∫ η in nearMinorArc n (d n + 1), torusKernel η ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))
noncomputable def nearGap (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ))
noncomputable def nearThresholdSeq (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / 2 - nearGap n) - 1
def IsLogSubthresholdProfileSeq (d : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0)
def IsLinearSubthresholdProfileSeq (d : ℕ → ℕ) : Prop :=
  IsSubthresholdProfileSeq d ∧ Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)
noncomputable def sumTwoPowCard (n k : ℕ) : ℝ :=
  ∑ S : SubsetsLe n k, (2 : ℝ) ^ S.1.card
def IsConstFracSubthresholdSeq (d : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, c < 1 / 2 ∧ ∀ᶠ n : ℕ in atTop, ((d n + 1 : ℕ) : ℝ) ≤ c * (n : ℝ)
def initSubset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k + 1)
noncomputable def nearMinorArcWitness (n k : ℕ) : SubsetsLe n k → ℝ :=
  fun S => if S.1 ⊆ initSubset n k then
    (-1 : ℝ) ^ (k - S.1.card) * (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ))
  else 0
def ConstFracNearMinorArcHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsConstFracSubthresholdSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      (∫ η in nearMinorArc n (d n + 1), torusKernel η) ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))
noncomputable def finErasureProb (Λ : Type) [Fintype Λ] (P : Finset Λ → Prop) (t : ℝ) : ℝ :=
  letI := Classical.decPred P
  ∑ U ∈ Finset.univ.filter P, t ^ U.card * (1 - t) ^ (Fintype.card Λ - U.card)
noncomputable def orbitFinset {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T : Finset Λ) : Finset (Finset Λ) :=
  letI := Classical.decPred (fun U : Finset Λ => ∃ g ∈ Γ, U = T.image g)
  Finset.univ.filter (fun U : Finset Λ => ∃ g ∈ Γ, U = T.image g)
noncomputable def orbitCard {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T : Finset Λ) : ℕ := (orbitFinset Γ T).card
noncomputable def phiParam {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (s : ℕ) : ℝ :=
  sInf { x : ℝ | ∃ T : Finset Λ, T.card = s ∧ x = Real.log (orbitCard Γ T : ℝ) }
noncomputable def a1Param {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) : ℝ :=
  sSup { x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ Fintype.card Λ ∧ (s : ℝ) ^ 2 < phiParam Γ s ∧ x = phiParam Γ s }
noncomputable def biasedWeight {Λ : Type*} [Fintype Λ] (u : ℝ) (U : Finset Λ) : ℝ :=
  u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card)
noncomputable def biasedExpect (Λ : Type*) [Fintype Λ] (u : ℝ) (f : Finset Λ → ℝ) : ℝ :=
  ∑ U : Finset Λ, biasedWeight u U * f U
noncomputable def biasedCoordChar (u : ℝ) (b : Bool) : ℝ :=
  if b then Real.sqrt ((1 - u) / u) else -Real.sqrt (u / (1 - u))
noncomputable def biasedChar {Λ : Type*} [DecidableEq Λ] (u : ℝ) (S U : Finset Λ) : ℝ :=
  ∏ i ∈ S, biasedCoordChar u (decide (i ∈ U))
noncomputable def biasedFourier (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (u : ℝ) (f : Finset Λ → ℝ) (S : Finset Λ) : ℝ :=
  biasedExpect Λ u (fun U => f U * biasedChar u S U)
def LowDegreeShellDecayHypothesis : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ],
        ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
          ∀ (P : Finset Λ → Prop),
            let μ := finErasureProb Λ P u
            let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
            μ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
            (∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2) ≤
              (c / 4) * (n : ℝ) * Real.log (n : ℝ) * (μ * (1 - μ)) →
            (∀ S : Finset Λ, S.card = Nat.sqrt n →
              (∑ T ∈ Finset.univ.filter (fun T : Finset Λ =>
                  S ⊆ T ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
                (biasedFourier Λ u ind T) ^ 2) ≤
                Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ))) →
            (∑ T ∈ Finset.univ.filter (fun T : Finset Λ =>
                n / 16 < T.card ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
              (biasedFourier Λ u ind T) ^ 2) <
              (1 / 2 : ℝ) * (μ * (1 - μ))


/-! ## Compared Theorem Statements (78) -/
theorem detDeg_le_threshDeg {n : ℕ} (f : BoolFun n) : detDeg f ≤ threshDeg f := sorry
theorem proposition_many (γ : ℝ) (hγ0 : 0 < γ) (_hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - (2 : ℝ) ^ (-((1 - γ - ε) * RParam n)) ≤
        ((Finset.univ.filter (fun f : BoolFun n =>
          ∀ r < lowerDeg n, (2 : ℝ) ^ (γ * RParam n) ≤ ((chowClass r f).card : ℝ))).card : ℝ) /
          (Fintype.card (BoolFun n) : ℝ) := sorry
theorem tendsto_prob_detDeg_ge_lowerDeg :
    Filter.Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      Filter.atTop (nhds 1) := sorry
theorem expectedRivals_eq (n d : ℕ) :
    expectedRivals n d = ∑ φ ∈ T_d n d, (2 : ℝ) ^ (-(supportWeight φ : ℝ)) := sorry
theorem lemma_weighted (hRM : ReverseMinkowskiHypothesis) {d : ℕ → ℕ}
    (hd : ∀ᶠ n in atTop, d n < n)
    (hA : Tendsto (fun n : ℕ => A_nd n (d n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => expectedRivals n (d n)) atTop (nhds 0) := sorry
theorem location_bounds (hRM : ReverseMinkowskiHypothesis) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem thm_A (hRM : ReverseMinkowskiHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem cor_gap (hRM : ReverseMinkowskiHypothesis) (hTD : ThresholdDegreeCentralHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem thm_B_square {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    probUndet n (d + 1) ≤ probUndet n d ^ 2 := sorry
theorem thm_B_median_step {n : ℕ} (hn : 1 ≤ n) :
    lowerMedian n ≤ lowerMedian (n + 1) ∧ lowerMedian (n + 1) ≤ lowerMedian n + 1 := sorry
theorem thm_B_upper_tail {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    probUndet n (lowerMedian n + r) ≤ ((2 : ℝ)⁻¹) ^ (2 ^ r) := sorry
theorem thm_B_lower_tail {n : ℕ} (_hn : 1 ≤ n) (r : ℕ) :
    probLt n (lowerMedian n - r) ≤ ((2 : ℝ)⁻¹) ^ (2 ^ r) := sorry
theorem thm_lattice {n k : ℕ} (hk : k ≤ n) {P : Submodule ℤ (IntFun n)}
    (hPL : P ≤ degLeLattice n k) (hr : 0 < latticeRank P) :
    A_nd n k / (m_nd n k : ℝ) ≤ Real.logb 2 (latticeDet P) / (latticeRank P : ℝ) := sorry
theorem chowDist_ultrametric {n : ℕ} (f g h : BoolFun n) :
    chowDist f h ≤ max (chowDist f g) (chowDist g h) := sorry
theorem closedBall_eq_chowClass {n : ℕ} (f : BoolFun n) {d : ℕ} (hd : d ≤ n) :
    {g : BoolFun n | chowDist f g ≤ (2 : ℝ) ^ (-(d : ℤ))} = (chowClass d f : Set (BoolFun n)) := sorry
theorem detDeg_eq_ballIsolationIndex {n : ℕ} (f : BoolFun n) :
    detDeg f = ballIsolationIndex f := sorry
theorem chowBallCount_eq_chowClassCount {n d : ℕ} (hd : d ≤ n) :
    chowBallCount n d = chowClassCount n d := sorry
theorem chowFormalBall_isQuasicontinuous (hZX : ZhaoXuQuasicontinuousHypothesis) (n : ℕ) :
    IsQuasicontinuousDcpo (FormalBall (ChowSpace n) (chowRadii n)) := sorry
theorem approximationProfile_covering {n : ℕ} (d : ℕ) (f : BoolFun n) :
    (∃ C : Finset (ChowSpace n),
      C.card = approximationProfile d f ∧
      (∀ c ∈ C, c ∈ Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ)))) ∧
      Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))) ⊆
        ⋃ c ∈ C, Metric.closedBall c ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) ∧
    (∀ C : Finset (ChowSpace n),
      Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))) ⊆
        ⋃ c ∈ C, Metric.closedBall c ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) →
      approximationProfile d f ≤ C.card) := sorry
theorem approximationProfile_endpoint {n : ℕ} (f : BoolFun n) (d : ℕ) :
    (chowClass d f = {f} ↔ detDeg f ≤ d) ∧
    (detDeg f ≤ d → approximationProfile d f = 1) := sorry
theorem profile_eventually_one_iff {n : ℕ} (f : BoolFun n) (d : ℕ) :
    (∀ k : ℕ, d ≤ k → approximationProfile k f = 1) ↔ detDeg f ≤ d := sorry
theorem approximationProfile_le_min {n : ℕ} (d : ℕ) (f : BoolFun n) :
    approximationProfile d f ≤ min ((2 ^ n + 1) ^ (Nat.choose n (d + 1))) (chowClass d f).card := sorry
theorem approximationProfile_le_congruence {n d : ℕ} (hd : d + 1 ≤ n) (f : BoolFun n) :
    approximationProfile d f ≤ (2 ^ (n - d - 1) + 1) ^ (Nat.choose n (d + 1)) := sorry
theorem approximationProfile_ge_inv_condCollisionProb {n : ℕ} (d : ℕ) (f : BoolFun n) :
    (condCollisionProb d f)⁻¹ ≤ (approximationProfile d f : ℝ) := sorry
theorem typicalClass_lower_bound {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * (A_nd n (d n + 1) - A_nd n (d n))) ≤
        ((chowClass (d n) f).card : ℝ)))
      atTop (nhds 1) := sorry
theorem reverseMinkowskiHypothesis : ReverseMinkowskiHypothesis := sorry
theorem lemma_weighted_unconditional {d : ℕ → ℕ}
    (hd : ∀ᶠ n in atTop, d n < n)
    (hA : Tendsto (fun n : ℕ => A_nd n (d n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => expectedRivals n (d n)) atTop (nhds 0) := sorry
theorem location_bounds_unconditional :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
        lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem thm_A_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
        |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem thm_A_formalBall_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (ballIsolationIndex f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem thm_A_approximationProfile_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (profileEndpoint f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem card_signPatterns_le_coverBound :
    ∀ (N : ℕ), 1 ≤ N → ∀ (m : ℕ) (v : Fin N → (Fin m → ℝ)),
      (signPatterns v).card ≤ coverBound N m := sorry
theorem card_threshDeg_le_coverBound (n d : ℕ) :
    (Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)).card ≤
      coverBound (2 ^ n) (m_nd n d) := sorry
theorem prob_threshDeg_le_half_odd {n : ℕ} (hn : Odd n) :
    ((Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ n / 2)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤ 1 / 2 := sorry
theorem prob_threshDeg_lt_half_le {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.univ.filter (fun f : BoolFun n => threshDeg f < n / 2)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤
        Real.exp (-((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2) := sorry
theorem tendsto_prob_threshDeg_ge_half_floor :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => n / 2 ≤ threshDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem tendsto_prob_threshDeg_lower_tail {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          -ε < ((threshDeg f : ℝ) - (n : ℝ) / 2) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem cor_gap_lower_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          1 / 2 - ε < ((threshDeg f : ℝ) - (detDeg f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry

-- Torus Fourier inversion, major-arc bound, and minor-arc reduction (H3c -> H2c): 6 results
theorem collisionProb_eq_torus_integral (n k : ℕ) :
    ((Finset.univ.filter (fun p : BoolFun n × BoolFun n => SameChowUpTo k p.1 p.2)).card : ℝ) /
      ((Fintype.card (BoolFun n) : ℝ) ^ 2) =
      ∫ η in torusCube n k, torusKernel η := sorry
theorem gaussian_integral_eq_exact (n k : ℕ) :
    ∫ η : SubsetsLe n k → ℝ,
        Real.exp (-Real.pi ^ 2 * ∑ x : Cube n, (torusPhase η x) ^ 2) =
      Real.pi ^ (-(m_nd n k : ℝ) / 2) * (2 : ℝ) ^ (-A_nd n k) := sorry
theorem majorArc_integral_le (n k : ℕ) :
    ∫ η in majorArc n k, torusKernel η ≤ (2 : ℝ) ^ (-A_nd n k) := sorry
theorem collisionProb_eq_majorArc_add_minorArc (n k : ℕ) :
    ((Finset.univ.filter (fun p : BoolFun n × BoolFun n => SameChowUpTo k p.1 p.2)).card : ℝ) /
      ((Fintype.card (BoolFun n) : ℝ) ^ 2) =
      (∫ η in majorArc n k, torusKernel η) + (∫ η in minorArc n k, torusKernel η) := sorry
theorem farMinorArc_integral_le (n k : ℕ) :
    ∫ η in farMinorArc n k, torusKernel η ≤ (2 : ℝ) ^ (-A_nd n k) := sorry
theorem minorArc_integral_eq_far_add_near (n k : ℕ) :
    ∫ η in minorArc n k, torusKernel η =
      (∫ η in farMinorArc n k, torusKernel η) + (∫ η in nearMinorArc n k, torusKernel η) := sorry
theorem abs_eta_le_of_torusEnergy {n k : ℕ} {η : SubsetsLe n k → ℝ} (hη : η ∈ torusCube n k)
    (S : SubsetsLe n k) :
    |η S| ≤ (3 * (n : ℝ) + 3) ^ (k - S.1.card) *
      (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) * Real.sqrt (torusEnergy η) := sorry
theorem thm_approximationProfile_lower_const_unconditional (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d + 1) - A_nd n d) ≤
        Real.logb 2 (approximationProfile d f : ℝ)))
      atTop (nhds 1) := sorry
theorem not_subthresholdLatticeThetaHypothesis : ¬ SubthresholdLatticeThetaHypothesis := sorry
theorem not_subthresholdLargeWeightTailHypothesis : ¬ SubthresholdLargeWeightTailHypothesis := sorry
theorem isSubthresholdProfileSeq_nearThresholdSeq : IsSubthresholdProfileSeq nearThresholdSeq := sorry
theorem tendsto_prob_profile_lower_nearThresholdSeq_zero :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - 1 / 2) * (A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n)) ≤
        Real.logb 2 (approximationProfile (nearThresholdSeq n) f : ℝ)))
      atTop (nhds 0) := sorry
theorem not_conditionalAntiConcentrationHypothesis : ¬ ConditionalAntiConcentrationHypothesis := sorry
theorem not_subthresholdExpectedRivalsHypothesis : ¬ SubthresholdExpectedRivalsHypothesis := sorry
theorem not_chowCollisionHypothesis : ¬ ChowCollisionHypothesis := sorry
theorem not_minorArcIntegralHypothesis : ¬ MinorArcIntegralHypothesis := sorry
theorem not_nearIntegerMinorArcHypothesis : ¬ NearIntegerMinorArcHypothesis := sorry
theorem isLinearSubthresholdProfileSeq_of_log {d : ℕ → ℕ} (hd : IsLogSubthresholdProfileSeq d) :
    IsLinearSubthresholdProfileSeq d := sorry
theorem not_isLinearSubthresholdProfileSeq_nearThresholdSeq :
    ¬ IsLinearSubthresholdProfileSeq nearThresholdSeq := sorry
theorem thm_approximationProfile_lower_unconditional_of_linear_regime {d : ℕ → ℕ}
    (hd : IsLinearSubthresholdProfileSeq d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := sorry
theorem thm_normalizedProfile_lower_half_unconditional_of_linear_regime {d : ℕ → ℕ}
    (hd : IsLinearSubthresholdProfileSeq d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * ((n : ℝ) / 2) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)))
      atTop (nhds 1) := sorry
theorem nearMinorArc_eq_empty_of_l2_bound {n k : ℕ}
    (hbound : 4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) *
      max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 < (2 : ℝ) ^ n) :
    nearMinorArc n k = ∅ := sorry
theorem collisionProb_le_two_mul_rpow_of_twentieth {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 20) :
    ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) /
        ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        2 * (2 : ℝ) ^ (-A_nd n (d n + 1)) := sorry
theorem thm_approximationProfile_lower_unconditional_of_twentieth {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 20)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := sorry
theorem torusEnergy_nearMinorArcWitness {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    torusEnergy (nearMinorArcWitness n k) = (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 2) := sorry
theorem nearMinorArc_nonempty_of_two_pow_lt {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n)
    (hlt : (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 2) < (Real.log 2 / Real.pi ^ 2) * A_nd n k) :
    (nearMinorArc n k).Nonempty := sorry
theorem nearMinorArc_nonempty_of_fifth :
    ∀ᶠ n : ℕ in atTop, (nearMinorArc n (n / 5)).Nonempty := sorry
theorem isConstFracSubthresholdSeq_of_linear {d : ℕ → ℕ}
    (hd : IsLinearSubthresholdProfileSeq d) :
    IsConstFracSubthresholdSeq d := sorry
theorem isSubthresholdProfileSeq_of_constFrac {d : ℕ → ℕ}
    (hd : IsConstFracSubthresholdSeq d) :
    IsSubthresholdProfileSeq d := sorry
theorem not_isConstFracSubthresholdSeq_nearThresholdSeq :
    ¬ IsConstFracSubthresholdSeq nearThresholdSeq := sorry
theorem thm_approximationProfile_lower_of_constFracNearMinorArc
    (hH : ConstFracNearMinorArcHypothesis)
    {d : ℕ → ℕ} (hd : IsConstFracSubthresholdSeq d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := sorry
theorem a1Param_bounds_of_transitive {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (htrans : ∀ x y : Λ, ∃ g ∈ Γ, g x = y)
    (hcard : 3 ≤ Fintype.card Λ) :
    Real.log (Fintype.card Λ : ℝ) ≤ a1Param Γ ∧
      a1Param Γ ≤ (Fintype.card Λ : ℝ) * Real.log 2 := sorry
theorem friedgut_kalai_biased {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (hcard : 2 ≤ Fintype.card Λ) (Γ : Subgroup (Equiv.Perm Λ))
    (htrans : ∀ x y : Λ, ∃ g ∈ Γ, g x = y) (P : Finset Λ → Prop)
    (hmono : ∀ U V : Finset Λ, U ⊆ V → P U → P V)
    (hinv : ∀ g ∈ Γ, ∀ U : Finset Λ, P (U.image g) ↔ P U)
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 64 : ℝ) * Real.log (Fintype.card Λ : ℝ) *
      finErasureProb Λ P u * (1 - finErasureProb Λ P u) ≤
      deriv (finErasureProb Λ P) u := sorry
theorem orbit_generalized_influence_le {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (P : Finset Λ → Prop)
    (hinv : ∀ g ∈ Γ, ∀ U : Finset Λ, P (U.image g) ↔ P U)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (S : Finset Λ) (hS : 1 ≤ S.card) (D : ℕ) :
    let μ := finErasureProb Λ P u
    let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
    (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S ⊆ T ∧ T.card ≤ D),
      (biasedFourier Λ u ind T) ^ 2) ≤
      ((D.choose S.card : ℝ) / (orbitCard Γ S : ℝ)) * (μ * (1 - μ)) := sorry
theorem upperHalfCeil_of_lowDegreeShellDecay (hL : LowDegreeShellDecayHypothesis) :
    ThresholdDegreeUpperHalfCeilHypothesis := sorry
theorem cor_gap_of_lowDegreeShellDecay (hL : LowDegreeShellDecayHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry
theorem lowDegreeShellDecay_unconditional : LowDegreeShellDecayHypothesis := sorry
theorem thresholdDegreeUpperHalfCeil_unconditional : ThresholdDegreeUpperHalfCeilHypothesis := sorry
theorem thresholdDegreeCentral_unconditional : ThresholdDegreeCentralHypothesis := sorry
theorem cor_gap_fully_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := sorry

end Anthony2026
