module

public import Anthony2026.ApproximationProfile
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Torus Fourier Inversion and Major-Arc Reduction for Subthreshold Chow Collisions

Attacks the open approximation-profile leaf `ChowCollisionHypothesis` (Node H2c, equivalent to
`SubthresholdExpectedRivalsHypothesis` H1b) via Fourier inversion on the congruence-reduced
torus `[-1/2, 1/2]^{m_{n, k}}`:

1. **Exact torus Fourier inversion** (`collisionProb_eq_torus_integral`, proved outright):
   Using the congruence-reduced indicator basis `v_S(φ) = ∑_{x : S ⊆ pos(x)} φ(x) ∈ ℤ`
   (related to Chow differences via Anthony's Equation 2.1), the global Chow collision
   probability equals
   `Pr(C_k(f) = C_k(g)) = ∫_{η ∈ [-1/2, 1/2]^{m_{n,k}}} ∏_{x ∈ Q_n} cos²(π ψ_η(x)) dη`,
   where `ψ_η(x) = ∑_{S ⊆ pos(x), |S| ≤ k} η_S`.
2. **Exact Parseval–Gaussian major-arc integral** (`gaussian_integral_eq_exact`, proved outright):
   By Parseval on the Boolean cube and the upper-triangular Jacobian `det = ∏_{|S| ≤ k} 2^{-|S|}`,
   `∫_{ℝ^{m_{n,k}}} exp(-π² ∑_x ψ_η(x)²) dη = π^{-m_{n,k}/2} · 2^{-A_{n,k}}`.
3. **Unconditional major-arc bound** (`majorArc_integral_le`, proved outright):
   On the major arc `M_{n,k} = {η ∈ [-1/2, 1/2]^{m_{n,k}} | ∀ x, |ψ_η(x)| ≤ 1/2}`,
   `cos²(π y) ≤ exp(-π² y²)` yields `∫_{M_{n,k}} Φ_{n,k}(η) dη ≤ 2^{-A_{n,k}}` with zero
   asymptotic loss.
4. **Minor-arc reduction** (`chowCollision_of_minorArc`, `thm_approximationProfile_lower_of_minorArc`):
   Splits the torus integral into major and minor arcs (`collisionProb_eq_majorArc_add_minorArc`)
   and reduces `ChowCollisionHypothesis` (H2c) and the hard direction of the approximation profile
   to the strictly smaller open leaf `MinorArcIntegralHypothesis` (Node H3c).
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter MeasureTheory

/-! ## Section 1: Congruence-reduced torus kernel and major/minor arcs -/

/-- Subsets of `Fin n` of cardinality at most `k`. -/
abbrev SubsetsLe (n k : ℕ) := {S : Finset (Fin n) // S.card ≤ k}

/-- The unit torus fundamental domain `[-1/2, 1/2]^{SubsetsLe n k}`. -/
noncomputable def torusCube (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ))

/-- Phase function `ψ_η(x) = ∑_{S ⊆ pos(x), |S| ≤ k} η_S`. -/
def torusPhase {n k : ℕ} (η : SubsetsLe n k → ℝ) (x : Cube n) : ℝ :=
  ∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0

/-- Nonnegative Fourier kernel `Φ_{n, k}(η) = ∏_{x ∈ Cube n} cos²(π ψ_η(x))`. -/
noncomputable def torusKernel {n k : ℕ} (η : SubsetsLe n k → ℝ) : ℝ :=
  ∏ x : Cube n, (Real.cos (Real.pi * torusPhase η x)) ^ 2

/-- Major arc: points in `torusCube n k` where every cube coordinate satisfies `|ψ_η(x)| ≤ 1/2`. -/
noncomputable def majorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  {η ∈ torusCube n k | ∀ x : Cube n, |torusPhase η x| ≤ 1 / 2}

/-- Minor arc: complement of `majorArc n k` in `torusCube n k`. -/
noncomputable def minorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  torusCube n k \ majorArc n k

lemma continuous_torusPhase {n k : ℕ} (x : Cube n) :
    Continuous (fun η : SubsetsLe n k → ℝ => torusPhase η x) := by
  unfold torusPhase
  classical
  have hgen : ∀ s : Finset (SubsetsLe n k),
      Continuous (fun η : SubsetsLe n k → ℝ =>
        ∑ S ∈ s, if ∀ i ∈ S.1, x i = true then η S else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      have hfun : (fun η : SubsetsLe n k → ℝ => ∑ S ∈ insert a s, if ∀ i ∈ S.1, x i = true then η S else 0) =
          fun η => (if ∀ i ∈ a.1, x i = true then η a else 0) +
            ∑ S ∈ s, if ∀ i ∈ S.1, x i = true then η S else 0 :=
        funext (fun _ => Finset.sum_insert ha)
      rw [hfun]
      refine Continuous.add ?_ ih
      by_cases h : ∀ i ∈ a.1, x i = true
      · have h1 : (fun η : SubsetsLe n k → ℝ => if ∀ i ∈ a.1, x i = true then η a else 0) = fun η => η a :=
          funext (fun _ => ite_eq_left_iff.mpr (fun hn => absurd h hn))
        rw [h1]; exact continuous_apply a
      · have h2 : (fun η : SubsetsLe n k → ℝ => if ∀ i ∈ a.1, x i = true then η a else 0) = fun _ => 0 :=
          funext (fun _ => ite_eq_right_iff.mpr (fun hp => absurd hp h))
        rw [h2]; exact continuous_const
  exact hgen Finset.univ

lemma continuous_torusKernel {n k : ℕ} :
    Continuous (torusKernel (n := n) (k := k)) := by
  unfold torusKernel
  classical
  have hgen : ∀ s : Finset (Cube n),
      Continuous (fun η : SubsetsLe n k → ℝ =>
        ∏ x ∈ s, (Real.cos (Real.pi * torusPhase η x)) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      have hfun : (fun η : SubsetsLe n k → ℝ => ∏ x ∈ insert a s, (Real.cos (Real.pi * torusPhase η x)) ^ 2) =
          fun η => (Real.cos (Real.pi * torusPhase η a)) ^ 2 *
            ∏ x ∈ s, (Real.cos (Real.pi * torusPhase η x)) ^ 2 :=
        funext (fun _ => Finset.prod_insert ha)
      rw [hfun]
      exact ((Real.continuous_cos.comp (continuous_const.mul (continuous_torusPhase a))).pow 2).mul ih
  exact hgen Finset.univ

/-- Congruence-reduced integer coordinate `v_S(f, g) = ∑_{x : S ⊆ pos(x)} (f(x) - g(x)) / 2 ∈ ℤ`. -/
def reducedDiff {n : ℕ} (f g : BoolFun n) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Cube n, if ∀ i ∈ S, x i = true then (boolValZ f x - boolValZ g x) / 2 else 0

lemma boolValZ_sub_div_two_mul_two {n : ℕ} (f g : BoolFun n) (x : Cube n) :
    2 * ((boolValZ f x - boolValZ g x) / 2) = boolValZ f x - boolValZ g x := by
  unfold boolValZ signInt
  cases f x <;> cases g x <;> norm_num

/-- `reducedDiff f g S` equals `(∑_{T ⊆ S} (c_T(f) - c_T(g))) / 2^{|S|+1}`. -/
lemma two_pow_mul_reducedDiff {n : ℕ} (f g : BoolFun n) (S : Finset (Fin n)) :
    (2 : ℤ) ^ (S.card + 1) * reducedDiff f g S =
      ∑ T ∈ S.powerset, (chowCoeff f T - chowCoeff g T) := by
  have hexp : ∑ T ∈ S.powerset, (chowCoeff f T - chowCoeff g T) =
      ∑ x : Cube n, (boolValZ f x - boolValZ g x) * ∏ i ∈ S, (1 + signInt (x i)) := by
    simp only [chowCoeff, fourierCoeffZ]
    have hsub1 : ∀ T : Finset (Fin n),
        (∑ x : Cube n, boolValZ f x * chiZ T x) - (∑ x : Cube n, boolValZ g x * chiZ T x) =
          ∑ x : Cube n, (boolValZ f x * chiZ T x - boolValZ g x * chiZ T x) :=
      fun T => (Finset.sum_sub_distrib _ _).symm
    simp_rw [hsub1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have hsub2 : ∑ T ∈ S.powerset, (boolValZ f x * chiZ T x - boolValZ g x * chiZ T x) =
        (boolValZ f x - boolValZ g x) * ∑ T ∈ S.powerset, chiZ T x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _; ring
    rw [hsub2, Finset.prod_one_add]
    rfl
  rw [hexp]
  unfold reducedDiff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · have hprod : ∏ i ∈ S, (1 + signInt (x i)) = (2 : ℤ) ^ S.card := by
      calc ∏ i ∈ S, (1 + signInt (x i))
          = ∏ _i ∈ S, (2 : ℤ) :=
            Finset.prod_congr rfl (fun i hi => by simp only [hx i hi, signInt_true]; norm_num)
        _ = (2 : ℤ) ^ S.card := by simp
    rw [hprod, pow_succ']
    have h2 := boolValZ_sub_div_two_mul_two f g x
    calc (2 : ℤ) * (2 : ℤ) ^ S.card * ((boolValZ f x - boolValZ g x) / 2)
        = (2 : ℤ) ^ S.card * (2 * ((boolValZ f x - boolValZ g x) / 2)) := by ring
      _ = (2 : ℤ) ^ S.card * (boolValZ f x - boolValZ g x) := by rw [h2]
      _ = (boolValZ f x - boolValZ g x) * (2 : ℤ) ^ S.card := by ring
  · push Not at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hprod : ∏ j ∈ S, (1 + signInt (x j)) = 0 := by
      apply Finset.prod_eq_zero hi
      cases hx' : x i
      · simp
      · exact absurd hx' hxi
    rw [hprod, mul_zero, mul_zero]

/-- Uni-triangular equivalence: `SameChowUpTo k f g` holds iff `reducedDiff f g S = 0`
    for every `|S| ≤ k`. -/
lemma sameChowUpTo_iff_reducedDiff_eq_zero {n k : ℕ} (f g : BoolFun n) :
    SameChowUpTo k f g ↔ ∀ S : SubsetsLe n k, reducedDiff f g S.1 = 0 := by
  constructor
  · intro h ⟨S, hS⟩
    have h0 : (2 : ℤ) ^ (S.card + 1) * reducedDiff f g S = 0 := by
      rw [two_pow_mul_reducedDiff]
      apply Finset.sum_eq_zero
      intro T hT
      have hTcard : T.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS
      rw [h T hTcard, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  · intro h S hS
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | _ m ih =>
      have hsum0 : ∑ T ∈ S.powerset, (chowCoeff f T - chowCoeff g T) = 0 := by
        rw [← two_pow_mul_reducedDiff, h ⟨S, hcard ▸ hS⟩, mul_zero]
      have hS_mem : S ∈ S.powerset := Finset.mem_powerset_self S
      rw [← Finset.add_sum_erase _ _ hS_mem] at hsum0
      have hrest : ∑ T ∈ S.powerset.erase S, (chowCoeff f T - chowCoeff g T) = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
        have hTne : T ≠ S := Finset.ne_of_mem_erase hT
        have hTlt : T.card < m := hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
        have hTk : T.card ≤ k := (Finset.card_le_card hTsub).trans hS
        rw [ih T.card hTlt T hTk rfl, sub_self]
      rw [hrest, add_zero] at hsum0
      exact sub_eq_zero.mp hsum0

/-! ## Section 2: Exact Torus Fourier Inversion -/

/-- 1D Fourier orthogonality on `[-1/2, 1/2]`:
    `∫ t in Icc (-1/2) (1/2), exp(2π i a t) = if a = 0 then 1 else 0`. -/
lemma setIntegral_exp_two_pi_I_mul_int (a : ℤ) :
    ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) =
      if a = 0 then (1 : ℂ) else 0 := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  by_cases ha : a = 0
  · subst ha
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const]
    norm_num
  · simp only [ha, ite_false]
    let c : ℂ := 2 * Real.pi * Complex.I * (a : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr ha
    let F : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      have h3 := h2.div_const c
      simpa [F, mul_div_cancel_right₀ _ hc_ne] using h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume (-1 / 2) (1 / 2) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have hper : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have hdiff : c * ((1 / 2 : ℝ) : ℂ) = c * ((-1 / 2 : ℝ) : ℂ) + (a : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Single-coordinate identity:
    `cos²(π α) = (1/4) ∑_{s₁, s₂ ∈ Bool} exp(2π i · ((sign s₁ - sign s₂) / 2) · α)`. -/
lemma cos_sq_pi_eq_avg_exp (α : ℝ) :
    ((Real.cos (Real.pi * α) ^ 2 : ℝ) : ℂ) =
      (1 / 4 : ℂ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
        Complex.exp (2 * Real.pi * Complex.I * (((signInt b₁ - signInt b₂) / 2 : ℤ) : ℂ) * (α : ℂ)) := by
  simp only [Fintype.sum_bool, signInt_true, signInt_false]
  norm_num
  rw [Complex.cos, neg_mul]
  have he1 : Complex.exp (Real.pi * (α : ℂ) * Complex.I) * Complex.exp (Real.pi * (α : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-(Real.pi * (α : ℂ) * Complex.I)) * Complex.exp (-(Real.pi * (α : ℂ) * Complex.I)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (α : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he3 : Complex.exp (Real.pi * (α : ℂ) * Complex.I) * Complex.exp (-(Real.pi * (α : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hneg : Complex.exp (-(2 * Real.pi * Complex.I * (α : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (-1 : ℂ) * (α : ℂ)) := by
    congr 1; ring
  calc ((Complex.exp (Real.pi * (α : ℂ) * Complex.I) +
          Complex.exp (-(Real.pi * (α : ℂ) * Complex.I))) / 2) ^ 2
      = (1 / 4 : ℂ) * (Complex.exp (Real.pi * (α : ℂ) * Complex.I) * Complex.exp (Real.pi * (α : ℂ) * Complex.I) +
          2 * (Complex.exp (Real.pi * (α : ℂ) * Complex.I) * Complex.exp (-(Real.pi * (α : ℂ) * Complex.I))) +
          Complex.exp (-(Real.pi * (α : ℂ) * Complex.I)) * Complex.exp (-(Real.pi * (α : ℂ) * Complex.I))) := by ring
    _ = (1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) + 2 * 1 +
          Complex.exp (-(2 * Real.pi * Complex.I * (α : ℂ)))) := by rw [he1, he2, he3]
    _ = (1 / 4 : ℂ) * (1 + Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) +
          (Complex.exp (-(2 * Real.pi * Complex.I * (α : ℂ))) + 1)) := by ring

/-- Pointwise Fourier expansion of `torusKernel η` as the expectation over `(f, g)`. -/
lemma torusKernel_eq_avg_exp {n k : ℕ} (η : SubsetsLe n k → ℝ) :
    ((torusKernel η : ℝ) : ℂ) =
      (1 / ((Fintype.card (BoolFun n) : ℂ) ^ 2)) *
        ∑ p : BoolFun n × BoolFun n,
          ∏ S : SubsetsLe n k,
            Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (η S : ℂ)) := by
  unfold torusKernel
  rw [Complex.ofReal_prod]
  simp_rw [cos_sq_pi_eq_avg_exp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_cube]
  have hcard : (1 / 4 : ℂ) ^ (2 ^ n) = 1 / ((Fintype.card (BoolFun n) : ℂ) ^ 2) := by
    rw [card_boolFun]
    push_cast
    rw [one_div_pow, ← pow_mul, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (2 ^ n)]
  rw [hcard]
  congr 1
  have hpair : ∀ x : Cube n,
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        Complex.exp (2 * Real.pi * Complex.I * (((signInt b₁ - signInt b₂) / 2 : ℤ) : ℂ) *
          (torusPhase η x : ℂ))) =
      ∑ b : Bool × Bool,
        Complex.exp (2 * Real.pi * Complex.I * (((signInt b.1 - signInt b.2) / 2 : ℤ) : ℂ) *
          (torusPhase η x : ℂ)) := by
    intro x; rw [Fintype.sum_prod_type]
  simp_rw [hpair]
  rw [Fintype.prod_sum]
  let e : (BoolFun n × BoolFun n) ≃ (Cube n → Bool × Bool) :=
    { toFun := fun p x => (p.1 x, p.2 x)
      invFun := fun h => (fun x => (h x).1, fun x => (h x).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  dsimp [e, torusPhase, reducedDiff]
  have hcast1 : ∀ x : Cube n,
      ((∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0 : ℝ) : ℂ) =
      ∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then (η S : ℂ) else 0 := by
    intro x
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro S _; split_ifs <;> simp
  have hcast2 : ∀ S : SubsetsLe n k,
      ((∑ x : Cube n, if ∀ i ∈ S.1, x i = true then (boolValZ p.1 x - boolValZ p.2 x) / 2 else 0 : ℤ) : ℂ) =
      ∑ x : Cube n, if ∀ i ∈ S.1, x i = true then (((boolValZ p.1 x - boolValZ p.2 x) / 2 : ℤ) : ℂ) else 0 := by
    intro S
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro x _; split_ifs <;> simp
  simp_rw [hcast1, hcast2, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp [boolValZ]

/-- **Exact Torus Fourier Inversion** (proved outright):
    the global degree-`k` Chow collision probability equals the integral of `torusKernel`
    over `torusCube n k = [-1/2, 1/2]^{m_{n, k}}`. -/
theorem collisionProb_eq_torus_integral (n k : ℕ) :
    ((Finset.univ.filter (fun p : BoolFun n × BoolFun n => SameChowUpTo k p.1 p.2)).card : ℝ) /
      ((Fintype.card (BoolFun n) : ℝ) ^ 2) =
      ∫ η in torusCube n k, torusKernel η := by
  have hC : (((Finset.univ.filter (fun p : BoolFun n × BoolFun n => SameChowUpTo k p.1 p.2)).card : ℝ) /
      ((Fintype.card (BoolFun n) : ℝ) ^ 2) : ℂ) =
      ∫ η in torusCube n k, ((torusKernel η : ℝ) : ℂ) := by
    simp_rw [torusKernel_eq_avg_exp]
    rw [MeasureTheory.integral_const_mul]
    have hint_each : ∀ p : BoolFun n × BoolFun n,
        IntegrableOn (fun η : SubsetsLe n k → ℝ => ∏ S : SubsetsLe n k,
          Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (η S : ℂ)))
          (torusCube n k) volume := by
      intro p
      have hcomp : IsCompact (torusCube n k) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp
    have hint_sum : ∀ s : Finset (BoolFun n × BoolFun n),
        (∫ η in torusCube n k, ∑ p ∈ s, ∏ S : SubsetsLe n k,
          Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (η S : ℂ))) =
        ∑ p ∈ s, ∫ η in torusCube n k, ∏ S : SubsetsLe n k,
          Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (η S : ℂ)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int : IntegrableOn (fun η : SubsetsLe n k → ℝ =>
            ∑ p ∈ s, ∏ S : SubsetsLe n k,
              Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (η S : ℂ)))
            (torusCube n k) volume := by
          have hcomp : IsCompact (torusCube n k) := isCompact_univ_pi (fun _ => isCompact_Icc)
          exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp
        rw [MeasureTheory.integral_add (hint_each a) hs_int, ih]
    rw [hint_sum Finset.univ]
    have hprod_int : ∀ p : BoolFun n × BoolFun n,
        (∫ η in torusCube n k, ∏ S : SubsetsLe n k,
          Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (η S : ℂ))) =
          if SameChowUpTo k p.1 p.2 then (1 : ℂ) else 0 := by
      intro p
      have hmeas : volume.restrict (torusCube n k) =
          MeasureTheory.Measure.pi (fun _ : SubsetsLe n k =>
            volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ))) := by
        rw [torusCube, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
      rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (S : SubsetsLe n k) (t : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (reducedDiff p.1 p.2 S.1 : ℂ) * (t : ℂ)))]
      simp_rw [setIntegral_exp_two_pi_I_mul_int]
      by_cases hp : SameChowUpTo k p.1 p.2
      · simp only [hp, ite_true]
        have hzero := (sameChowUpTo_iff_reducedDiff_eq_zero p.1 p.2).mp hp
        simp [hzero]
      · simp only [hp, ite_false]
        have hnot : ¬ ∀ S : SubsetsLe n k, reducedDiff p.1 p.2 S.1 = 0 :=
          fun hall => hp ((sameChowUpTo_iff_reducedDiff_eq_zero p.1 p.2).mpr hall)
        push Not at hnot
        obtain ⟨S, hS⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ S) (by simp [hS])
    simp_rw [hprod_int, Finset.sum_boole]
    push_cast
    ring
  have hofReal : ∫ η in torusCube n k, ((torusKernel η : ℝ) : ℂ) =
      ((∫ η in torusCube n k, torusKernel η : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal] at hC
  apply Complex.ofReal_injective
  push_cast; exact hC

/-! ## Section 3: Exact Parseval–Gaussian Integral and Unconditional Major-Arc Bound -/

/-- Elementary cosine–Gaussian inequality: for `|y| ≤ 1/2`,
    `cos²(π y) ≤ exp(-π² y²)`. -/
lemma cos_sq_pi_le_exp {y : ℝ} (hy : |y| ≤ 1 / 2) :
    (Real.cos (Real.pi * y)) ^ 2 ≤ Real.exp (-Real.pi ^ 2 * y ^ 2) := by
  have hcos_le : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 2 →
      Real.cos u ≤ Real.exp (-(u ^ 2) / 2) := by
    intro u hu0 hu1
    have hsin : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
      intro t ht
      let g : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sin s) s := by
        intro s
        have h1 : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
        have h2 : HasDerivAt (fun r => r * Real.cos r) (1 * Real.cos s + s * (-Real.sin s)) s :=
          (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
        have h3 := h1.sub h2
        convert h3 using 1; ring
      have hg_mono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact (Continuous.continuousOn (by fun_prop))
        · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hg_deriv s).deriv]
          rw [interior_Icc] at hs
          have hs' : 0 ≤ s ∧ s ≤ Real.pi / 2 := ⟨hs.1.le, hs.2.le⟩
          exact mul_nonneg hs'.1 (Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 (by linarith [Real.pi_pos]))
      have h0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ht ht.1
      simp only [g, Real.sin_zero, zero_mul, sub_zero] at h0
      linarith
    let f : ℝ → ℝ := fun s => Real.cos s * Real.exp (s ^ 2 / 2)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f ((s * Real.cos s - Real.sin s) * Real.exp (s ^ 2 / 2)) s := by
      intro s
      have h1 : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
      have h2 : HasDerivAt (fun r => Real.exp (r ^ 2 / 2)) (Real.exp (s ^ 2 / 2) * s) s := by
        have hsq : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
          simpa using ((hasDerivAt_pow 2 s).div_const 2)
        exact hsq.exp
      have h3 := h1.mul h2
      convert h3 using 1; ring
    have hf_anti : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact (Continuous.continuousOn (by fun_prop))
      · exact fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hf_deriv s).deriv]
        rw [interior_Icc] at hs
        have hsm := hsin s ⟨hs.1.le, hs.2.le⟩
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hfu : f u ≤ f 0 := hf_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
    simp only [f, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at hfu
    calc Real.cos u = Real.cos u * Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2) / 2) := by
          rw [mul_assoc, ← Real.exp_add, show u ^ 2 / 2 + -(u ^ 2) / 2 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (-(u ^ 2) / 2) := mul_le_mul_of_nonneg_right hfu (Real.exp_pos _).le
      _ = Real.exp (-(u ^ 2) / 2) := one_mul _
  have hu0 : 0 ≤ Real.pi * |y| := by positivity
  have hu1 : Real.pi * |y| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_abs : Real.cos (Real.pi * y) = Real.cos (Real.pi * |y|) := by
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
    · rw [abs_of_neg hy0, mul_neg, Real.cos_neg]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * |y|) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have h1 := hcos_le (Real.pi * |y|) hu0 hu1
  rw [hcos_abs]
  calc (Real.cos (Real.pi * |y|)) ^ 2
      ≤ (Real.exp (-((Real.pi * |y|) ^ 2) / 2)) ^ 2 :=
        pow_le_pow_left₀ hcos_nn h1 2
    _ = Real.exp (-Real.pi ^ 2 * y ^ 2) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        rw [mul_pow, sq_abs]
        ring

/-- Upper-triangular Fourier change-of-variables matrix:
    `M T S = if T ⊆ S then 2^{-|S|} else 0`. -/
noncomputable def fourierTriangularMatrix (n k : ℕ) :
    Matrix (SubsetsLe n k) (SubsetsLe n k) ℝ :=
  Matrix.of (fun T S => if T.1 ⊆ S.1 then (2 : ℝ) ^ (-(S.1.card : ℤ)) else 0)

/-- The corresponding linear map `(SubsetsLe n k → ℝ) →ₗ[ℝ] (SubsetsLe n k → ℝ)`. -/
noncomputable def fourierTriangularMap (n k : ℕ) :
    (SubsetsLe n k → ℝ) →ₗ[ℝ] (SubsetsLe n k → ℝ) :=
  Matrix.mulVecLin (fourierTriangularMatrix n k)

/-- Exact determinant of `fourierTriangularMatrix n k`:
    `det = ∏_{S : SubsetsLe n k} 2^{-|S|}`. -/
lemma det_fourierTriangularMatrix (n k : ℕ) :
    (fourierTriangularMatrix n k).det =
      ∏ S : SubsetsLe n k, (2 : ℝ) ^ (-(S.1.card : ℤ)) := by
  let b : SubsetsLe n k → ℕ := fun S => S.1.card
  have hbt : (fourierTriangularMatrix n k).BlockTriangular b := by
    intro T S hlt
    dsimp [fourierTriangularMatrix, b] at hlt ⊢
    have hnot : ¬ T.1 ⊆ S.1 := fun hsub => absurd (Finset.card_le_card hsub) (by omega)
    simp [hnot]
  rw [hbt.det]
  have hblock : ∀ a ∈ Finset.image b Finset.univ,
      ((fourierTriangularMatrix n k).toSquareBlock b a).det =
        ∏ S : {S : SubsetsLe n k // b S = a}, (2 : ℝ) ^ (-(S.1.1.card : ℤ)) := by
    intro a _
    have hdiag : (fourierTriangularMatrix n k).toSquareBlock b a =
        Matrix.diagonal (fun S : {S : SubsetsLe n k // b S = a} => (2 : ℝ) ^ (-(S.1.1.card : ℤ))) := by
      ext ⟨T, hT⟩ ⟨S, hS⟩
      change (if T.1 ⊆ S.1 then (2 : ℝ) ^ (-(S.1.card : ℤ)) else 0) =
        Matrix.diagonal (fun S : {S : SubsetsLe n k // b S = a} => (2 : ℝ) ^ (-(S.1.1.card : ℤ))) ⟨T, hT⟩ ⟨S, hS⟩
      have hcards : T.1.card = S.1.card := hT.trans hS.symm
      by_cases heq : (⟨T, hT⟩ : {S : SubsetsLe n k // b S = a}) = ⟨S, hS⟩
      · cases heq; simp
      · have hne : T.1 ≠ S.1 := fun h => heq (Subtype.ext (Subtype.ext h))
        have hnot : ¬ T.1 ⊆ S.1 := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub hcards.ge)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Matrix.diagonal_apply_ne _ heq]
    rw [hdiag, Matrix.det_diagonal]
  rw [Finset.prod_congr rfl hblock]
  have hfiber : (∏ a ∈ Finset.image b Finset.univ,
      ∏ S : {S : SubsetsLe n k // b S = a}, (2 : ℝ) ^ (-(S.1.1.card : ℤ))) =
      ∏ a ∈ Finset.image b Finset.univ,
        ∏ S ∈ Finset.univ.filter (fun S : SubsetsLe n k => b S = a),
          (2 : ℝ) ^ (-(S.1.card : ℤ)) := by
    apply Finset.prod_congr rfl
    intro a _
    exact (Finset.prod_subtype (Finset.univ.filter (fun S : SubsetsLe n k => b S = a))
      (p := fun S : SubsetsLe n k => b S = a) (fun _ => by simp)
      (fun S => (2 : ℝ) ^ (-(S.1.card : ℤ)))).symm
  rw [hfiber]
  exact Finset.prod_fiberwise_of_maps_to (g := b) (fun _ _ => Finset.mem_image_of_mem b (Finset.mem_univ _)) (fun S => (2 : ℝ) ^ (-(S.1.card : ℤ)))

/-- `fourierTriangularMap n k` is bijective since its determinant is strictly positive. -/
lemma bijective_fourierTriangularMap (n k : ℕ) :
    Function.Bijective (fourierTriangularMap n k) := by
  have hdet_pos : 0 < (fourierTriangularMatrix n k).det := by
    rw [det_fourierTriangularMatrix]
    exact Finset.prod_pos (fun S _ => by positivity)
  have hu : IsUnit (fourierTriangularMatrix n k) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  let M := fourierTriangularMatrix n k
  have hlin_inv : Function.LeftInverse (Matrix.mulVecLin M⁻¹) (Matrix.mulVecLin M) ∧
      Function.RightInverse (Matrix.mulVecLin M⁻¹) (Matrix.mulVecLin M) := by
    constructor <;> intro v
    · simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_pos.ne')]
    · simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet_pos.ne')]
  exact ⟨hlin_inv.1.injective, hlin_inv.2.surjective⟩

/-- Fourier expansion of `torusPhase η x` in the Walsh–Fourier character basis. -/
lemma torusPhase_eq_fourier {n k : ℕ} (η : SubsetsLe n k → ℝ) (x : Cube n) :
    torusPhase η x = ∑ T : SubsetsLe n k, fourierTriangularMap n k η T * chi T.1 x := by
  have hind : ∀ S : Finset (Fin n),
      (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (-(S.card : ℤ)) * ∑ T ∈ S.powerset, chi T x := by
    intro S
    have hprod : ∑ T ∈ S.powerset, chi T x = ∏ i ∈ S, (1 + signReal (x i)) := by
      rw [Finset.prod_one_add]; rfl
    rw [hprod]
    split_ifs with hx
    · have hp : ∏ i ∈ S, (1 + signReal (x i)) = (2 : ℝ) ^ S.card := by
        calc ∏ i ∈ S, (1 + signReal (x i))
            = ∏ _i ∈ S, (2 : ℝ) :=
              Finset.prod_congr rfl (fun i hi => by simp only [hx i hi, signReal_true]; norm_num)
          _ = (2 : ℝ) ^ S.card := by simp
      rw [hp, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    · push Not at hx
      obtain ⟨i, hi, hxi⟩ := hx
      have hp : ∏ j ∈ S, (1 + signReal (x j)) = 0 := by
        apply Finset.prod_eq_zero hi
        cases hx' : x i
        · simp
        · exact absurd hx' hxi
      rw [hp, mul_zero]
  unfold torusPhase
  have h1 : (∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0) =
      ∑ S : SubsetsLe n k, η S * ((2 : ℝ) ^ (-(S.1.card : ℤ)) * ∑ T ∈ S.1.powerset, chi T x) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [← hind S.1]
    split_ifs <;> ring
  rw [h1]
  have h2 : (∑ S : SubsetsLe n k, η S * ((2 : ℝ) ^ (-(S.1.card : ℤ)) * ∑ T ∈ S.1.powerset, chi T x)) =
      ∑ S : SubsetsLe n k, ∑ T : SubsetsLe n k,
        (if T.1 ⊆ S.1 then (2 : ℝ) ^ (-(S.1.card : ℤ)) * η S * chi T.1 x else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsub : (∑ T : SubsetsLe n k,
        if T.1 ⊆ S.1 then (2 : ℝ) ^ (-(S.1.card : ℤ)) * η S * chi T.1 x else 0) =
        ∑ T ∈ Finset.univ.filter (fun T : SubsetsLe n k => T.1 ⊆ S.1),
          (2 : ℝ) ^ (-(S.1.card : ℤ)) * η S * chi T.1 x := by
      rw [Finset.sum_filter]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun T _ => T.1) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact Finset.mem_powerset.mpr hT
    · intro T₁ _ T₂ _ h; exact Subtype.ext h
    · intro T hT
      have hTsub : T ⊆ S.1 := Finset.mem_powerset.mp hT
      have hTle : T.card ≤ k := (Finset.card_le_card hTsub).trans S.2
      exact ⟨⟨T, hTle⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hTsub, rfl⟩
    · intro T _; ring
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simp only [fourierTriangularMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    fourierTriangularMatrix, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  -- already closed by simp

/-- Parseval identity for `torusPhase η`:
    `∑_{x ∈ Cube n} ψ_η(x)² = 2^n · ∑_{T ∈ SubsetsLe n k} (L η T)²`. -/
lemma sum_torusPhase_sq_eq {n k : ℕ} (η : SubsetsLe n k → ℝ) :
    ∑ x : Cube n, (torusPhase η x) ^ 2 =
      (2 : ℝ) ^ n * ∑ T : SubsetsLe n k, (fourierTriangularMap n k η T) ^ 2 := by
  simp_rw [torusPhase_eq_fourier, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ T₁ : SubsetsLe n k, ∑ x : Cube n, ∑ T₂ : SubsetsLe n k,
      fourierTriangularMap n k η T₁ * chi T₁.1 x * (fourierTriangularMap n k η T₂ * chi T₂.1 x)) =
      ∑ T₁ : SubsetsLe n k, ∑ T₂ : SubsetsLe n k,
        fourierTriangularMap n k η T₁ * fourierTriangularMap n k η T₂ *
          ∑ x : Cube n, chi T₁.1 x * chi T₂.1 x := by
    apply Finset.sum_congr rfl
    intro T₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _; ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro T₁ _
  have hinner : ∀ T₂ : SubsetsLe n k,
      fourierTriangularMap n k η T₁ * fourierTriangularMap n k η T₂ *
        ∑ x : Cube n, chi T₁.1 x * chi T₂.1 x =
      if T₂ = T₁ then (2 : ℝ) ^ n * (fourierTriangularMap n k η T₁ * fourierTriangularMap n k η T₁)
      else 0 := by
    intro T₂
    rw [orthogonality]
    by_cases h : T₂ = T₁
    · subst h; simp; ring
    · have hne : T₁.1 ≠ T₂.1 := fun heq => h (Subtype.ext heq.symm)
      simp [h, hne]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Sum of subset cardinalities over `SubsetsLe n k`:
    `∑_{S : SubsetsLe n k} (n / 2 - |S|) = A_{n, k}`. -/
lemma sum_half_n_sub_card_eq_A_nd (n k : ℕ) :
    ∑ S : SubsetsLe n k, ((n : ℝ) / 2 - (S.1.card : ℝ)) = A_nd n k := by
  classical
  have hsub : (∑ S : SubsetsLe n k, ((n : ℝ) / 2 - (S.1.card : ℝ))) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
        ((n : ℝ) / 2 - (S.card : ℝ)) := by
    exact (Finset.sum_subtype (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k))
      (p := fun S : Finset (Fin n) => S.card ≤ k) (fun _ => by simp)
      (fun S => ((n : ℝ) / 2 - (S.card : ℝ)))).symm
  rw [hsub]
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)) =
      (Finset.range (k + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hpart, Finset.sum_biUnion]
  · unfold A_nd
    apply Finset.sum_congr rfl
    intro j _
    have hconst : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ((n : ℝ) / 2 - (S.card : ℝ)) =
        ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ((n : ℝ) / 2 - (j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hi hj
    exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

/-- **Exact Parseval–Gaussian Integral** (proved outright):
    `∫_{η ∈ ℝ^{m_{n,k}}} exp(-π² ∑_x ψ_η(x)²) dη = π^{-m_{n,k}/2} · 2^{-A_{n,k}}`. -/
theorem gaussian_integral_eq_exact (n k : ℕ) :
    ∫ η : SubsetsLe n k → ℝ,
        Real.exp (-Real.pi ^ 2 * ∑ x : Cube n, (torusPhase η x) ^ 2) =
      Real.pi ^ (-(m_nd n k : ℝ) / 2) * (2 : ℝ) ^ (-A_nd n k) := by
  let L := fourierTriangularMap n k
  have hdet_eq : LinearMap.det L = ∏ S : SubsetsLe n k, (2 : ℝ) ^ (-(S.1.card : ℤ)) := by
    dsimp [L, fourierTriangularMap]
    rw [Matrix.det_mulVecLin, det_fourierTriangularMatrix]
  have hdet_pos : 0 < LinearMap.det L := by
    rw [hdet_eq]
    exact Finset.prod_pos (fun S _ => by positivity)
  have hL_bij : Function.Bijective L := bijective_fourierTriangularMap n k
  let g : (SubsetsLe n k → ℝ) → ℝ :=
    fun z => Real.exp (-Real.pi ^ 2 * (2 : ℝ) ^ n * ∑ T : SubsetsLe n k, (z T) ^ 2)
  have hcov : ∫ z : SubsetsLe n k → ℝ, g z =
      |LinearMap.det L| * ∫ η : SubsetsLe n k → ℝ, g (L η) := by
    have himg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) (s := Set.univ) (f := L) (f' := fun _ => L.toContinuousLinearMap)
      MeasurableSet.univ
      (fun x _ => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
      hL_bij.1.injOn g
    have hsurj : L '' Set.univ = Set.univ := Set.image_univ_of_surjective hL_bij.2
    rw [hsurj, MeasureTheory.Measure.restrict_univ] at himg
    have hdet_clm : L.toContinuousLinearMap.det = LinearMap.det L := rfl
    simp_rw [hdet_clm, smul_eq_mul] at himg
    rw [MeasureTheory.integral_const_mul] at himg
    exact himg
  have hint_g : ∫ z : SubsetsLe n k → ℝ, g z =
      ∏ _T : SubsetsLe n k, Real.sqrt (Real.pi / (Real.pi ^ 2 * (2 : ℝ) ^ n)) := by
    have hprod : ∀ z : SubsetsLe n k → ℝ,
        g z = ∏ T : SubsetsLe n k, Real.exp (-(Real.pi ^ 2 * (2 : ℝ) ^ n) * (z T) ^ 2) := by
      intro z
      dsimp [g]
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 1; ring
    simp_rw [hprod]
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : SubsetsLe n k) (t : ℝ) => Real.exp (-(Real.pi ^ 2 * (2 : ℝ) ^ n) * t ^ 2))]
    apply Finset.prod_congr rfl
    intro T _
    exact integral_gaussian (Real.pi ^ 2 * (2 : ℝ) ^ n)
  have hL_match : ∀ η : SubsetsLe n k → ℝ,
      Real.exp (-Real.pi ^ 2 * ∑ x : Cube n, (torusPhase η x) ^ 2) = g (L η) := by
    intro η
    rw [sum_torusPhase_sq_eq]
    dsimp [g, L]; congr 1; ring
  simp_rw [hL_match]
  have hsolve : ∫ η : SubsetsLe n k → ℝ, g (L η) =
      (LinearMap.det L)⁻¹ * ∫ z : SubsetsLe n k → ℝ, g z := by
    rw [hcov, abs_of_pos hdet_pos, inv_mul_cancel_left₀ hdet_pos.ne']
  rw [hsolve, hdet_eq, hint_g, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hfactor : ∀ S : SubsetsLe n k,
      ((2 : ℝ) ^ (-(S.1.card : ℤ)))⁻¹ * Real.sqrt (Real.pi / (Real.pi ^ 2 * (2 : ℝ) ^ n)) =
        Real.pi ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) / 2 - (S.1.card : ℝ))) := by
    intro S
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsqrt : Real.sqrt (Real.pi / (Real.pi ^ 2 * (2 : ℝ) ^ n)) =
        Real.pi ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
      have hdiv : Real.pi / (Real.pi ^ 2 * (2 : ℝ) ^ n) = Real.pi⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
        field_simp [hpi.ne', h2n.ne']
      rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hpi.le, ← Real.rpow_neg h2n.le]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hinv : ((2 : ℝ) ^ (-(S.1.card : ℤ)))⁻¹ = (2 : ℝ) ^ (S.1.card : ℝ) := by
      rw [zpow_neg, inv_inv, zpow_natCast, Real.rpow_natCast]
    rw [hsqrt, hinv]
    rw [mul_left_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    congr 2; ring
  simp_rw [hfactor, Finset.prod_mul_distrib]
  have hpi_prod : (∏ _S : SubsetsLe n k, Real.pi ^ (-(1 / 2 : ℝ))) =
      Real.pi ^ (-(m_nd n k : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype, card_subsets_le]
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have h2_prod : (∏ S : SubsetsLe n k, (2 : ℝ) ^ (-((n : ℝ) / 2 - (S.1.card : ℝ)))) =
      (2 : ℝ) ^ (-A_nd n k) := by
    rw [← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < 2)]
    congr 1
    rw [Finset.sum_neg_distrib, sum_half_n_sub_card_eq_A_nd]
  rw [hpi_prod, h2_prod]

/-- Measurability of `majorArc n k`. -/
lemma measurableSet_majorArc (n k : ℕ) : MeasurableSet (majorArc n k) := by
  have hcube : MeasurableSet (torusCube n k) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hcond : MeasurableSet {η : SubsetsLe n k → ℝ | ∀ x : Cube n, |torusPhase η x| ≤ 1 / 2} := by
    rw [show {η : SubsetsLe n k → ℝ | ∀ x : Cube n, |torusPhase η x| ≤ 1 / 2} =
        ⋂ x : Cube n, {η : SubsetsLe n k → ℝ | |torusPhase η x| ≤ 1 / 2} by ext; simp]
    exact MeasurableSet.iInter (fun x =>
      (isClosed_le ((continuous_torusPhase x).abs) continuous_const).measurableSet)
  exact hcube.inter hcond

/-- **Unconditional Major-Arc Bound** (proved outright):
    `∫_{η ∈ majorArc n k} torusKernel η ≤ 2^{-A_{n, k}}`. -/
theorem majorArc_integral_le (n k : ℕ) :
    ∫ η in majorArc n k, torusKernel η ≤ (2 : ℝ) ^ (-A_nd n k) := by
  let G : (SubsetsLe n k → ℝ) → ℝ :=
    fun η => Real.exp (-Real.pi ^ 2 * ∑ x : Cube n, (torusPhase η x) ^ 2)
  have hG_int : Integrable G volume := by
    let eL : (SubsetsLe n k → ℝ) ≃ₗ[ℝ] (SubsetsLe n k → ℝ) :=
      LinearEquiv.ofBijective (fourierTriangularMap n k) (bijective_fourierTriangularMap n k)
    let g : (SubsetsLe n k → ℝ) → ℝ :=
      fun z => ∏ T : SubsetsLe n k, Real.exp (-(Real.pi ^ 2 * (2 : ℝ) ^ n) * (z T) ^ 2)
    have hg_int : Integrable g volume := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod
        (fun _ => integrable_exp_neg_mul_sq (by positivity))
    have heL_meas : Measurable (eL : (SubsetsLe n k → ℝ) → (SubsetsLe n k → ℝ)) :=
      eL.toContinuousLinearEquiv.continuous.measurable
    have hmap : MeasureTheory.Measure.map eL volume =
        ENNReal.ofReal |LinearMap.det eL.symm.toLinearMap| • volume := by
      ext s hs
      rw [MeasureTheory.Measure.map_apply heL_meas hs,
          MeasureTheory.Measure.addHaar_preimage_linearEquiv volume eL s]
      rfl
    have hg_map : Integrable g (MeasureTheory.Measure.map eL volume) := by
      rw [hmap]
      exact hg_int.smul_measure ENNReal.ofReal_ne_top
    have hEq : G = g ∘ eL := by
      funext η
      dsimp [G, g, eL]
      rw [sum_torusPhase_sq_eq, ← Real.exp_sum, ← Finset.mul_sum]
      congr 1; ring
    rw [hEq]
    exact hg_map.comp_measurable eL.toContinuousLinearEquiv.continuous.measurable
  have hM_meas : MeasurableSet (majorArc n k) := measurableSet_majorArc n k
  have hK_int : IntegrableOn torusKernel (majorArc n k) volume := by
    have hcomp : IsCompact (torusCube n k) := isCompact_univ_pi (fun _ => isCompact_Icc)
    exact (continuous_torusKernel.continuousOn.integrableOn_compact hcomp).mono_set (fun _ h => h.1)
  have hpt : ∀ η ∈ majorArc n k, torusKernel η ≤ G η := by
    intro η hη
    dsimp [torusKernel, G]
    rw [Finset.mul_sum, Real.exp_sum]
    have hprod_le : ∀ s : Finset (Cube n),
        ∏ x ∈ s, (Real.cos (Real.pi * torusPhase η x)) ^ 2 ≤
          ∏ x ∈ s, Real.exp (-Real.pi ^ 2 * torusPhase η x ^ 2) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (cos_sq_pi_le_exp (hη.2 a)) ih
          (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (Real.exp_pos _).le
    exact hprod_le Finset.univ
  have h1 : ∫ η in majorArc n k, torusKernel η ≤ ∫ η in majorArc n k, G η :=
    MeasureTheory.setIntegral_mono_on hK_int hG_int.integrableOn hM_meas hpt
  have h2 : ∫ η in majorArc n k, G η ≤ ∫ η : SubsetsLe n k → ℝ, G η :=
    MeasureTheory.setIntegral_le_integral hG_int (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
  have hpi_le : Real.pi ^ (-(m_nd n k : ℝ) / 2) ≤ 1 := by
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hexp_le : -(m_nd n k : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ (m_nd n k : ℝ) := Nat.cast_nonneg _
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hpi1 hexp_le
  calc ∫ η in majorArc n k, torusKernel η
      ≤ ∫ η : SubsetsLe n k → ℝ, G η := h1.trans h2
    _ = Real.pi ^ (-(m_nd n k : ℝ) / 2) * (2 : ℝ) ^ (-A_nd n k) := gaussian_integral_eq_exact n k
    _ ≤ 1 * (2 : ℝ) ^ (-A_nd n k) := mul_le_mul_of_nonneg_right hpi_le (by positivity)
    _ = (2 : ℝ) ^ (-A_nd n k) := one_mul _

/-- Exact major/minor arc decomposition of the global Chow collision probability. -/
theorem collisionProb_eq_majorArc_add_minorArc (n k : ℕ) :
    ((Finset.univ.filter (fun p : BoolFun n × BoolFun n => SameChowUpTo k p.1 p.2)).card : ℝ) /
      ((Fintype.card (BoolFun n) : ℝ) ^ 2) =
      (∫ η in majorArc n k, torusKernel η) + (∫ η in minorArc n k, torusKernel η) := by
  rw [collisionProb_eq_torus_integral]
  have hM_meas : MeasurableSet (majorArc n k) := measurableSet_majorArc n k
  have hcomp : IsCompact (torusCube n k) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hint : IntegrableOn torusKernel (torusCube n k) volume :=
    continuous_torusKernel.continuousOn.integrableOn_compact hcomp
  have hunion : torusCube n k = majorArc n k ∪ minorArc n k := by
    ext η
    unfold minorArc
    by_cases h : η ∈ majorArc n k
    · exact ⟨fun _ => Or.inl h, fun _ => h.1⟩
    · exact ⟨fun hc => Or.inr ⟨hc, h⟩, fun ho => ho.elim (fun hm => hm.1) (fun hs => hs.1)⟩
  have hdisj : Disjoint (majorArc n k) (minorArc n k) := by
    unfold minorArc
    exact disjoint_sdiff_self_right
  have hm_meas : MeasurableSet (minorArc n k) :=
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).diff hM_meas
  rw [hunion, MeasureTheory.setIntegral_union hdisj hm_meas
    (hint.mono_set (fun _ h => h.1)) (hint.mono_set (by unfold minorArc; exact Set.sdiff_subset))]

/-! ## Section 4: Minor-Arc Open Leaf (Node H3c) and Reduction of H2c -/

/-- **Node H3c (Minor-arc open leaf)**: for any subthreshold profile sequence `d` and any
    `δ > 0`, eventually the minor-arc integral satisfies
    `∫_{η ∈ minorArc n (d n + 1)} torusKernel η ≤ 2^{-A_{n, d+1} + δ (A_{n, d+1} - A_{n, d})}`. -/
def MinorArcIntegralHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ∫ η in minorArc n (d n + 1), torusKernel η ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))

/-- **Reduction H3c → H2c (PROVED)**: `MinorArcIntegralHypothesis` implies
    `ChowCollisionHypothesis` (combining the unconditional major-arc bound
    `majorArc_integral_le` with `collisionProb_eq_majorArc_add_minorArc`). -/
theorem chowCollision_of_minorArc (hMinor : MinorArcIntegralHypothesis) :
    ChowCollisionHypothesis := by
  intro d hd δ hδ
  have h2d := hd.1
  have hminor := hMinor d hd (δ / 2) (half_pos hδ)
  have hΔ_atTop : Tendsto (fun n : ℕ => A_nd n (d n + 1) - A_nd n (d n)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h2d] with n hn
    have := deltaA_ge_half_n hn
    linarith
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n)) :=
    (hΔ_atTop.const_mul_atTop (half_pos hδ)).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [hminor, hge1] with n hmn h1
  rw [collisionProb_eq_majorArc_add_minorArc]
  have hmaj := majorArc_integral_le n (d n + 1)
  have hmaj_le : (2 : ℝ) ^ (-A_nd n (d n + 1)) ≤
      (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (∫ η in majorArc n (d n + 1), torusKernel η) +
        (∫ η in minorArc n (d n + 1), torusKernel η)
      ≤ (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) +
        (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
        add_le_add (hmaj.trans hmaj_le) hmn
    _ = (2 : ℝ) ^ (1 : ℝ) *
        (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) := by
        rw [Real.rpow_one]; ring
    _ = (2 : ℝ) ^ (1 + (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n)))) :=
        (Real.rpow_add (by positivity) _ _).symm
    _ ≤ (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **End-to-end hard direction of the approximation profile from `MinorArcIntegralHypothesis`
    (Node H3c)** — uses zero external lattice or Reverse Minkowski assumptions. -/
theorem thm_approximationProfile_lower_of_minorArc
    (hMinor : MinorArcIntegralHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) :=
  thm_approximationProfile_lower
    (conditionalAntiConcentration_of_expectedRivals
      (subthresholdExpectedRivals_iff_chowCollision.mpr (chowCollision_of_minorArc hMinor)))
    hd hε

end Anthony2026
