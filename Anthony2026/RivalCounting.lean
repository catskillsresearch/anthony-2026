module

public import Anthony2026.LatticeTheorem
public import Anthony2026.AsymptoticBounds

/-!
# Section 3: Upper Bound via Lattice Gaussian Sums, Theorem 1, and Corollary 1.1

This file formalizes Section 3 of Martin Anthony's paper
*"How many Fourier levels determine a random Boolean function?"* (arXiv:2612.47375v1):

- Change functions `isChangeFun`, support weight `supportWeight`, and the set `T_d n d` of
  nonzero change functions with vanishing degree-`≤ d` Chow coefficients,
- Equation (3.1) (`expectedRivals_eq`): `E[|[f]_d| - 1] = ∑ φ ∈ T_d n d, 2^(-w(φ))` and the
  Markov bound `prob_detDeg_gt_le_expectedRivals`,
- Explicit hypothesis `ReverseMinkowskiHypothesis` for Theorem 1.2 of Regev and
  Stephens-Davidowitz (arXiv:1611.05979),
- **Lemma 3.1** (`lemma_weighted`): if `A_{n, d}/2^n - log_2 n → ∞`, then
  `expectedRivals n d → 0`,
- Verification of Lemma 3.1's hypothesis at `upperDeg n` (`tendsto_A_nd_upperDeg_sub_logb`),
  `tendsto_prob_detDeg_le_upperDeg`, and Equation (3.2) (`location_bounds`),
- **Theorem 1** (`thm_A`): `(n/2 - D_B(f)) / √(n ln n) → 1/2` in probability,
- **Corollary 1.1** (`cor_gap`): assuming threshold-degree concentration around `n/2`,
  `(td(f) - D_B(f)) / √(n ln n) → 1/2` in probability.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter

/-! ## 1. Change functions and Equation (3.1) -/

/-- A function `φ : Cube n → ℤ` is a *change function* if it takes values in `{-1, 0, 1}`. -/
def isChangeFun {n : ℕ} (φ : IntFun n) : Prop :=
  ∀ x : Cube n, φ x = -1 ∨ φ x = 0 ∨ φ x = 1

instance {n : ℕ} (φ : IntFun n) : Decidable (isChangeFun φ) :=
  inferInstanceAs (Decidable (∀ x : Cube n, φ x = -1 ∨ φ x = 0 ∨ φ x = 1))

/-- The support weight `w(φ) = |{x : φ(x) ≠ 0}|`. -/
def supportWeight {n : ℕ} (φ : IntFun n) : ℕ :=
  (Finset.univ.filter (fun x : Cube n => φ x ≠ 0)).card

lemma normSqR_of_isChangeFun {n : ℕ} {φ : IntFun n} (hφ : isChangeFun φ) :
    normSqR (intToReal n φ) = (supportWeight φ : ℝ) := by
  unfold normSqR dotR intToReal supportWeight
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rcases hφ x with h | h | h <;> simp [h]

def fin3ToInt : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- The finite set `T_d` of nonzero change functions in `vanishChowLattice n d`. -/
noncomputable def T_d (n d : ℕ) : Finset (IntFun n) := by
  classical
  exact ((Finset.univ : Finset (Cube n → Fin 3)).image (fun c x => fin3ToInt (c x))).filter
    (fun φ => φ ≠ 0 ∧ φ ∈ vanishChowLattice n d)

lemma mem_T_d {n d : ℕ} {φ : IntFun n} :
    φ ∈ T_d n d ↔ isChangeFun φ ∧ φ ≠ 0 ∧ φ ∈ vanishChowLattice n d := by
  classical
  unfold T_d
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c, rfl⟩, hne, hmem⟩
    refine ⟨fun x => ?_, hne, hmem⟩
    dsimp only
    rcases c x with ⟨v, hv⟩
    interval_cases v <;> simp [fin3ToInt]
  · rintro ⟨hch, hne, hmem⟩
    refine ⟨⟨fun x => if φ x = -1 then 0 else if φ x = 0 then 1 else 2, ?_⟩, hne, hmem⟩
    funext x
    rcases hch x with h | h | h <;> simp [h, fin3ToInt]

/-- The change function `φ(x) = (boolVal g x - boolVal f x) / 2` between two Boolean functions. -/
def diffChangeFun {n : ℕ} (f g : BoolFun n) : IntFun n :=
  fun x => match f x, g x with
    | false, true => 1
    | true, false => -1
    | _, _ => 0

lemma diffChangeFun_isChangeFun {n : ℕ} (f g : BoolFun n) :
    isChangeFun (diffChangeFun f g) := by
  intro x; unfold diffChangeFun
  cases f x <;> cases g x <;> simp

lemma two_mul_diffChangeFun {n : ℕ} (f g : BoolFun n) (x : Cube n) :
    2 * diffChangeFun f g x = boolValZ g x - boolValZ f x := by
  unfold diffChangeFun boolValZ signInt
  cases f x <;> cases g x <;> decide

lemma diffChangeFun_eq_zero_iff {n : ℕ} (f g : BoolFun n) :
    diffChangeFun f g = 0 ↔ g = f := by
  constructor
  · intro h
    funext x
    have hx := congrFun h x
    unfold diffChangeFun at hx
    cases hf : f x <;> cases hg : g x <;> simp [hf, hg] at hx ⊢
  · rintro rfl
    funext x; unfold diffChangeFun; cases g x <;> rfl

lemma diffChangeFun_mem_vanishChow {n d : ℕ} {f g : BoolFun n} (hg : g ∈ chowClass d f) :
    diffChangeFun f g ∈ vanishChowLattice n d := by
  change ∀ S : Finset (Fin n), S.card ≤ d → ∑ x : Cube n, diffChangeFun f g x * chiZ S x = 0
  intro S hS
  have hchow : chowCoeff g S = chowCoeff f S := ((Finset.mem_filter.mp hg).2 S hS).symm
  have h2 : 2 * ∑ x : Cube n, diffChangeFun f g x * chiZ S x = 0 := by
    rw [Finset.mul_sum]
    have hcongr : ∀ x : Cube n, 2 * (diffChangeFun f g x * chiZ S x) =
        boolValZ g x * chiZ S x - boolValZ f x * chiZ S x := fun x => by
      rw [← mul_assoc, two_mul_diffChangeFun, sub_mul]
    simp_rw [hcongr, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hchow
  omega

/-- Apply a change function `φ` to a compatible Boolean function `f`. -/
def applyChangeFun {n : ℕ} (φ : IntFun n) (f : BoolFun n) : BoolFun n :=
  fun x => if φ x = 0 then f x else !f x

/-- `f` is compatible with change function `φ` if `f(x) = false` whenever `φ(x) = 1`
    and `f(x) = true` whenever `φ(x) = -1`. -/
def isCompatible {n : ℕ} (φ : IntFun n) (f : BoolFun n) : Prop :=
  ∀ x : Cube n, (φ x = 1 → f x = false) ∧ (φ x = -1 → f x = true)

instance {n : ℕ} (φ : IntFun n) (f : BoolFun n) : Decidable (isCompatible φ f) :=
  inferInstanceAs (Decidable (∀ x : Cube n, (φ x = 1 → f x = false) ∧ (φ x = -1 → f x = true)))

lemma diffChangeFun_compatible {n : ℕ} (f g : BoolFun n) :
    isCompatible (diffChangeFun f g) f := by
  intro x
  unfold diffChangeFun
  cases f x <;> cases g x <;> simp

lemma applyChangeFun_diffChangeFun {n : ℕ} (f g : BoolFun n) :
    applyChangeFun (diffChangeFun f g) f = g := by
  funext x
  unfold applyChangeFun diffChangeFun
  cases f x <;> cases g x <;> simp

lemma diffChangeFun_applyChangeFun {n : ℕ} {φ : IntFun n} {f : BoolFun n}
    (hch : isChangeFun φ) (hcomp : isCompatible φ f) :
    diffChangeFun f (applyChangeFun φ f) = φ := by
  funext x
  unfold diffChangeFun applyChangeFun
  rcases hch x with h | h | h
  · have hf : f x = true := (hcomp x).2 h
    simp [h, hf]
  · simp [h]
  · have hf : f x = false := (hcomp x).1 h
    simp [h, hf]

lemma applyChangeFun_mem_chowClass {n d : ℕ} {φ : IntFun n} {f : BoolFun n}
    (hφ : φ ∈ T_d n d) (hcomp : isCompatible φ f) :
    applyChangeFun φ f ∈ chowClass d f := by
  obtain ⟨hch, _, hvan⟩ := mem_T_d.mp hφ
  rw [chowClass, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun S hS => ?_⟩
  have hdiff := diffChangeFun_applyChangeFun hch hcomp
  have h2 : chowCoeff (applyChangeFun φ f) S - chowCoeff f S = 0 := by
    unfold chowCoeff fourierCoeffZ
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∀ x : Cube n,
        boolValZ (applyChangeFun φ f) x * chiZ S x - boolValZ f x * chiZ S x =
        2 * (φ x * chiZ S x) := fun x => by
      rw [← sub_mul, ← two_mul_diffChangeFun, hdiff, mul_assoc]
    simp_rw [hcongr, ← Finset.mul_sum]
    rw [hvan S hS, mul_zero]
  omega

private lemma card_filter_add_card_filter_not' {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · have : Finset.univ.filter p ∪ Finset.univ.filter (fun x => ¬ p x) = Finset.univ := by
      ext x; simp [em]
    rw [this, Finset.card_univ]
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1

/-- For any change function `φ`, the number of compatible Boolean functions is `2^(2^n - w(φ))`. -/
lemma card_compatible {n : ℕ} {φ : IntFun n} (hch : isChangeFun φ) :
    (Finset.univ.filter (fun f : BoolFun n => isCompatible φ f)).card =
      2 ^ (2 ^ n - supportWeight φ) := by
  classical
  let Z : Finset (Cube n) := Finset.univ.filter (fun x => φ x = 0)
  have hZcard : Z.card = 2 ^ n - supportWeight φ := by
    unfold supportWeight
    have hpart := card_filter_add_card_filter_not' (fun x : Cube n => φ x = 0)
    have hcard_univ : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
    have hpart2 : Z.card + (Finset.univ.filter (fun x : Cube n => φ x ≠ 0)).card = 2 ^ n := by
      simpa [Z, hcard_univ] using hpart
    omega
  let e : {f : BoolFun n // isCompatible φ f} ≃ (Z → Bool) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g => ⟨fun x => if hx : x ∈ Z then g ⟨x, hx⟩ else if φ x = 1 then false else true,
        by
          intro x
          constructor
          · intro h1
            have hx : x ∉ Z := by simp [Z, h1]
            simp [hx, h1]
          · intro hm1
            have hx : x ∉ Z := by simp [Z, hm1]
            simp [hx, hm1]⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext; funext x
        by_cases hx : x ∈ Z
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          have hne : φ x ≠ 0 := by simpa [Z] using hx
          rcases hch x with h | h | h
          · simp [h, (hf x).2 h]
          · exact absurd h hne
          · simp [h, (hf x).1 h]
      right_inv := by
        intro g; funext ⟨x, hx⟩; simp [hx] }
  have h1 : (Finset.univ.filter (fun f : BoolFun n => isCompatible φ f)).card =
      Fintype.card {f : BoolFun n // isCompatible φ f} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hZcard]

/-- Expected number of rivals of a uniformly random Boolean function at degree `d`. -/
noncomputable def expectedRivals (n d : ℕ) : ℝ :=
  (∑ f : BoolFun n, (((chowClass d f).card - 1 : ℕ) : ℝ)) / (Fintype.card (BoolFun n) : ℝ)

/-- **Equation (3.1)**: `E[|[f]_d| - 1] = ∑ φ ∈ T_d n d, 2^(-w(φ))`. -/
theorem expectedRivals_eq (n d : ℕ) :
    expectedRivals n d = ∑ φ ∈ T_d n d, (2 : ℝ) ^ (-(supportWeight φ : ℝ)) := by
  classical
  have hself : ∀ f : BoolFun n, f ∈ chowClass d f := fun f =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  have hcount : ∑ f : BoolFun n, ((chowClass d f).card - 1) =
      ∑ φ ∈ T_d n d, (Finset.univ.filter (fun f : BoolFun n => isCompatible φ f)).card := by
    have hlhs : ∑ f : BoolFun n, ((chowClass d f).card - 1) =
        ∑ f : BoolFun n, ((chowClass d f).erase f).card := by
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.card_erase_of_mem (hself f)]
    rw [hlhs]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨diffChangeFun p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨f, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mem_T_d.mpr ⟨diffChangeFun_isChangeFun f g, ?_, diffChangeFun_mem_vanishChow hp.2⟩,
        diffChangeFun_compatible f g⟩
      intro h0
      exact hp.1 ((diffChangeFun_eq_zero_iff f g).mp h0)
    · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hd, rfl⟩ := heq
      have hg : g₁ = g₂ := by
        rw [← applyChangeFun_diffChangeFun f₁ g₁, hd, applyChangeFun_diffChangeFun f₁ g₂]
      subst hg; rfl
    · intro ⟨φ, f⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hφ, hcomp⟩ := hq
      obtain ⟨hch, hne, _⟩ := mem_T_d.mp hφ
      refine ⟨⟨f, applyChangeFun φ f⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
        refine ⟨?_, applyChangeFun_mem_chowClass hφ hcomp⟩
        intro heq
        apply hne
        rw [← diffChangeFun_applyChangeFun hch hcomp, heq, (diffChangeFun_eq_zero_iff f f).mpr rfl]
      · simp [diffChangeFun_applyChangeFun hch hcomp]
    · intro _ _; rfl
  unfold expectedRivals
  have hcardB : (Fintype.card (BoolFun n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    simp [BoolFun, Cube]
  rw [← Nat.cast_sum, hcount, Nat.cast_sum, hcardB, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro φ hφ
  obtain ⟨hch, _, _⟩ := mem_T_d.mp hφ
  rw [card_compatible hch]
  have hw_le : supportWeight φ ≤ 2 ^ n := by
    unfold supportWeight
    calc (Finset.univ.filter (fun x : Cube n => φ x ≠ 0)).card
        ≤ (Finset.univ : Finset (Cube n)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp [Cube]
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n - supportWeight φ),
    ← Real.rpow_natCast (2 : ℝ) (2 ^ n), ← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
  congr 1
  rw [Nat.cast_sub hw_le]
  ring

/-- Markov bound in Equation (3.1): `Pr(D_B(f) > d) ≤ E[|[f]_d| - 1]`. -/
theorem prob_detDeg_gt_le_expectedRivals (n d : ℕ) :
    ((Finset.univ.filter (fun f : BoolFun n => d < detDeg f)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤ expectedRivals n d := by
  unfold expectedRivals
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro f _
  split_ifs with h
  · have hnot : ¬ IsDeterminedAt d f := by
      intro hdet
      have := detDeg_le_iff.mpr hdet
      omega
    have hcard : 2 ≤ (chowClass d f).card := by
      have hne1 : (chowClass d f).card ≠ 1 := fun h1 => hnot (card_chowClass_eq_one_iff.mp h1)
      have hself : f ∈ chowClass d f :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
      have hpos : 1 ≤ (chowClass d f).card := Finset.card_pos.mpr ⟨f, hself⟩
      omega
    have : 1 ≤ (chowClass d f).card - 1 := by omega
    exact_mod_cast this
  · simp

/-! ## 2. Reverse Minkowski Hypothesis and Lemma 3.1 -/

/-- Explicit hypothesis for the Reverse Minkowski Theorem of Regev and Stephens-Davidowitz
    (arXiv:1611.05979, Theorem 1.2): for every lattice `Λ ≤ IntFun n` and scale `Δ > 0` such that
    every positive-rank sublattice `P ≤ Λ` satisfies `Δ ^ (latticeRank P) ≤ latticeDet P`, with
    `τ = 10 * (log (latticeRank Λ) + 2)`, every finite set `F` of nonzero vectors in `Λ` satisfies
    `∑ v ∈ F, exp (-π τ² ‖v / Δ‖²) ≤ 1 / 2`. -/
def ReverseMinkowskiHypothesis : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℤ (IntFun n)) (Δ : ℝ),
    0 < Δ →
    (∀ P : Submodule ℤ (IntFun n), P ≤ Λ → 0 < latticeRank P →
      Δ ^ (latticeRank P) ≤ latticeDet P) →
    ∀ F : Finset (IntFun n), (∀ v ∈ F, v ∈ Λ ∧ v ≠ 0) →
      ∑ v ∈ F, Real.exp (-Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 *
        (normSqR (intToReal n v) / Δ ^ 2)) ≤ 1 / 2

/-- **Lemma 3.1** (Anthony 2026): assuming `ReverseMinkowskiHypothesis`, if `0 ≤ d(n) < n`
    eventually and `A_{n, d(n)} / 2^n - log_2 n → ∞`, then `expectedRivals n (d n) → 0`. -/
theorem lemma_weighted (hRM : ReverseMinkowskiHypothesis) {d : ℕ → ℕ}
    (hd : ∀ᶠ n in atTop, d n < n)
    (hA : Tendsto (fun n : ℕ => A_nd n (d n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => expectedRivals n (d n)) atTop (nhds 0) := by
  let M : ℕ → ℕ := fun n => 2 ^ n - m_nd n (d n)
  let Δ : ℕ → ℝ := fun n => (2 : ℝ) ^ (A_nd n (d n) / (M n : ℝ))
  let τ : ℕ → ℝ := fun n => 10 * (Real.log (latticeRank (vanishChowLattice n (d n)) : ℝ) + 2)
  have hΔ_div : Tendsto (fun n : ℕ => Δ n / (n : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (A_nd n (d n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)))
        atTop atTop := by
      have hexp : Tendsto (fun n : ℕ =>
          Real.exp (Real.log 2 * (A_nd n (d n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)))) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) hA)
      refine hexp.congr (fun n => ?_)
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
    refine Filter.tendsto_atTop_mono' atTop ?_ h2
    filter_upwards [hd, Filter.eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hM_pos : 0 < M n := by
      have hsym := m_nd_symm hdn
      have hm_pos : 0 < m_nd n (n - 1 - d n) := by
        unfold m_nd
        have h0 : 0 ∈ Finset.range (n - 1 - d n + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have h1 : 1 ≤ ∑ j ∈ Finset.range (n - 1 - d n + 1), Nat.choose n j := by
          calc 1 = Nat.choose n 0 := (Nat.choose_zero_right n).symm
            _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
        omega
      dsimp [M]; omega
    have hM_le : (M n : ℝ) ≤ (2 : ℝ) ^ n := by
      have : M n ≤ 2 ^ n := Nat.sub_le _ _
      exact_mod_cast this
    have hA_nn : 0 ≤ A_nd n (d n) := by
      rw [A_nd_eq (by omega : 1 ≤ n) (d n)]
      positivity
    have hexp_le : A_nd n (d n) / (2 : ℝ) ^ n ≤ A_nd n (d n) / (M n : ℝ) :=
      div_le_div_of_nonneg_left hA_nn (by exact_mod_cast hM_pos) hM_le
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2),
      Real.rpow_logb (by positivity) (by norm_num) hn_pos]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le) hn_pos.le
  have hτ_le : ∀ᶠ n : ℕ in atTop, τ n ≤ 20 * (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hrank_le : latticeRank (vanishChowLattice n (d n)) ≤ 2 ^ n := by
      calc latticeRank (vanishChowLattice n (d n))
          ≤ Module.finrank ℤ (IntFun n) := Submodule.finrank_le _
        _ = 2 ^ n := by simp [IntFun, Cube]
    have hlog_le : Real.log (latticeRank (vanishChowLattice n (d n)) : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      by_cases hr0 : latticeRank (vanishChowLattice n (d n)) = 0
      · rw [hr0]; simp; positivity
      · have hr_pos : (0 : ℝ) < (latticeRank (vanishChowLattice n (d n)) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hr0
        calc Real.log (latticeRank (vanishChowLattice n (d n)) : ℝ)
            ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hr_pos (by exact_mod_cast hrank_le)
          _ = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    dsimp [τ]
    nlinarith
  have hgap : Tendsto (fun n : ℕ => (Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2) atTop atTop := by
    have hn_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlarge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2 := by
      have hC : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Δ n / (n : ℝ) :=
        hΔ_div.eventually_ge_atTop 100
      filter_upwards [hC, hτ_le, Filter.eventually_ge_atTop 2] with n hCn hτn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hΔn : 100 * (n : ℝ) ≤ Δ n := (le_div_iff₀ hn_pos).mp hCn
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hpi : Real.pi ≤ 3.15 := by have := Real.pi_lt_d4; linarith
      have hτ_nn : 0 ≤ τ n := by
        dsimp [τ]
        have : 0 ≤ Real.log (latticeRank (vanishChowLattice n (d n)) : ℝ) := by
          by_cases hr0 : latticeRank (vanishChowLattice n (d n)) = 0
          · rw [hr0]; simp
          · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hr0)
        linarith
      have hτsq : (τ n) ^ 2 ≤ (20 * (n : ℝ)) ^ 2 := by nlinarith
      have hΔsq : (100 * (n : ℝ)) ^ 2 ≤ (Δ n) ^ 2 := by nlinarith
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    exact Filter.tendsto_atTop_mono' atTop hlarge hn_atTop
  have hupper : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.exp (-((Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.exp (-((Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2)))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap)
    simpa using h0.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n
    rw [expectedRivals_eq]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · filter_upwards [hd, hgap.eventually_ge_atTop 0] with n hdn hgap_nn
    rw [expectedRivals_eq]
    have hΔ_pos : 0 < Δ n := by dsimp [Δ]; positivity
    have hdet_bound : ∀ P : Submodule ℤ (IntFun n), P ≤ vanishChowLattice n (d n) →
        0 < latticeRank P → (Δ n) ^ (latticeRank P) ≤ latticeDet P := by
      intro P hPL hrP
      have hthm := thm_lattice_vanishChow hdn hPL hrP
      have hrP_pos : (0 : ℝ) < (latticeRank P : ℝ) := by exact_mod_cast hrP
      have hmul : (latticeRank P : ℝ) * (A_nd n (d n) / (M n : ℝ)) ≤
          Real.logb 2 (latticeDet P) := by
        have := (le_div_iff₀ hrP_pos).mp hthm
        linarith
      calc (Δ n) ^ (latticeRank P)
          = (2 : ℝ) ^ ((latticeRank P : ℝ) * (A_nd n (d n) / (M n : ℝ))) := by
            dsimp [Δ]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), mul_comm]
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (latticeDet P)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hmul
        _ = latticeDet P := Real.rpow_logb (by positivity) (by norm_num) (latticeDet_pos P)
    have hnorm_ge : ∀ v ∈ T_d n (d n), 1 ≤ normSqR (intToReal n v) / (Δ n) ^ 2 := by
      intro v hv
      obtain ⟨_, hne, hmem⟩ := mem_T_d.mp hv
      let P := Submodule.span ℤ ({v} : Set (IntFun n))
      have hPL : P ≤ vanishChowLattice n (d n) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hrP : latticeRank P = 1 := by
        have hli : LinearIndependent ℤ (fun _ : Unit => v) := by
          rw [linearIndependent_unique_iff]
          exact hne
        have hspan : P = Submodule.span ℤ (Set.range (fun _ : Unit => v)) := by
          simp [P]
        unfold latticeRank
        rw [hspan, finrank_span_eq_card hli, Fintype.card_unit]
      have hdetP : latticeDet P = Real.sqrt (normSqR (intToReal n v)) :=
        latticeDet_span_singleton hne
      have h1 := hdet_bound P hPL (by omega)
      rw [hrP, pow_one, hdetP] at h1
      have hsq : (Δ n) ^ 2 ≤ normSqR (intToReal n v) := by
        have hnn : 0 ≤ normSqR (intToReal n v) := by
          unfold normSqR dotR; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
        rw [← Real.sq_sqrt hnn]
        nlinarith [hΔ_pos]
      rwa [one_le_div (sq_pos_of_pos hΔ_pos)]
    have hRM_sum := hRM n (vanishChowLattice n (d n)) (Δ n) hΔ_pos hdet_bound (T_d n (d n))
      (fun v hv => let ⟨_, hne, hmem⟩ := mem_T_d.mp hv; ⟨hmem, hne⟩)
    calc ∑ φ ∈ T_d n (d n), (2 : ℝ) ^ (-(supportWeight φ : ℝ))
        = ∑ φ ∈ T_d n (d n),
            Real.exp (-((Δ n) ^ 2 * Real.log 2) * (normSqR (intToReal n φ) / (Δ n) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro φ hφ
          obtain ⟨hch, _, _⟩ := mem_T_d.mp hφ
          rw [normSqR_of_isChangeFun hch, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
          congr 1
          field_simp [hΔ_pos.ne']
      _ ≤ ∑ φ ∈ T_d n (d n),
            Real.exp (-((Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2)) *
            Real.exp (-Real.pi * (τ n) ^ 2 * (normSqR (intToReal n φ) / (Δ n) ^ 2)) := by
          apply Finset.sum_le_sum
          intro φ hφ
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hge := hnorm_ge φ hφ
          nlinarith
      _ = Real.exp (-((Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2)) *
            ∑ φ ∈ T_d n (d n),
              Real.exp (-Real.pi * (τ n) ^ 2 * (normSqR (intToReal n φ) / (Δ n) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-((Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hRM_sum (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (-((Δ n) ^ 2 * Real.log 2 - Real.pi * (τ n) ^ 2)) := by ring

/-! ## 3. Verification at u_n, Theorem 1, and Corollary 1.1 -/

/-- Key numerical constant `c = e^2 * log 2 / √(8π) > 1` from Section 3. -/
private lemma upper_const_gt_one : 1 < Real.exp 2 * Real.log 2 / Real.sqrt (8 * Real.pi) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have he2 : (7.387 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hpi : Real.pi < 3.142 := by have := Real.pi_lt_d4; linarith
  have hden_pos : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hmul : (5.119 : ℝ) < Real.exp 2 * Real.log 2 := by nlinarith
  rw [one_lt_div hden_pos, Real.sqrt_lt' (by positivity)]
  nlinarith

/-- Verification of Lemma 3.1's hypothesis at `d = upperDeg n`:
    `A_nd n (upperDeg n) / 2^n - log_2 n → ∞`. -/
theorem tendsto_A_nd_upperDeg_sub_logb :
    Tendsto (fun n : ℕ => A_nd n (upperDeg n) / (2 : ℝ) ^ n - Real.logb 2 (n : ℝ)) atTop atTop := by
  obtain ⟨K, hK_pos, N0, hloc⟩ := local_asymptotic 1 (by norm_num)
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogb_atTop : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := by
    have : (fun n : ℕ => Real.logb 2 (n : ℝ)) = fun n : ℕ => Real.log (n : ℝ) / Real.log 2 := by
      ext n; rfl
    rw [this]
    exact hlog_atTop.atTop_div_const (Real.log_pos (by norm_num))
  let c : ℝ := Real.exp 2 * Real.log 2 / Real.sqrt (8 * Real.pi)
  have hc : 1 < c := upper_const_gt_one
  let c' : ℝ := (1 + c) / 2
  have hc'_gt : 1 < c' := by dsimp [c']; linarith
  have hc'_lt : c' < c := by dsimp [c']; linarith
  have htarget : Tendsto (fun n : ℕ => (c' - 1) * Real.logb 2 (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) hlogb_atTop
  refine Filter.tendsto_atTop_mono' atTop ?_ htarget
  let δ : ℝ := Real.log (c / c')
  have hδ_pos : 0 < δ := Real.log_pos ((one_lt_div (by positivity)).mpr hc'_lt)
  have herr1 : Tendsto (fun n : ℕ => K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have hbase : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h1 := hbase.comp tendsto_natCast_atTop_atTop
    have : (fun n : ℕ => K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) =
        fun n : ℕ => K * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by ext n; ring
    rw [this]; simpa using h1.const_mul K
  have herr2 : Tendsto (fun n : ℕ =>
      (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 5) / (n : ℝ)) atTop (nhds 0) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_log_div_nat
      have h1s : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp h1
        rwa [Real.sqrt_zero] at h
      refine h1s.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      rw [Real.sqrt_div hlog_nn, Real.sqrt_mul hn_pos.le]
      have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
    have h5 : Tendsto (fun n : ℕ => (5 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have : (fun n : ℕ => (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 5) / (n : ℝ)) =
        fun n : ℕ => 3 * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) + 5 / (n : ℝ) := by
      ext n; ring
    rw [this]; simpa using (hsq.const_mul 3).add h5
  have hinner_pos : ∀ᶠ n : ℕ in atTop,
      0 < Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4 := by
    have hrat : Tendsto (fun n : ℕ =>
        (2 * Real.log (Real.log (n : ℝ)) + 4) / Real.log (n : ℝ)) atTop (nhds 0) := by
      have h1 := tendsto_log_log_div_log
      have h2 : Tendsto (fun n : ℕ => (4 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_atTop
      have : (fun n : ℕ => (2 * Real.log (Real.log (n : ℝ)) + 4) / Real.log (n : ℝ)) =
          fun n : ℕ => 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) + 4 / Real.log (n : ℝ) := by
        ext n; ring
      rw [this]; simpa using (h1.const_mul 2).add h2
    filter_upwards [hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      Filter.eventually_ge_atTop 4] with n hlt hn4
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have := (div_lt_iff₀ hlog_pos).mp hlt
    linarith
  filter_upwards [Filter.eventually_ge_atTop (max N0 100),
    herr1.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)),
    herr2.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)),
    hinner_pos,
    upperDeg_asymptotic.eventually (Ioo_mem_nhds (by norm_num : (1/4 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 3/4))]
    with n hn he1 he2 hrad hu_asymp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hu_lt : upperDeg n < n := by
    have h1 := hu_asymp.1
    have := (lt_div_iff₀ hsq_pos).mp h1
    have : (upperDeg n : ℝ) < (n : ℝ) / 2 := by linarith
    have : (upperDeg n : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  let g : ℝ := Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4)) / 2
  have hg_nn : 0 ≤ g := by dsimp [g]; positivity
  have hg_le_half : g ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / 2 := by
    dsimp [g]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.sqrt_le_sqrt
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by
      apply Real.log_nonneg
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      rw [Real.le_log_iff_exp_le hn_pos]; linarith
    nlinarith
  have hg_le_n2 : g ≤ (n : ℝ) / 2 := by
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) := by
      calc _ ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    linarith
  have hceil_ge : (n : ℝ) / 2 - g ≤ (upperDeg n : ℝ) := by
    unfold upperDeg
    have : (n : ℝ) / 2 - g = (n : ℝ) / 2 - (1 / 2) *
        Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4)) := by
      dsimp [g]; ring
    rw [this]; exact Nat.le_ceil _
  have hceil_lt : (upperDeg n : ℝ) < (n : ℝ) / 2 - g + 1 := by
    unfold upperDeg
    have : (n : ℝ) / 2 - g = (n : ℝ) / 2 - (1 / 2) *
        Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4)) := by
      dsimp [g]; ring
    rw [this]; exact Nat.ceil_lt_add_one (by linarith)
  let t : ℝ := ((n : ℝ) - 1) / 2 - (upperDeg n : ℝ)
  have ht_diff : |t - g| ≤ 3 / 2 := by
    dsimp [t]; rw [abs_le]; constructor <;> linarith
  have ht_abs : |t| ≤ 1 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [one_mul]
    have hlo : (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (n : ℝ) / 2 - (upperDeg n : ℝ) :=
      (lt_div_iff₀ hsq_pos).mp hu_asymp.1
    have hhi : (n : ℝ) / 2 - (upperDeg n : ℝ) < (3 / 4 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      (div_lt_iff₀ hsq_pos).mp hu_asymp.2
    have hsq_ge : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right N0 100) hn)
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        rw [Real.le_log_iff_exp_le hn_pos]
        have := Real.exp_one_lt_d9; linarith
      nlinarith
    dsimp [t]; rw [abs_le]; constructor <;> linarith
  have hloc_n := hloc n (le_trans (le_max_left N0 100) hn) (upperDeg n) hu_lt ht_abs
  have h2g2 : 2 * g ^ 2 / (n : ℝ) =
      Real.log (n : ℝ) / 2 - Real.log (Real.log (n : ℝ)) - 2 := by
    dsimp [g]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']; ring
  have ht2_bound : 2 * t ^ 2 / (n : ℝ) ≤ 2 * g ^ 2 / (n : ℝ) +
      (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 5) / (n : ℝ) := by
    have ht_le : t ≤ g + 3 / 2 := (abs_le.mp ht_diff).2 |> fun h => by linarith
    have ht_ge : g - 3 / 2 ≤ t := (abs_le.mp ht_diff).1 |> fun h => by linarith
    have htsq : t ^ 2 ≤ g ^ 2 + 3 * g + 9 / 4 := by nlinarith
    have h2tsq : 2 * t ^ 2 ≤ 2 * g ^ 2 + (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 5) := by
      nlinarith [hg_le_half]
    rw [← add_div]
    exact div_le_div_of_nonneg_right h2tsq hn_pos.le
  have hlog_A : Real.log (c' * Real.logb 2 (n : ℝ)) ≤ Real.log (A_nd n (upperDeg n) / (2 : ℝ) ^ n) := by
    have hloc_lo : -localErr n (upperDeg n) ≤ K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) :=
      (abs_le.mp hloc_n).1 |> fun h => by linarith
    unfold localErr at hloc_lo
    have hlog_c : Real.log (c * Real.logb 2 (n : ℝ)) =
        Real.log ((n : ℝ) / (8 * Real.pi)) / 2 -
        (Real.log (n : ℝ) / 2 - Real.log (Real.log (n : ℝ)) - 2) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h8pi_pos : 0 < 8 * Real.pi := by positivity
      have hc_val : c * Real.logb 2 (n : ℝ) =
          Real.exp 2 * Real.log (n : ℝ) / Real.sqrt (8 * Real.pi) := by
        dsimp [c]; unfold Real.logb; field_simp [hlog2_pos.ne']
      rw [hc_val, Real.log_div (by positivity) (Real.sqrt_pos.mpr h8pi_pos).ne',
        Real.log_mul (Real.exp_pos 2).ne' hlog_pos.ne', Real.log_exp,
        Real.log_sqrt h8pi_pos.le, Real.log_div hn_pos.ne' h8pi_pos.ne']
      ring
    have hlog_c' : Real.log (c' * Real.logb 2 (n : ℝ)) = Real.log (c * Real.logb 2 (n : ℝ)) - δ := by
      have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlog_pos (Real.log_pos (by norm_num))
      dsimp [δ]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hlogb_pos.ne', Real.log_mul (by positivity) hlogb_pos.ne']
      ring
    rw [hlog_c', hlog_c]
    have ht_eq : ((n : ℝ) - 1) / 2 - (upperDeg n : ℝ) = t := rfl
    rw [ht_eq] at hloc_lo
    linarith [h2g2, ht2_bound, he1, he2]
  have hA_pos : 0 < A_nd n (upperDeg n) / (2 : ℝ) ^ n := by
    apply div_pos _ (by positivity)
    rw [A_nd_eq (by omega : 1 ≤ n) (upperDeg n)]
    have hc_pos : (0 : ℝ) < (Nat.choose (n - 1) (upperDeg n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : upperDeg n ≤ n - 1)
    positivity
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlog_pos (Real.log_pos (by norm_num))
  have hA_ge : c' * Real.logb 2 (n : ℝ) ≤ A_nd n (upperDeg n) / (2 : ℝ) ^ n :=
    (Real.log_le_log_iff (by positivity) hA_pos).mp hlog_A
  linarith

/-- **Upper bound of Theorem 1 (Section 3)**: assuming `ReverseMinkowskiHypothesis`,
    `Pr(D_B(f) ≤ u_n) → 1` as `n → ∞`. -/
theorem tendsto_prob_detDeg_le_upperDeg (hRM : ReverseMinkowskiHypothesis) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  have hu_lt : ∀ᶠ n : ℕ in atTop, upperDeg n < n := by
    filter_upwards [Filter.eventually_ge_atTop 4,
      upperDeg_asymptotic.eventually (Ioo_mem_nhds (by norm_num : (1/4 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 3/4))]
      with n hn4 hu
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (by omega : 0 < n))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    have := (lt_div_iff₀ hsq_pos).mp hu.1
    have : (upperDeg n : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hexp0 : Tendsto (fun n : ℕ => expectedRivals n (upperDeg n)) atTop (nhds 0) :=
    lemma_weighted hRM hu_lt tendsto_A_nd_upperDeg_sub_logb
  have hgt0 : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => upperDeg n < detDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ)) atTop (nhds 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => prob_detDeg_gt_le_expectedRivals n (upperDeg n)) hexp0
  have hcompl : ∀ n : ℕ,
      ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) =
      1 - ((Finset.univ.filter (fun f : BoolFun n => upperDeg n < detDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) := by
    intro n
    have hpart := card_filter_add_card_filter_not' (fun f : BoolFun n => detDeg f ≤ upperDeg n)
    have hneg : Finset.univ.filter (fun f : BoolFun n => ¬ detDeg f ≤ upperDeg n) =
        Finset.univ.filter (fun f : BoolFun n => upperDeg n < detDeg f) := by
      ext f; simp
    rw [hneg] at hpart
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    have hpartR : ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) +
        ((Finset.univ.filter (fun f : BoolFun n => upperDeg n < detDeg f)).card : ℝ) =
        (Fintype.card (BoolFun n) : ℝ) := by exact_mod_cast hpart
    field_simp [hcard_pos.ne']; linarith
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hgt0

/-- **Equation (3.2)** (`location_bounds`): assuming `ReverseMinkowskiHypothesis`,
    `Pr(ℓ_n ≤ D_B(f) ≤ u_n) → 1` as `n → ∞`. -/
theorem location_bounds (hRM : ReverseMinkowskiHypothesis) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  have hlo := tendsto_prob_detDeg_ge_lowerDeg
  have hhi := tendsto_prob_detDeg_le_upperDeg hRM
  have hsum : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) +
      ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) - 1) atTop (nhds 1) := by
    have h := (hlo.add hhi).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    have hunion : (Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f) ∪
        Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card ≤
        Fintype.card (BoolFun n) :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hinter : Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f) ∩
        Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n) =
        Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n) := by
      ext f; simp
    have hinc := Finset.card_union_add_card_inter
      (Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f))
      (Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n))
    rw [hinter] at hinc
    have hincR : ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) +
        ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) -
        (Fintype.card (BoolFun n) : ℝ) ≤
        ((Finset.univ.filter (fun f : BoolFun n =>
          lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card : ℝ) := by
      have : (Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card +
          (Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card ≤
          Fintype.card (BoolFun n) +
          (Finset.univ.filter (fun f : BoolFun n =>
            lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card := by omega
      have hR : ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) +
          ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) ≤
          (Fintype.card (BoolFun n) : ℝ) +
          ((Finset.univ.filter (fun f : BoolFun n =>
            lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n)).card : ℝ) := by exact_mod_cast this
      linarith
    rw [← add_div, sub_le_iff_le_add]
    have := div_le_div_of_nonneg_right hincR hcard_pos.le
    rw [sub_div, div_self hcard_pos.ne'] at this
    linarith
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- **Theorem 1** (Anthony 2026): assuming `ReverseMinkowskiHypothesis`, for every `ε > 0`,
    `Pr(|(n/2 - D_B(f)) / √(n ln n) - 1/2| < ε) → 1` as `n → ∞`. -/
theorem thm_A (hRM : ReverseMinkowskiHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (location_bounds hRM) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4,
      lowerDeg_asymptotic.eventually (Metric.ball_mem_nhds (1 / 2) hε),
      upperDeg_asymptotic.eventually (Metric.ball_mem_nhds (1 / 2) hε)]
      with n hn4 hlo hhi
    rw [Real.dist_eq] at hlo hhi
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (by omega : 0 < n))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : Finset.univ.filter (fun f : BoolFun n =>
        lowerDeg n ≤ detDeg f ∧ detDeg f ≤ upperDeg n) ⊆
      Finset.univ.filter (fun f : BoolFun n =>
        |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨h1, h2⟩ := hf
      have hf1 : (lowerDeg n : ℝ) ≤ (detDeg f : ℝ) := by exact_mod_cast h1
      have hf2 : (detDeg f : ℝ) ≤ (upperDeg n : ℝ) := by exact_mod_cast h2
      have hdiv1 : ((n : ℝ) / 2 - (upperDeg n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          ((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hsq_pos.le
      have hdiv2 : ((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          ((n : ℝ) / 2 - (lowerDeg n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hsq_pos.le
      rw [abs_lt] at hlo hhi ⊢
      constructor <;> linarith
    exact_mod_cast Finset.card_le_card hsub
  · filter_upwards with n
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- Explicit hypothesis for threshold-degree concentration around `n/2`
    (Anthony 1995 & Anthony 2026, arXiv:2610.15057v2): for every `ε > 0`,
    `Pr(|(td(f) - n/2) / √(n ln n)| < ε) → 1`. -/
def ThresholdDegreeCentralHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1)

/-- **Corollary 1.1** (Anthony 2026): assuming `ReverseMinkowskiHypothesis` and
    `ThresholdDegreeCentralHypothesis`, the gap `(td(f) - D_B(f)) / √(n ln n)`
    converges in probability to `1/2`. -/
theorem cor_gap (hRM : ReverseMinkowskiHypothesis) (hTD : ThresholdDegreeCentralHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  have h1 := thm_A hRM (half_pos hε)
  have h2 := hTD (ε / 2) (half_pos hε)
  have hsum : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε / 2)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) +
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))| < ε / 2)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) - 1) atTop (nhds 1) := by
    have h := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    let A := Finset.univ.filter (fun f : BoolFun n =>
      |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε / 2)
    let B := Finset.univ.filter (fun f : BoolFun n =>
      |((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))| < ε / 2)
    let C := Finset.univ.filter (fun f : BoolFun n =>
      |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)
    have hsub : A ∩ B ⊆ C := by
      intro f hf
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at hf ⊢
      have heq : ((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2 =
          (((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2) +
          ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring
      rw [heq]
      calc _ ≤ |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| +
            |((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))| :=
          abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hf.1 hf.2
        _ = ε := add_halves ε
    have hinc := Finset.card_union_add_card_inter A B
    have hunion : (A ∪ B).card ≤ Fintype.card (BoolFun n) :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hleC : (A ∩ B).card ≤ C.card := Finset.card_le_card hsub
    have hnat : A.card + B.card ≤ Fintype.card (BoolFun n) + C.card := by omega
    have hR : (A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ) ≤ (C.card : ℝ) := by
      have : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card (BoolFun n) : ℝ) + (C.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    show (A.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) +
        (B.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) - 1 ≤
        (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
    rw [← add_div, sub_le_iff_le_add]
    have := div_le_div_of_nonneg_right hR hcard_pos.le
    rw [sub_div, div_self hcard_pos.ne'] at this
    linarith
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

end Anthony2026
