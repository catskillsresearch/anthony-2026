module

public import Anthony2026.HypothesisAudit

/-!
# Unconditional Approximation-Profile Lower Bounds in the Linear-Subthreshold Regime

Closes the entire linear-subthreshold band `IsLinearSubthresholdProfileSeq` (`d(n) / n → 0`)
and extends unconditionally into the constant-fraction linear regime `d(n) + 1 ≤ n / 32`,
with zero external hypotheses and independently of reverse Minkowski.

## Method: Clean-Ball Interpolation + Walsh–Möbius Parseval

For any `η ∈ nearMinorArc n k`, let `E = torusEnergy η < (log 2 / π²) A_{n,k}`.
Assuming `16 · 4^k · m_{n,k}³ · max ((log 2 / π²) A_{n,k}) 0 < 2^n`:
1. Set `δ = 1 / (4 · 2^k · m_{n,k})` and `Bad = {x ∈ Cube n | distZ (ψ_η(x)) ≥ δ}`.
   By Markov's inequality, `|Bad| ≤ 16 · 4^k · m_{n,k}² · E`.
2. Double-counting pairs `(x₀, y)` with `y ∈ B(x₀, k) ∩ Bad` yields
   `∑_{x₀} |B(x₀, k) ∩ Bad| = m_{n,k} · |Bad| < 2^n`, so there exists `x₀ ∈ Cube n`
   whose Hamming ball `B(x₀, k)` is disjoint from `Bad`.
3. Define the degree-`≤ k` integer polynomial `m'` interpolating `m(x) = round (ψ_η(x))`
   on `B(x₀, k)` via Boolean Möbius inversion in the shifted variable `y = x ⊕ x₀`.
   Then `q = ψ_η - m'` has degree `≤ k` in `y` and agrees with `r = ψ_η - m` on `B(x₀, k)`,
   so every shifted Möbius coefficient satisfies `|b_S| ≤ 2^k · δ = 1 / (4 · m_{n,k})`,
   giving `|q(x)| ≤ 1/4` for ALL `x ∈ Cube n`.
4. Hence `distZ (ψ_η(x)) = |q(x)|` for every `x ∈ Cube n`, so `∑_x q(x)² = E`.
   - If `m' = 0`, then `|ψ_η(x)| ≤ 1/4 ≤ 1/2` for all `x`, contradicting `η ∉ majorArc n k`.
   - If `m' ≠ 0`, shifting back to `x` gives integer coefficients `c'_S ∈ ℤ` with some `|c'_{S₀}| ≥ 1`,
     so `d_S = η_S - c'_S` has `|d_{S₀}| ≥ 1/2`. Inverting `fourierTriangularMap` by Möbius inversion
     and applying Parseval (`sum_torusPhase_sq_eq`) gives
     `1/4 ≤ d_{S₀}² ≤ 4^k · m_{n,k} · 2^{-n} · E`, contradicting `16 · 4^k · m_{n,k}³ · E < 2^n`.
5. Thus `nearMinorArc n k = ∅`. Using the elementary binomial bound `m_{n,k} ≤ (e · n / k)^k`,
   the condition holds eventually for every sequence with `d(n) + 1 ≤ n / 32`, and hence
   for every `IsLinearSubthresholdProfileSeq d`.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter MeasureTheory

/-! ## Section 1: Walsh–Möbius Inversion and Parseval Lower Bound -/

/-- Alternating sum over subsets of a finite set: `∑_{V ⊆ W} (-1)^|V| = if W = ∅ then 1 else 0`. -/
lemma sum_neg_one_pow_powerset {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (W : Finset α) :
    (∑ V ∈ W.powerset, (-1 : R) ^ V.card) = if W = ∅ then 1 else 0 := by
  by_cases hW : W = ∅
  · subst hW; simp
  · simp only [hW, ite_false]
    have h := Finset.prod_add (fun _ : α => (1 : R)) (fun _ : α => (-1 : R)) W
    have hzero : (∏ _i ∈ W, ((1 : R) + (-1 : R))) = 0 := by
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hW
      exact Finset.prod_eq_zero ha (by ring)
    rw [hzero] at h
    calc ∑ V ∈ W.powerset, (-1 : R) ^ V.card
        = ∑ V ∈ W.powerset, (∏ _i ∈ V, (-1 : R)) * (∏ _i ∈ W \ V, (1 : R)) := by
          apply Finset.sum_congr rfl
          intro V _
          simp [Finset.prod_const]
      _ = ∑ V ∈ W.powerset, (∏ _i ∈ V, (1 : R)) * (∏ _i ∈ W \ V, (-1 : R)) := by
          refine Finset.sum_bij (fun V _ => W \ V) ?_ ?_ ?_ ?_
          · intro V _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
          · intro V₁ hV₁ V₂ hV₂ heq
            have h1 := Finset.mem_powerset.mp hV₁
            have h2 := Finset.mem_powerset.mp hV₂
            rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
          · intro U hU
            have hUsub := Finset.mem_powerset.mp hU
            exact ⟨W \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
              Finset.sdiff_sdiff_eq_self hUsub⟩
          · intro V hV
            rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hV), mul_comm]
      _ = 0 := h.symm

/-- Exact cardinality of `SubsetsLe n k` is `m_nd n k`. -/
lemma card_subsetsLe (n k : ℕ) : Fintype.card (SubsetsLe n k) = m_nd n k := by
  classical
  rw [Fintype.card_subtype]
  unfold m_nd
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)) =
      (Finset.range (k + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, h⟩ => by omega⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- Exact Möbius inversion of `fourierTriangularMap n k`:
    `2^{-|S₀|} · η_{S₀} = ∑_{U ⊇ S₀, |U| ≤ k} (-1)^{|U| - |S₀|} · (fourierTriangularMap n k η U)`. -/
lemma mobius_inv_fourierTriangularMap {n k : ℕ} (η : SubsetsLe n k → ℝ) (S₀ : SubsetsLe n k) :
    (2 : ℝ) ^ (-(S₀.1.card : ℤ)) * η S₀ =
      ∑ U : SubsetsLe n k,
        if S₀.1 ⊆ U.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) * fourierTriangularMap n k η U
        else 0 := by
  classical
  have hexpand : (∑ U : SubsetsLe n k,
      if S₀.1 ⊆ U.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) * fourierTriangularMap n k η U
      else 0) =
      ∑ U : SubsetsLe n k, ∑ S : SubsetsLe n k,
        if S₀.1 ⊆ U.1 ∧ U.1 ⊆ S.1 then
          (-1 : ℝ) ^ (U.1.card - S₀.1.card) * ((2 : ℝ) ^ (-(S.1.card : ℤ)) * η S)
        else 0 := by
    apply Finset.sum_congr rfl
    intro U _
    by_cases hSU : S₀.1 ⊆ U.1
    · simp only [hSU, true_and, ite_true]
      simp only [fourierTriangularMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        fourierTriangularMatrix, Matrix.of_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> ring
    · simp [hSU]
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ S : SubsetsLe n k,
      (∑ U : SubsetsLe n k,
        if S₀.1 ⊆ U.1 ∧ U.1 ⊆ S.1 then
          (-1 : ℝ) ^ (U.1.card - S₀.1.card) * ((2 : ℝ) ^ (-(S.1.card : ℤ)) * η S)
        else 0) =
      if S = S₀ then (2 : ℝ) ^ (-(S₀.1.card : ℤ)) * η S₀ else 0 := by
    intro S
    by_cases hS : S₀.1 ⊆ S.1
    · have hbij : (∑ U : SubsetsLe n k,
          if S₀.1 ⊆ U.1 ∧ U.1 ⊆ S.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) else 0) =
          ∑ V ∈ (S.1 \ S₀.1).powerset, (-1 : ℝ) ^ V.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun U _ => U.1 \ S₀.1) ?_ ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hU.2 Subset.rfl)
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
          apply Subtype.ext
          rw [← Finset.union_sdiff_of_subset hU₁.1, ← Finset.union_sdiff_of_subset hU₂.1, heq]
        · intro V hV
          have hVsub : V ⊆ S.1 \ S₀.1 := Finset.mem_powerset.mp hV
          have hdisj : Disjoint S₀.1 V :=
            Disjoint.mono_right hVsub Finset.disjoint_sdiff
          have hUsub : S₀.1 ∪ V ⊆ S.1 :=
            Finset.union_subset hS (hVsub.trans Finset.sdiff_subset)
          have hUcard : (S₀.1 ∪ V).card ≤ k := (Finset.card_le_card hUsub).trans S.2
          refine ⟨⟨S₀.1 ∪ V, hUcard⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Finset.subset_union_left, hUsub⟩
          · exact Finset.union_sdiff_cancel_left hdisj
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          rw [Finset.card_sdiff_of_subset hU.1]
      have hfac : (∑ U : SubsetsLe n k,
          if S₀.1 ⊆ U.1 ∧ U.1 ⊆ S.1 then
            (-1 : ℝ) ^ (U.1.card - S₀.1.card) * ((2 : ℝ) ^ (-(S.1.card : ℤ)) * η S)
          else 0) =
          (∑ U : SubsetsLe n k,
            if S₀.1 ⊆ U.1 ∧ U.1 ⊆ S.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) else 0) *
          ((2 : ℝ) ^ (-(S.1.card : ℤ)) * η S) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro U _
        split_ifs <;> ring
      rw [hfac, hbij, sum_neg_one_pow_powerset]
      by_cases heq : S = S₀
      · subst heq; simp
      · have hne : S.1 \ S₀.1 ≠ ∅ := by
          intro h
          have hsub2 : S.1 ⊆ S₀.1 := Finset.sdiff_eq_empty_iff_subset.mp h
          exact heq (Subtype.ext (Finset.Subset.antisymm hsub2 hS))
        simp only [heq, hne, ite_false, zero_mul]
    · have hne : S ≠ S₀ := fun heq => hS (heq ▸ Subset.rfl)
      simp only [hne, ite_false]
      apply Finset.sum_eq_zero
      intro U _
      have hnot : ¬ (S₀.1 ⊆ U.1 ∧ U.1 ⊆ S.1) := fun h => hS (h.1.trans h.2)
      simp only [hnot, ite_false]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Walsh–Möbius Parseval lower bound**: for any `η : SubsetsLe n k → ℝ` and any `S₀`,
    `(η S₀)² ≤ 4^k · m_{n,k} · 2^{-n} · ∑_{x ∈ Cube n} (torusPhase η x)²`. -/
lemma sq_le_four_pow_mul_m_nd_mul_sum_sq {n k : ℕ} (η : SubsetsLe n k → ℝ) (S₀ : SubsetsLe n k) :
    (η S₀) ^ 2 ≤ (4 : ℝ) ^ k * (m_nd n k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
      ∑ x : Cube n, (torusPhase η x) ^ 2 := by
  have hinv := mobius_inv_fourierTriangularMap η S₀
  have hη : η S₀ = (2 : ℝ) ^ S₀.1.card * ∑ U : SubsetsLe n k,
      if S₀.1 ⊆ U.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) * fourierTriangularMap n k η U
      else 0 := by
    have hmul : (2 : ℝ) ^ (S₀.1.card : ℤ) * ((2 : ℝ) ^ (-(S₀.1.card : ℤ)) * η S₀) = η S₀ := by
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
    rw [← hmul, hinv, zpow_natCast]
  have hcs : (∑ U : SubsetsLe n k,
      if S₀.1 ⊆ U.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) * fourierTriangularMap n k η U
      else 0) ^ 2 ≤
      (Fintype.card (SubsetsLe n k) : ℝ) *
        ∑ U : SubsetsLe n k, (fourierTriangularMap n k η U) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SubsetsLe n k))
      (fun _ => (1 : ℝ))
      (fun U => if S₀.1 ⊆ U.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) * fourierTriangularMap n k η U
        else 0)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply Finset.sum_le_sum
    intro U _
    split_ifs
    · rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp [sq_nonneg]
  have h4 : ((2 : ℝ) ^ S₀.1.card) ^ 2 ≤ (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) S₀.2
  have hparseval := sum_torusPhase_sq_eq η
  have hsum_eq : ∑ U : SubsetsLe n k, (fourierTriangularMap n k η U) ^ 2 =
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, (torusPhase η x) ^ 2 := by
    rw [hparseval, ← mul_assoc, ← zpow_natCast (2 : ℝ) n,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]
  calc (η S₀) ^ 2
      = ((2 : ℝ) ^ S₀.1.card) ^ 2 * (∑ U : SubsetsLe n k,
          if S₀.1 ⊆ U.1 then (-1 : ℝ) ^ (U.1.card - S₀.1.card) * fourierTriangularMap n k η U
          else 0) ^ 2 := by rw [hη, mul_pow]
    _ ≤ (4 : ℝ) ^ k * ((m_nd n k : ℝ) * ∑ U : SubsetsLe n k, (fourierTriangularMap n k η U) ^ 2) := by
        rw [← card_subsetsLe n k]
        exact mul_le_mul h4 hcs (sq_nonneg _) (by positivity)
    _ = (4 : ℝ) ^ k * (m_nd n k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
          ∑ x : Cube n, (torusPhase η x) ^ 2 := by rw [hsum_eq]; ring

/-! ## Section 2: XOR-Shift of Degree-`≤ k` Polynomials and Boolean Möbius Interpolation -/

/-- Coordinatewise XOR on the Boolean cube. -/
def xorCube {n : ℕ} (x₀ x : Cube n) : Cube n := fun i => xor (x₀ i) (x i)

@[simp] lemma xorCube_involutive {n : ℕ} (x₀ x : Cube n) : xorCube x₀ (xorCube x₀ x) = x := by
  funext i; unfold xorCube; cases x₀ i <;> cases x i <;> rfl

/-- Indicator cube point `1_T : Cube n`. -/
def indCube {n : ℕ} (T : Finset (Fin n)) : Cube n := fun i => decide (i ∈ T)

/-- Polymorphic degree-`≤ k` polynomial evaluation over any commutative ring `R`. -/
def polyEval {n k : ℕ} {R : Type*} [CommRing R] (c : SubsetsLe n k → R) (x : Cube n) : R :=
  ∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then c S else 0

lemma polyEval_real_eq_torusPhase {n k : ℕ} (η : SubsetsLe n k → ℝ) (x : Cube n) :
    polyEval η x = torusPhase η x := rfl

/-- Shifted Möbius coefficients under `x ↦ xorCube x₀ x`, polymorphic over any `CommRing R`. -/
def shiftCoeffs {n k : ℕ} {R : Type*} [CommRing R] (x₀ : Cube n)
    (c : SubsetsLe n k → R) (U : SubsetsLe n k) : R :=
  ∑ S : SubsetsLe n k,
    if U.1 ⊆ S.1 ∧ ∀ i ∈ S.1 \ U.1, x₀ i = true then
      (-1 : R) ^ ((U.1.filter (fun i => x₀ i = true)).card) * c S
    else 0

/-- Helper: indicator of a set as a product of coordinate indicators. -/
lemma ite_forall_eq_prod {n : ℕ} {R : Type*} [CommRing R] (P : Fin n → Prop) [DecidablePred P]
    (S : Finset (Fin n)) :
    (if ∀ i ∈ S, P i then (1 : R) else 0) = ∏ i ∈ S, if P i then (1 : R) else 0 := by
  split_ifs with h
  · symm; exact Finset.prod_eq_one (fun i hi => by rw [ite_eq_left_iff]; intro hn; exact absurd (h i hi) hn)
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    exact (Finset.prod_eq_zero hi (by rw [ite_eq_right_iff]; intro h'; exact absurd h' hni)).symm

/-- Expansion of a single shifted indicator `1_{S ⊆ pos(x₀ ⊕ y)}` in the `y`-indicator basis. -/
lemma indicator_xorCube_eq {n : ℕ} {R : Type*} [CommRing R] (x₀ y : Cube n) (S : Finset (Fin n)) :
    (if ∀ i ∈ S, (xorCube x₀ y) i = true then (1 : R) else 0) =
      ∑ U ∈ S.powerset,
        if ∀ i ∈ S \ U, x₀ i = true then
          (-1 : R) ^ ((U.filter (fun i => x₀ i = true)).card) *
            (if ∀ i ∈ U, y i = true then (1 : R) else 0)
        else 0 := by
  classical
  let S₀ := S.filter (fun i => x₀ i = false)
  let S₁ := S.filter (fun i => x₀ i = true)
  have hprod : (if ∀ i ∈ S, (xorCube x₀ y) i = true then (1 : R) else 0) =
      (∏ i ∈ S₀, if y i = true then (1 : R) else 0) *
      (∏ i ∈ S₁, ((1 : R) + (-(if y i = true then (1 : R) else 0)))) := by
    rw [ite_forall_eq_prod]
    have hpart : S = S₀ ∪ S₁ := by
      ext i; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      cases x₀ i <;> simp
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1
      simp only [S₀, S₁, Finset.mem_filter] at hi0 hi1
      rw [hi0.2] at hi1; exact Bool.false_ne_true hi1.2
    conv_lhs => rw [hpart, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have h0 : x₀ i = false := (Finset.mem_filter.mp hi).2
      simp [xorCube, h0]
    · apply Finset.prod_congr rfl
      intro i hi
      have h1' : x₀ i = true := (Finset.mem_filter.mp hi).2
      cases hy : y i <;> simp [xorCube, h1', hy]
  rw [hprod, Finset.prod_add, Finset.mul_sum]
  have hterm : ∀ T ∈ S₁.powerset,
      (∏ i ∈ S₀, if y i = true then (1 : R) else 0) *
        ((∏ _i ∈ S₁ \ T, (1 : R)) * ∏ i ∈ T, -(if y i = true then (1 : R) else 0)) =
      (-1 : R) ^ T.card * (if ∀ i ∈ S₀ ∪ T, y i = true then (1 : R) else 0) := by
    intro T hT
    have hTsub : T ⊆ S₁ := Finset.mem_powerset.mp hT
    have hdisjT : Disjoint S₀ T := Disjoint.mono_right hTsub (by
      rw [Finset.disjoint_left]; intro i hi0 hi1
      simp only [S₀, S₁, Finset.mem_filter] at hi0 hi1
      rw [hi0.2] at hi1; exact Bool.false_ne_true hi1.2)
    simp only [Finset.prod_const_one, one_mul, Finset.prod_neg]
    have hprod_ind : (∏ i ∈ S₀, if y i = true then (1 : R) else 0) *
        (∏ i ∈ T, if y i = true then (1 : R) else 0) =
        if ∀ i ∈ S₀ ∪ T, y i = true then (1 : R) else 0 := by
      rw [← Finset.prod_union hdisjT, ← ite_forall_eq_prod]
    calc (∏ i ∈ S₀, if y i = true then (1 : R) else 0) *
          ((-1 : R) ^ T.card * ∏ i ∈ T, if y i = true then (1 : R) else 0)
        = (-1 : R) ^ T.card * ((∏ i ∈ S₀, if y i = true then (1 : R) else 0) *
            ∏ i ∈ T, if y i = true then (1 : R) else 0) := by ring
      _ = (-1 : R) ^ T.card * (if ∀ i ∈ S₀ ∪ T, y i = true then (1 : R) else 0) := by
          rw [hprod_ind]
  have hsum_swap : (∑ T ∈ S₁.powerset,
      (∏ i ∈ S₀, if y i = true then (1 : R) else 0) *
        ((∏ _i ∈ T, (1 : R)) * ∏ i ∈ S₁ \ T, -(if y i = true then (1 : R) else 0))) =
      ∑ T ∈ S₁.powerset,
        (-1 : R) ^ T.card * (if ∀ i ∈ S₀ ∪ T, y i = true then (1 : R) else 0) := by
    refine Finset.sum_bij (fun T _ => S₁ \ T) ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
          ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq]
    · intro U hU
      exact ⟨S₁ \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)⟩
    · intro T hT
      have h1 := hterm (S₁ \ T) (Finset.mem_powerset.mpr Finset.sdiff_subset)
      rwa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)] at h1
  rw [hsum_swap]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun U _ => U.filter (fun i => x₀ i = true)) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    exact Finset.mem_powerset.mpr (Finset.filter_subset_filter _ hU.1)
  · intro U₁ hU₁ U₂ hU₂ heq
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
    ext i
    by_cases hx : x₀ i = true
    · have : i ∈ U₁.filter (fun j => x₀ j = true) ↔ i ∈ U₂.filter (fun j => x₀ j = true) := by
        rw [heq]
      simpa [hx] using this
    · constructor <;> intro hi
      · by_contra hni
        exact hx (hU₂.2 i (Finset.mem_sdiff.mpr ⟨hU₁.1 hi, hni⟩))
      · by_contra hni
        exact hx (hU₁.2 i (Finset.mem_sdiff.mpr ⟨hU₂.1 hi, hni⟩))
  · intro T hT
    have hTsub : T ⊆ S₁ := Finset.mem_powerset.mp hT
    have hUsub : S₀ ∪ T ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (hTsub.trans (Finset.filter_subset _ _))
    refine ⟨S₀ ∪ T, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hUsub, fun i hi => ?_⟩
      rw [Finset.mem_sdiff] at hi
      by_contra hne
      have hxf : x₀ i = false := Bool.eq_false_iff.mpr hne
      exact hi.2 (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨hi.1, hxf⟩))
    · ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h0 | h1, hx⟩
        · exfalso; have := (Finset.mem_filter.mp h0).2; rw [this] at hx; exact Bool.false_ne_true hx
        · exact h1
      · intro hi
        exact ⟨Or.inr hi, (Finset.mem_filter.mp (hTsub hi)).2⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    have hUeq : S₀ ∪ U.filter (fun i => x₀ i = true) = U := by
      ext i
      simp only [S₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hiS, hxf⟩ | ⟨hiU, _⟩)
        · by_contra hni
          have := hU.2 i (Finset.mem_sdiff.mpr ⟨hiS, hni⟩)
          rw [hxf] at this; exact Bool.false_ne_true this
        · exact hiU
      · intro hiU
        cases hx : x₀ i
        · exact Or.inl ⟨hU.1 hiU, rfl⟩
        · exact Or.inr ⟨hiU, rfl⟩
    rw [hUeq]

/-- **Polymorphic XOR-shift identity**: shifting `x ↦ xorCube x₀ x` preserves degree `≤ k`
    over any commutative ring `R` (used over both `ℝ` and `ℤ`). -/
lemma polyEval_xorCube {n k : ℕ} {R : Type*} [CommRing R] (x₀ : Cube n)
    (c : SubsetsLe n k → R) (y : Cube n) :
    polyEval c (xorCube x₀ y) = polyEval (shiftCoeffs x₀ c) y := by
  classical
  unfold polyEval shiftCoeffs
  have h1 : (∑ S : SubsetsLe n k, if ∀ i ∈ S.1, (xorCube x₀ y) i = true then c S else 0) =
      ∑ S : SubsetsLe n k, c S * (if ∀ i ∈ S.1, (xorCube x₀ y) i = true then (1 : R) else 0) := by
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
  rw [h1]
  simp_rw [indicator_xorCube_eq x₀ y]
  have h2 : (∑ S : SubsetsLe n k, c S * ∑ U ∈ S.1.powerset,
        if ∀ i ∈ S.1 \ U, x₀ i = true then
          (-1 : R) ^ ((U.filter (fun i => x₀ i = true)).card) *
            (if ∀ i ∈ U, y i = true then (1 : R) else 0)
        else 0) =
      ∑ S : SubsetsLe n k, ∑ U : SubsetsLe n k,
        if U.1 ⊆ S.1 ∧ ∀ i ∈ S.1 \ U.1, x₀ i = true then
          (-1 : R) ^ ((U.1.filter (fun i => x₀ i = true)).card) * c S *
            (if ∀ i ∈ U.1, y i = true then (1 : R) else 0)
        else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_filter]
    have hpow : (∑ U ∈ S.1.powerset,
        c S * (if ∀ i ∈ S.1 \ U, x₀ i = true then
          (-1 : R) ^ ((U.filter (fun i => x₀ i = true)).card) *
            (if ∀ i ∈ U, y i = true then (1 : R) else 0)
        else 0)) =
        ∑ U ∈ S.1.powerset.filter (fun U => ∀ i ∈ S.1 \ U, x₀ i = true),
          (-1 : R) ^ ((U.filter (fun i => x₀ i = true)).card) * c S *
            (if ∀ i ∈ U, y i = true then (1 : R) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro U _; split_ifs <;> ring
    rw [hpow]
    refine Finset.sum_bij (fun U _ => U.1) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hU ⊢
      exact hU
    · intro U₁ _ U₂ _ h; exact Subtype.ext h
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU
      exact ⟨⟨U, (Finset.card_le_card hU.1).trans S.2⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hU, rfl⟩
    · intro _ _; rfl
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  split_ifs with hy
  · apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
  · apply Finset.sum_eq_zero; intro S _; split_ifs <;> ring

/-- Boolean Möbius coefficient `∑_{T ⊆ S} (-1)^{|S| - |T|} f(1_T)`. -/
def mobiusCoeff {n : ℕ} {R : Type*} [CommRing R] (f : Cube n → R) (S : Finset (Fin n)) : R :=
  ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (indCube T)

/-- Boolean Möbius inversion recovers coefficients of any degree-`≤ k` polynomial. -/
lemma mobiusCoeff_polyEval {n k : ℕ} {R : Type*} [CommRing R]
    (c : SubsetsLe n k → R) (S : SubsetsLe n k) :
    mobiusCoeff (polyEval c) S.1 = c S := by
  classical
  unfold mobiusCoeff polyEval
  have h1 : (∑ T ∈ S.1.powerset, (-1 : R) ^ (S.1.card - T.card) *
      ∑ U : SubsetsLe n k, if ∀ i ∈ U.1, (indCube T) i = true then c U else 0) =
      ∑ T ∈ S.1.powerset, ∑ U : SubsetsLe n k,
        if U.1 ⊆ T then (-1 : R) ^ (S.1.card - T.card) * c U else 0 := by
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    have hiff : (∀ i ∈ U.1, (indCube T) i = true) ↔ U.1 ⊆ T := by
      simp [indCube, Finset.subset_iff]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · ring
  rw [h1, Finset.sum_comm]
  have hinner : ∀ U : SubsetsLe n k,
      (∑ T ∈ S.1.powerset, if U.1 ⊆ T then (-1 : R) ^ (S.1.card - T.card) * c U else 0) =
      if U = S then c S else 0 := by
    intro U
    by_cases hUS : U.1 ⊆ S.1
    · have hfac : (∑ T ∈ S.1.powerset,
          if U.1 ⊆ T then (-1 : R) ^ (S.1.card - T.card) * c U else 0) =
          (∑ T ∈ S.1.powerset, if U.1 ⊆ T then (-1 : R) ^ (S.1.card - T.card) else 0) * c U := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro T _; split_ifs <;> ring
      have hbij : (∑ T ∈ S.1.powerset, if U.1 ⊆ T then (-1 : R) ^ (S.1.card - T.card) else 0) =
          ∑ V ∈ (S.1 \ U.1).powerset, (-1 : R) ^ V.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun T _ => S.1 \ T) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl hT.2)
        · intro T₁ hT₁ T₂ hT₂ heq
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
          rw [← Finset.sdiff_sdiff_eq_self hT₁.1, ← Finset.sdiff_sdiff_eq_self hT₂.1, heq]
        · intro V hV
          have hVsub : V ⊆ S.1 \ U.1 := Finset.mem_powerset.mp hV
          have hVsubS : V ⊆ S.1 := hVsub.trans Finset.sdiff_subset
          refine ⟨S.1 \ V, ?_, Finset.sdiff_sdiff_eq_self hVsubS⟩
          simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset, fun i hi => ?_⟩
          refine Finset.mem_sdiff.mpr ⟨hUS hi, fun hiV => ?_⟩
          exact (Finset.mem_sdiff.mp (hVsub hiV)).2 hi
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [Finset.card_sdiff_of_subset hT.1]
      rw [hfac, hbij, sum_neg_one_pow_powerset]
      by_cases heq : U = S
      · subst heq; simp
      · have hne : S.1 \ U.1 ≠ ∅ := fun h =>
          heq (Subtype.ext (Finset.Subset.antisymm hUS (Finset.sdiff_eq_empty_iff_subset.mp h)))
        simp [heq, hne]
    · have hne : U ≠ S := fun heq => hUS (heq ▸ Subset.rfl)
      simp only [hne, ite_false]
      apply Finset.sum_eq_zero
      intro T hT
      have hTS := Finset.mem_powerset.mp hT
      have : ¬ U.1 ⊆ T := fun h => hUS (h.trans hTS)
      simp [this]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Möbius-interpolating polynomial agrees with `f` on every `1_U` with `|U| ≤ k`. -/
lemma polyEval_mobiusCoeff_eq {n k : ℕ} {R : Type*} [CommRing R]
    (f : Cube n → R) (U : Finset (Fin n)) (hU : U.card ≤ k) :
    polyEval (fun S : SubsetsLe n k => mobiusCoeff f S.1) (indCube U) = f (indCube U) := by
  classical
  unfold polyEval mobiusCoeff
  have h1 : (∑ S : SubsetsLe n k, if ∀ i ∈ S.1, (indCube U) i = true then
        ∑ T ∈ S.1.powerset, (-1 : R) ^ (S.1.card - T.card) * f (indCube T) else 0) =
      ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (indCube T) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S.1) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, indCube, decide_eq_true_eq] at hS
      exact Finset.mem_powerset.mpr hS
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro S hS
      have hSsub := Finset.mem_powerset.mp hS
      refine ⟨⟨S, (Finset.card_le_card hSsub).trans hU⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, indCube, decide_eq_true_eq]
      exact hSsub
    · intro _ _; rfl
  rw [h1]
  have h2 : (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (indCube T)) =
      ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
        if T ⊆ S then (-1 : R) ^ (S.card - T.card) * f (indCube T) else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    have hSU := Finset.mem_powerset.mp hS
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hSU, h⟩, fun h => h.2⟩
    · intro _ _; rfl
  rw [h2, Finset.sum_comm]
  have hinner : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset, if T ⊆ S then (-1 : R) ^ (S.card - T.card) * f (indCube T) else 0) =
      if T = U then f (indCube U) else 0 := by
    intro T hT
    have hTU := Finset.mem_powerset.mp hT
    have hfac : (∑ S ∈ U.powerset,
        if T ⊆ S then (-1 : R) ^ (S.card - T.card) * f (indCube T) else 0) =
        (∑ S ∈ U.powerset, if T ⊆ S then (-1 : R) ^ (S.card - T.card) else 0) * f (indCube T) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
    have hbij : (∑ S ∈ U.powerset, if T ⊆ S then (-1 : R) ^ (S.card - T.card) else 0) =
        ∑ V ∈ (U \ T).powerset, (-1 : R) ^ V.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 Subset.rfl)
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, heq]
      · intro V hV
        have hVsub := Finset.mem_powerset.mp hV
        refine ⟨T ∪ V, ?_, Finset.union_sdiff_cancel_left (Disjoint.mono_right hVsub Finset.disjoint_sdiff)⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hTU (hVsub.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.card_sdiff_of_subset hS.2]
    rw [hfac, hbij, sum_neg_one_pow_powerset]
    by_cases heq : T = U
    · subst heq; simp
    · have hne : U \ T ≠ ∅ := fun h =>
        heq (Finset.Subset.antisymm hTU (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [heq, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Finset.mem_powerset]

/-! ## Section 3: Clean-Ball Pigeonhole and Vanishing of `nearMinorArc` -/

/-- Hamming ball of radius `k` around `x₀` in `Cube n`. -/
def hammingBall (n k : ℕ) (x₀ : Cube n) : Finset (Cube n) :=
  Finset.univ.filter (fun x : Cube n => (Finset.univ.filter (fun i : Fin n => x i ≠ x₀ i)).card ≤ k)

lemma mem_hammingBall_comm {n k : ℕ} (x₀ y : Cube n) :
    y ∈ hammingBall n k x₀ ↔ x₀ ∈ hammingBall n k y := by
  simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (Finset.univ.filter (fun i : Fin n => y i ≠ x₀ i)) =
      (Finset.univ.filter (fun i : Fin n => x₀ i ≠ y i)) := by
    ext i; simp [ne_comm]
  rw [this]

lemma filter_xorCube_indCube {n : ℕ} (x₀ : Cube n) (S : Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n => xorCube x₀ (indCube S) i ≠ x₀ i) = S := by
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, xorCube, indCube]
  by_cases hi : i ∈ S
  · rw [decide_eq_true hi]; cases x₀ i <;> simp [hi]
  · rw [decide_eq_false hi]; cases x₀ i <;> simp [hi]

lemma card_hammingBall (n k : ℕ) (x₀ : Cube n) :
    (hammingBall n k x₀).card = m_nd n k := by
  classical
  have hbij : (hammingBall n k x₀).card = Fintype.card (SubsetsLe n k) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨Finset.univ.filter (fun i : Fin n => x i ≠ x₀ i),
        (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      have hset : Finset.univ.filter (fun i : Fin n => x₁ i ≠ x₀ i) =
          Finset.univ.filter (fun i : Fin n => x₂ i ≠ x₀ i) := congrArg Subtype.val h
      funext i
      have hi : x₁ i ≠ x₀ i ↔ x₂ i ≠ x₀ i := by
        have := Finset.ext_iff.mp hset i
        simpa using this
      cases h0 : x₀ i <;> cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro S _
      refine ⟨xorCube x₀ (indCube S.1), ?_, ?_⟩
      · simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
          filter_xorCube_indCube]
        exact S.2
      · exact Subtype.ext (filter_xorCube_indCube x₀ S.1)
  rw [hbij, card_subsetsLe]

lemma m_nd_pos (n k : ℕ) : 0 < m_nd n k := by
  rw [← card_hammingBall n k (fun _ => false)]
  exact Finset.card_pos.mpr ⟨fun _ => false, by simp [hammingBall]⟩

lemma distZ_add_int (y : ℝ) (z : ℤ) : distZ (y + (z : ℝ)) = distZ y := by
  unfold distZ
  rw [round_add_intCast]
  push_cast
  ring_nf

/-- **Vanishing of `nearMinorArc` in the linear regime** (proved outright):
    whenever `16 · 4^k · m_{n,k}³ · max ((log 2 / π²) A_{n,k}) 0 < 2^n`,
    `nearMinorArc n k = ∅`. -/
theorem nearMinorArc_eq_empty_of_energy_bound {n k : ℕ}
    (hbound : 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 *
      max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 < (2 : ℝ) ^ n) :
    nearMinorArc n k = ∅ := by
  classical
  ext η
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hη
  have hη_minor : η ∈ minorArc n k := hη.1
  have hη_cube : η ∈ torusCube n k := hη_minor.1
  have hη_not_maj : η ∉ majorArc n k := hη_minor.2
  have hE_lt : torusEnergy η < (Real.log 2 / Real.pi ^ 2) * A_nd n k := by
    by_contra hge
    push Not at hge
    exact hη.2 ⟨hη_minor, hge⟩
  set E : ℝ := torusEnergy η with hE_def
  have hE_nn : 0 ≤ E := torusEnergy_nonneg η
  have hE_bound : 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 * E < (2 : ℝ) ^ n := by
    have hE_le : E ≤ max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 :=
      hE_lt.le.trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hE_le (by positivity)).trans_lt hbound
  -- Step 1: Markov bound on Bad = {x | distZ(ψ_η(x)) ≥ δ}
  have hm_pos : (0 : ℝ) < (m_nd n k : ℝ) := Nat.cast_pos.mpr (m_nd_pos n k)
  set δ : ℝ := 1 / (4 * (2 : ℝ) ^ k * (m_nd n k : ℝ)) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  let Bad : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => δ ≤ distZ (torusPhase η x))
  have hBad_card : (Bad.card : ℝ) ≤ 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 2 * E := by
    have hmarkov : (Bad.card : ℝ) * δ ^ 2 ≤ E := by
      calc (Bad.card : ℝ) * δ ^ 2
          = ∑ _x ∈ Bad, δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Bad, (distZ (torusPhase η x)) ^ 2 := by
            apply Finset.sum_le_sum
            intro x hx
            exact pow_le_pow_left₀ hδ_pos.le (Finset.mem_filter.mp hx).2 2
        _ ≤ ∑ x : Cube n, (distZ (torusPhase η x)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        _ = E := rfl
    have hδ2_eq : (16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 2) * δ ^ 2 = 1 := by
      dsimp [δ]
      have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]
      field_simp [hm_pos.ne']
      ring
    calc (Bad.card : ℝ)
        = (Bad.card : ℝ) * δ ^ 2 * (16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 2) := by
          rw [mul_assoc, mul_comm (δ ^ 2), hδ2_eq, mul_one]
      _ ≤ E * (16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hmarkov (by positivity)
      _ = 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 2 * E := by ring
  -- Step 2: Double-counting gives a clean Hamming ball B(x₀, k) disjoint from Bad
  have hsum_balls : ∑ x₀ : Cube n, ((hammingBall n k x₀ ∩ Bad).card : ℝ) =
      (m_nd n k : ℝ) * (Bad.card : ℝ) := by
    have h1 : ∀ x₀ : Cube n, ((hammingBall n k x₀ ∩ Bad).card : ℝ) =
        ∑ y ∈ Bad, if y ∈ hammingBall n k x₀ then (1 : ℝ) else 0 := by
      intro x₀
      rw [Finset.sum_boole, Nat.cast_inj]
      congr 1; ext y; simp [Finset.mem_inter, and_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ y ∈ Bad, (∑ x₀ : Cube n, if y ∈ hammingBall n k x₀ then (1 : ℝ) else 0) =
        (m_nd n k : ℝ) := by
      intro y _
      simp_rw [mem_hammingBall_comm _ y]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, card_hammingBall]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hclean_ex : ∃ x₀ : Cube n, Disjoint (hammingBall n k x₀) Bad := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ x₀ : Cube n, (1 : ℝ) ≤ ((hammingBall n k x₀ ∩ Bad).card : ℝ) := by
      intro x₀
      have hne : (hammingBall n k x₀ ∩ Bad).Nonempty :=
        Finset.not_disjoint_iff_nonempty_inter.mp (hall x₀)
      exact_mod_cast Finset.card_pos.mpr hne
    have hsum_ge : (2 : ℝ) ^ n ≤ ∑ x₀ : Cube n, ((hammingBall n k x₀ ∩ Bad).card : ℝ) := by
      calc (2 : ℝ) ^ n
          = (Fintype.card (Cube n) : ℝ) := by
            simp [Cube, Fintype.card_pi, Fintype.card_bool]
        _ = ∑ _x₀ : Cube n, (1 : ℝ) := by simp [Finset.sum_const]
        _ ≤ ∑ x₀ : Cube n, ((hammingBall n k x₀ ∩ Bad).card : ℝ) :=
            Finset.sum_le_sum (fun x₀ _ => hge1 x₀)
    have hsum_lt : ∑ x₀ : Cube n, ((hammingBall n k x₀ ∩ Bad).card : ℝ) < (2 : ℝ) ^ n := by
      rw [hsum_balls]
      calc (m_nd n k : ℝ) * (Bad.card : ℝ)
          ≤ (m_nd n k : ℝ) * (16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 2 * E) :=
            mul_le_mul_of_nonneg_left hBad_card hm_pos.le
        _ = 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 * E := by ring
        _ < (2 : ℝ) ^ n := hE_bound
    linarith
  obtain ⟨x₀, hx₀_disj⟩ := hclean_ex
  -- Step 3: Interpolate m(x) = round(ψ_η(x)) on B(x₀, k) by an integer polynomial m' of degree ≤ k
  let m : Cube n → ℤ := fun x => round (torusPhase η x)
  let a' : SubsetsLe n k → ℤ := fun S => mobiusCoeff (fun y => m (xorCube x₀ y)) S.1
  let m' : Cube n → ℤ := fun x => polyEval a' (xorCube x₀ x)
  let q : Cube n → ℝ := fun x => torusPhase η x - (m' x : ℝ)
  let b : SubsetsLe n k → ℝ := fun S => shiftCoeffs x₀ η S - (a' S : ℝ)
  have hq_poly : ∀ y : Cube n, q (xorCube x₀ y) = polyEval b y := by
    intro y
    have h1 : torusPhase η (xorCube x₀ y) = polyEval (shiftCoeffs x₀ η) y := by
      rw [← polyEval_real_eq_torusPhase, polyEval_xorCube]
    have h2 : (m' (xorCube x₀ y) : ℝ) = polyEval (fun S => (a' S : ℝ)) y := by
      dsimp [m']
      rw [xorCube_involutive]
      unfold polyEval
      push_cast
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp
    dsimp [q]
    rw [h1, h2]
    unfold polyEval
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    dsimp [b]
    split_ifs <;> ring
  -- Bound |b S| ≤ 1 / (4 * m_{n,k}) using cleanliness of B(x₀, k)
  have hb_bound : ∀ S : SubsetsLe n k, |b S| ≤ 1 / (4 * (m_nd n k : ℝ)) := by
    intro S
    have hrec : b S = mobiusCoeff (fun y => q (xorCube x₀ y)) S.1 := by
      rw [← mobiusCoeff_polyEval b S]
      unfold mobiusCoeff
      apply Finset.sum_congr rfl
      intro T _
      dsimp only; rw [hq_poly]
    rw [hrec]
    unfold mobiusCoeff
    have hterm : ∀ T ∈ S.1.powerset,
        |(-1 : ℝ) ^ (S.1.card - T.card) * q (xorCube x₀ (indCube T))| ≤ δ := by
      intro T hT
      have hTcard : T.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans S.2
      have hm'_eq : m' (xorCube x₀ (indCube T)) = m (xorCube x₀ (indCube T)) := by
        dsimp [m', a']
        rw [xorCube_involutive]
        exact polyEval_mobiusCoeff_eq (fun y => m (xorCube x₀ y)) T hTcard
      have hmem : xorCube x₀ (indCube T) ∈ hammingBall n k x₀ := by
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
          filter_xorCube_indCube]
        exact hTcard
      have hnotBad : xorCube x₀ (indCube T) ∉ Bad :=
        Finset.disjoint_left.mp hx₀_disj hmem
      have hlt : distZ (torusPhase η (xorCube x₀ (indCube T))) < δ := by
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotBad
        exact hnotBad
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      dsimp [q]
      rw [hm'_eq]
      exact hlt.le
    calc |∑ T ∈ S.1.powerset, (-1 : ℝ) ^ (S.1.card - T.card) * q (xorCube x₀ (indCube T))|
        ≤ ∑ T ∈ S.1.powerset, |(-1 : ℝ) ^ (S.1.card - T.card) * q (xorCube x₀ (indCube T))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S.1.powerset, δ := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ S.1.card * δ := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ k * δ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) S.2) hδ_pos.le
      _ = 1 / (4 * (m_nd n k : ℝ)) := by
          dsimp [δ]; field_simp [hm_pos.ne']
  -- Step 4: Therefore |q x| ≤ 1/4 for ALL x ∈ Cube n!
  have hq_quarter : ∀ x : Cube n, |q x| ≤ 1 / 4 := by
    intro x
    have hxq : q x = polyEval b (xorCube x₀ x) := by
      have := hq_poly (xorCube x₀ x)
      rwa [xorCube_involutive] at this
    rw [hxq]
    unfold polyEval
    calc |∑ S : SubsetsLe n k, if ∀ i ∈ S.1, xorCube x₀ x i = true then b S else 0|
        ≤ ∑ S : SubsetsLe n k, |if ∀ i ∈ S.1, xorCube x₀ x i = true then b S else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : SubsetsLe n k, (1 / (4 * (m_nd n k : ℝ))) := by
          apply Finset.sum_le_sum
          intro S _
          split_ifs
          · exact hb_bound S
          · rw [abs_zero]; positivity
      _ = (m_nd n k : ℝ) * (1 / (4 * (m_nd n k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_subsetsLe]
      _ = 1 / 4 := by field_simp [hm_pos.ne']
  -- Step 5: distZ(ψ_η(x)) = |q x| for every x, so ∑ q(x)² = E
  have hsum_q_sq : ∑ x : Cube n, (q x) ^ 2 = E := by
    dsimp [E, torusEnergy]
    apply Finset.sum_congr rfl
    intro x _
    have hdist : distZ (torusPhase η x) = |q x| := by
      have hsplit : torusPhase η x = q x + (m' x : ℝ) := by dsimp [q]; ring
      rw [hsplit, distZ_add_int, distZ_eq_abs_of_abs_le_half ((hq_quarter x).trans (by norm_num))]
    rw [hdist, sq_abs]
  -- Step 6: Split on whether m' = 0 or m' ≠ 0
  let c' : SubsetsLe n k → ℤ := shiftCoeffs x₀ a'
  have hm'_eq_poly : ∀ x : Cube n, m' x = polyEval c' x := fun x => polyEval_xorCube x₀ a' x
  by_cases hc'_zero : ∀ S : SubsetsLe n k, c' S = 0
  · -- Case 6a: m' = 0, so |ψ_η(x)| = |q x| ≤ 1/4 ≤ 1/2 for all x, hence η ∈ majorArc
    apply hη_not_maj
    refine ⟨hη_cube, fun x => ?_⟩
    have hmx : m' x = 0 := by
      rw [hm'_eq_poly x]
      unfold polyEval
      apply Finset.sum_eq_zero
      intro S _; simp [hc'_zero S]
    have hqx : torusPhase η x = q x := by dsimp [q]; rw [hmx]; simp
    rw [hqx]
    exact (hq_quarter x).trans (by norm_num)
  · -- Case 6b: ∃ S₀ with c' S₀ ≠ 0, so d S₀ = η S₀ - c' S₀ has |d S₀| ≥ 1/2
    push Not at hc'_zero
    obtain ⟨S₀, hS₀_ne⟩ := hc'_zero
    let d : SubsetsLe n k → ℝ := fun S => η S - (c' S : ℝ)
    have hq_eq_d : ∀ x : Cube n, q x = torusPhase d x := by
      intro x
      dsimp [q]
      rw [hm'_eq_poly x, ← polyEval_real_eq_torusPhase η x, ← polyEval_real_eq_torusPhase d x]
      unfold polyEval
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro S _
      dsimp [d]
      split_ifs <;> simp
    have hη_S₀ : |η S₀| ≤ 1 / 2 := by
      have hmem := hη_cube S₀ (Set.mem_univ S₀)
      rw [abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hc'_ge1 : (1 : ℝ) ≤ |(c' S₀ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |c' S₀| := Int.one_le_abs hS₀_ne
      exact_mod_cast h1
    have hd_ge_half : (1 / 2 : ℝ) ≤ |d S₀| := by
      have htri : |(c' S₀ : ℝ)| ≤ |η S₀| + |d S₀| := by
        have : (c' S₀ : ℝ) = η S₀ - d S₀ := by dsimp [d]; ring
        rw [this]
        exact abs_sub _ _
      linarith
    have hparseval := sq_le_four_pow_mul_m_nd_mul_sum_sq d S₀
    have hsum_d : ∑ x : Cube n, (torusPhase d x) ^ 2 = E := by
      rw [← hsum_q_sq]
      apply Finset.sum_congr rfl
      intro x _; rw [hq_eq_d x]
    rw [hsum_d] at hparseval
    have hsq_ge : (1 / 4 : ℝ) ≤ (d S₀) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have h2n_le : (2 : ℝ) ^ n ≤ 4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) * E := by
      have hmul := mul_le_mul_of_nonneg_left (hsq_ge.trans hparseval)
        (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ n)
      have hcancel : (4 * (2 : ℝ) ^ n) * ((4 : ℝ) ^ k * (m_nd n k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * E) =
          4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) * E := by
        have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
          rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              add_neg_cancel, zpow_zero]
        calc (4 * (2 : ℝ) ^ n) * ((4 : ℝ) ^ k * (m_nd n k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * E)
            = 4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) * E := by ring
          _ = 4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) * E := by rw [h2, mul_one]
      rw [hcancel] at hmul
      linarith
    have hm_ge1 : (1 : ℝ) ≤ (m_nd n k : ℝ) := by exact_mod_cast m_nd_pos n k
    have hm_le_cube : (m_nd n k : ℝ) ≤ (m_nd n k : ℝ) ^ 3 := by nlinarith
    have hle : 4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) * E ≤
        16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 * E := by
      have h1 : 4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ≤ 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 := by
        have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 hE_nn
    linarith

/-! ## Section 4: Binomial Bound and Unconditional Profile Lower Bounds -/

/-- Elementary binomial-tail bound: for `1 ≤ k ≤ n`, `m_{n, k} ≤ (e · n / k)^k`. -/
lemma m_nd_le_exp_ratio_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (m_nd n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hr_pos : (0 : ℝ) < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
  have hr_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
  have h1 : ((k : ℝ) / (n : ℝ)) ^ k * (m_nd n k : ℝ) ≤ ((k : ℝ) / (n : ℝ) + 1) ^ n := by
    unfold m_nd
    rw [Nat.cast_sum, Finset.mul_sum]
    calc ∑ j ∈ Finset.range (k + 1), ((k : ℝ) / (n : ℝ)) ^ k * (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), ((k : ℝ) / (n : ℝ)) ^ j * (Nat.choose n j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_pos.le hr_le1 hjk)
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ)) ^ j * (Nat.choose n j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_mono (Nat.succ_le_succ hkn)
          · intro _ _ _; positivity
      _ = ((k : ℝ) / (n : ℝ) + 1) ^ n := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro j _
          rw [one_pow, mul_one]
  have h2 : ((k : ℝ) / (n : ℝ) + 1) ^ n ≤ Real.exp (k : ℝ) := by
    have hstep : (k : ℝ) / (n : ℝ) + 1 ≤ Real.exp ((k : ℝ) / (n : ℝ)) :=
      Real.add_one_le_exp ((k : ℝ) / (n : ℝ))
    calc ((k : ℝ) / (n : ℝ) + 1) ^ n
        ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * ((k : ℝ) / (n : ℝ))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (k : ℝ) := by congr 1; field_simp [hn_pos.ne']
  have h3 := h1.trans h2
  have hpow_eq : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (n : ℝ)) ^ k =
      Real.exp (k : ℝ) := by
    rw [← mul_pow]
    have hcancel : Real.exp 1 * (n : ℝ) / (k : ℝ) * ((k : ℝ) / (n : ℝ)) = Real.exp 1 := by
      field_simp [hk_pos.ne', hn_pos.ne']
    rw [hcancel, ← Real.exp_natCast_mul, mul_one]
  have hmul_le : ((k : ℝ) / (n : ℝ)) ^ k * (m_nd n k : ℝ) ≤
      ((k : ℝ) / (n : ℝ)) ^ k * (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [mul_comm (((k : ℝ) / (n : ℝ)) ^ k) ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k), hpow_eq]
    exact h3
  exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- Any sequence with `d(n) + 1 ≤ n / 32` eventually is a subthreshold profile sequence. -/
theorem isSubthresholdProfileSeq_of_linear_frac {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 32) :
    IsSubthresholdProfileSeq d := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hd, Filter.eventually_ge_atTop 64] with n hdn hn
    omega
  · refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hd, Filter.eventually_ge_atTop 64] with n hdn hn
    have h1 : ((d n + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 32 := by
      have : (d n + 1 : ℕ) * 32 ≤ n := by omega
      have : ((d n + 1 : ℕ) : ℝ) * 32 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    linarith
  · have hupper : Tendsto (fun n : ℕ => (4 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hd, Filter.eventually_ge_atTop 64] with n hdn hn
      have h2lt : 2 * (d n + 1) < n := by omega
      have hΔ : 0 < A_nd n (d n + 1) - A_nd n (d n) := by
        have := deltaA_ge_half_n h2lt
        have hnR : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact div_nonneg (Nat.cast_nonneg _) hΔ.le
    · filter_upwards [hd, Filter.eventually_ge_atTop 64] with n hdn hn
      have hle : 2 * d n + 2 ≤ n := by omega
      have hgap : (d n : ℝ) + 1 < (n : ℝ) / 2 := by
        have : 2 * (d n + 1) < n := by omega
        have : (2 * (d n + 1) : ℝ) < (n : ℝ) := by exact_mod_cast this
        linarith
      have hr := near_ratio_le hle hgap
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdn_le : (d n : ℝ) + 1 ≤ (n : ℝ) / 32 := by
        have : (d n + 1) * 32 ≤ n := by omega
        have : ((d n + 1 : ℕ) : ℝ) * 32 ≤ (n : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - 2 * (d n : ℝ) - 1 := by linarith
      have h2 : (n : ℝ) / 4 ≤ (n : ℝ) / 2 - ((d n : ℝ) + 1) := by linarith
      have hden : (n : ℝ) ^ 2 / 8 ≤
          ((n : ℝ) - 2 * (d n : ℝ) - 1) * ((n : ℝ) / 2 - ((d n : ℝ) + 1)) := by
        nlinarith
      calc (m_nd n (d n) : ℝ) / (A_nd n (d n + 1) - A_nd n (d n))
          ≤ ((d n : ℝ) + 1) / (((n : ℝ) - 2 * (d n : ℝ) - 1) * ((n : ℝ) / 2 - ((d n : ℝ) + 1))) := hr
        _ ≤ ((n : ℝ) / 32) / ((n : ℝ) ^ 2 / 8) := by
            apply div_le_div₀ (by positivity) hdn_le (by positivity) hden
        _ = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
        _ ≤ 4 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith

/-- **Unconditional Chow Collision Bound for `d(n) + 1 ≤ n / 32`** (constant linear fraction!). -/
theorem collisionProb_le_two_mul_rpow_of_linear_frac {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 32) :
    ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) /
        ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        2 * (2 : ℝ) ^ (-A_nd n (d n + 1)) := by
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      16 * (4 : ℝ) ^ (d n + 1) * (m_nd n (d n + 1) : ℝ) ^ 3 *
        max ((Real.log 2 / Real.pi ^ 2) * A_nd n (d n + 1)) 0 < (2 : ℝ) ^ n := by
    filter_upwards [hd, Filter.eventually_ge_atTop 200] with n hdn hn200
    set k : ℕ := d n + 1
    have hk1 : 1 ≤ k := Nat.succ_pos (d n)
    have hkn : k ≤ n := by omega
    have hk32 : (k : ℝ) ≤ (n : ℝ) / 32 := by
      have : k * 32 ≤ n := by omega
      have : (k : ℝ) * 32 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hA_le : max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 ≤ (n : ℝ) * (m_nd n k : ℝ) := by
      have hA_crude : A_nd n k ≤ (n : ℝ) * (m_nd n k : ℝ) := by
        unfold A_nd m_nd
        rw [Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        have : (n : ℝ) / 2 - (j : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      have hconst_le : Real.log 2 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        linarith
      rcases le_or_gt 0 (A_nd n k) with hAnn | hAneg
      · exact max_le ((mul_le_mul_of_nonneg_right hconst_le hAnn).trans (by linarith)) (by positivity)
      · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hAneg.le).trans (by positivity))
          (by positivity)
    have hm_le := m_nd_le_exp_ratio_pow hk1 hkn
    have hstep1 : 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 *
        max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 ≤
        16 * (n : ℝ) * (4 : ℝ) ^ k * ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 4 := by
      calc 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 *
            max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0
          ≤ 16 * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 3 * ((n : ℝ) * (m_nd n k : ℝ)) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ = 16 * (n : ℝ) * (4 : ℝ) ^ k * (m_nd n k : ℝ) ^ 4 := by ring
        _ ≤ 16 * (n : ℝ) * (4 : ℝ) ^ k * ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 4 := by
            gcongr
    have hkt_le : (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
        (n : ℝ) * ((1 + 5 * Real.log 2) / 32) := by
      set t : ℝ := (k : ℝ) / (n : ℝ)
      have ht_pos : 0 < t := div_pos hk_pos hn_pos
      have ht_le : t ≤ 1 / 32 := (div_le_iff₀ hn_pos).mpr (by linarith)
      have harg : Real.exp 1 * (n : ℝ) / (k : ℝ) = Real.exp 1 / t := by
        dsimp [t]; field_simp [hk_pos.ne', hn_pos.ne']
      have h1 : t * Real.log (Real.exp 1 / t) ≤ (1 / 32) * Real.log (Real.exp 1 * 32) := by
        have hsplit : Real.log (Real.exp 1 / t) =
            Real.log (Real.exp 1 * 32) + Real.log (1 / (32 * t)) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [ht_pos.ne']
        have hlog_le : Real.log (1 / (32 * t)) ≤ 1 / (32 * t) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hlog32e : 1 ≤ Real.log (Real.exp 1 * 32) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)]
        rw [hsplit]
        have hmul := mul_le_mul_of_nonneg_left hlog_le ht_pos.le
        have hcancel : t * (1 / (32 * t) - 1) = 1 / 32 - t := by field_simp [ht_pos.ne']
        rw [hcancel] at hmul
        nlinarith
      have hlog32e_eq : Real.log (Real.exp 1 * 32) = 1 + 5 * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
            show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        ring
      rw [hlog32e_eq] at h1
      have hmuln := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have hlhs : (n : ℝ) * (t * Real.log (Real.exp 1 / t)) =
          (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ)) := by
        rw [← harg]; dsimp [t]; field_simp [hn_pos.ne']
      rw [hlhs] at hmuln
      linarith
    have hlog_lt : Real.log (16 * (n : ℝ) * (4 : ℝ) ^ k *
        ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 4) < (n : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
      have hlog16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      have hlogn : Real.log (n : ℝ) ≤ 4 + (n : ℝ) / 40 := by
        have h1 : Real.log ((n : ℝ) / 40) ≤ (n : ℝ) / 40 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : Real.log (n : ℝ) = Real.log 40 + Real.log ((n : ℝ) / 40) := by
          rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
        have h40 : Real.log 40 ≤ 5 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h5 : (40 : ℝ) ≤ (2.7 : ℝ) ^ (5 : ℕ) := by norm_num
          calc (40 : ℝ) ≤ (2.7 : ℝ) ^ (5 : ℕ) := h5
            _ ≤ (Real.exp 1) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) he 5
            _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
        linarith
      have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
      rw [hlog16, hlog4]
      push_cast
      nlinarith
    have hpow_lt : 16 * (n : ℝ) * (4 : ℝ) ^ k *
        ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 4 < (2 : ℝ) ^ n := by
      have hpos : 0 < 16 * (n : ℝ) * (4 : ℝ) ^ k *
          ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 4 := by positivity
      rw [← Real.exp_log hpos]
      calc Real.exp (Real.log (16 * (n : ℝ) * (4 : ℝ) ^ k *
              ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 4))
          < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlog_lt
        _ = (2 : ℝ) ^ n := by
            rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact hstep1.trans_lt hpow_lt
  filter_upwards [hbound_ev] with n hbd
  rw [collisionProb_eq_majorArc_add_minorArc, minorArc_integral_eq_far_add_near,
      nearMinorArc_eq_empty_of_energy_bound hbd, MeasureTheory.setIntegral_empty, add_zero]
  have hmaj := majorArc_integral_le n (d n + 1)
  have hfar := farMinorArc_integral_le n (d n + 1)
  linarith

/-- Factored profile lower bound: any subthreshold profile sequence satisfying the
    `2 · 2^{-A_{n, d(n)+1}}` collision bound satisfies the full approximation-profile lower bound. -/
theorem thm_approximationProfile_lower_of_collisionProb {d : ℕ → ℕ}
    (hsub : IsSubthresholdProfileSeq d)
    (hcol : ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) /
        ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        2 * (2 : ℝ) ^ (-A_nd n (d n + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := by
  have hΔ_atTop : Tendsto (fun n : ℕ => A_nd n (d n + 1) - A_nd n (d n)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hsub.1] with n hn
    have := deltaA_ge_half_n hn
    linarith
  have hexp_d : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      1 + expectedRivals n (d n + 1) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
    intro δ hδ
    have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ δ * (A_nd n (d n + 1) - A_nd n (d n)) :=
      (hΔ_atTop.const_mul_atTop hδ).eventually (Filter.eventually_ge_atTop 1)
    filter_upwards [hcol, hge1] with n hcn h1
    rw [collisionProb_eq_expectedRivals] at hcn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hmul := (div_le_iff₀ hpos).mp hcn
    calc 1 + expectedRivals n (d n + 1)
        ≤ 2 * (2 : ℝ) ^ (-A_nd n (d n + 1)) * (2 : ℝ) ^ (2 ^ n) := hmul
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-A_nd n (d n + 1)) * (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) := by
          rw [Real.rpow_one, Real.rpow_natCast]
      _ = (2 : ℝ) ^ (1 + -A_nd n (d n + 1) + ((2 ^ n : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith
  set η : ℝ := ε / 4 with hη_def
  have hη : 0 < η := by positivity
  have h1a := typicalClass_lower_bound hsub hη
  have hmarkov_zero : Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ (-(η * (A_nd n (d n + 1) - A_nd n (d n))))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => -(η * (A_nd n (d n + 1) - A_nd n (d n)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hΔ_atTop.const_mul_atTop hη)
    have h2 : Tendsto (fun x : ℝ => Real.exp (x * Real.log 2)) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (Real.log_pos (by norm_num)))
    refine (h2.comp h1).congr (fun n => ?_)
    dsimp [Function.comp]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hmarkov_1 : Tendsto (fun n : ℕ =>
      1 - (2 : ℝ) ^ (-(η * (A_nd n (d n + 1) - A_nd n (d n))))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmarkov_zero
  have hsum_t : Tendsto (fun n : ℕ =>
      uniformBoolProb n (fun f => (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) -
          η * (A_nd n (d n + 1) - A_nd n (d n))) ≤ ((chowClass (d n) f).card : ℝ)) +
      (1 - (2 : ℝ) ^ (-(η * (A_nd n (d n + 1) - A_nd n (d n))))) - 1) atTop (nhds 1) := by
    have h := (h1a.add hmarkov_1).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_t tendsto_const_nhds ?_ ?_
  · filter_upwards [hexp_d η hη, hsub.1] with n hexp_n h2lt
    let ΔA := A_nd n (d n + 1) - A_nd n (d n)
    let T := (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + 2 * η * ΔA)
    have hT_pos : 0 < T := by positivity
    have h1r_pos : 0 < 1 + expectedRivals n (d n + 1) := by
      have : 0 ≤ expectedRivals n (d n + 1) := by unfold expectedRivals; positivity
      linarith
    have hT'_pos : 0 < T / (1 + expectedRivals n (d n + 1)) := div_pos hT_pos h1r_pos
    have hM_raw := prob_condNextClassAvg_gt_le (n := n) (d := d n)
      (M := T / (1 + expectedRivals n (d n + 1))) hT'_pos
    have hM : uniformBoolProb n (fun f => T < condNextClassAvg (d n) f) ≤
        (1 + expectedRivals n (d n + 1)) / T := by
      have heq_pred : (fun f : BoolFun n => T / (1 + expectedRivals n (d n + 1)) *
          (1 + expectedRivals n (d n + 1)) < condNextClassAvg (d n) f) =
          (fun f : BoolFun n => T < condNextClassAvg (d n) f) := by
        funext f; rw [div_mul_cancel₀ _ h1r_pos.ne']
      rw [heq_pred, one_div_div] at hM_raw
      exact hM_raw
    have hM_le : uniformBoolProb n (fun f => T < condNextClassAvg (d n) f) ≤
        (2 : ℝ) ^ (-(η * ΔA)) := by
      calc uniformBoolProb n (fun f => T < condNextClassAvg (d n) f)
          ≤ (1 + expectedRivals n (d n + 1)) / T := hM
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + η * ΔA) / T :=
            div_le_div_of_nonneg_right hexp_n hT_pos.le
        _ = (2 : ℝ) ^ (-(η * ΔA)) := by
            dsimp [T]; rw [← Real.rpow_sub (by positivity)]; congr 1; ring
    let A := Finset.univ.filter (fun f : BoolFun n =>
      (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * ΔA) ≤ ((chowClass (d n) f).card : ℝ))
    let B := Finset.univ.filter (fun f : BoolFun n => condNextClassAvg (d n) f ≤ T)
    let C := Finset.univ.filter (fun f : BoolFun n =>
      (1 - ε) * ΔA ≤ Real.logb 2 (approximationProfile (d n) f : ℝ))
    have hsub_C : A ∩ B ⊆ C := by
      intro f hf
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at hf ⊢
      have hcard_pos : (0 : ℝ) < ((chowClass (d n) f).card : ℝ) :=
        Nat.cast_pos.mpr (chowClass_card_pos (d n) f)
      have hcs := approximationProfile_ge_inv_condCollisionProb (d n) f
      have hccp_eq : condCollisionProb (d n) f =
          condNextClassAvg (d n) f / ((chowClass (d n) f).card : ℝ) := by
        unfold condCollisionProb condNextClassAvg; rw [div_div, sq]
      have hccp_pos : 0 < condCollisionProb (d n) f := by
        rw [hccp_eq]
        have hnum : (0 : ℝ) < condNextClassAvg (d n) f := by
          unfold condNextClassAvg
          have hsum_pos : (0 : ℝ) < ∑ g ∈ chowClass (d n) f, ((chowClass (d n + 1) g).card : ℝ) :=
            Finset.sum_pos (fun g _ => Nat.cast_pos.mpr (chowClass_card_pos (d n + 1) g))
              ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
          exact div_pos hsum_pos hcard_pos
        exact div_pos hnum hcard_pos
      have hccp_le : condCollisionProb (d n) f ≤ (2 : ℝ) ^ (-((1 - ε) * ΔA)) := by
        rw [hccp_eq]
        calc condNextClassAvg (d n) f / ((chowClass (d n) f).card : ℝ)
            ≤ T / (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * ΔA) :=
              div_le_div₀ hT_pos.le hf.2 (by positivity) hf.1
          _ = (2 : ℝ) ^ (-((1 - 3 * η) * ΔA)) := by
              dsimp [T]; rw [← Real.rpow_sub (by positivity)]; congr 1; dsimp [ΔA]; ring
          _ ≤ (2 : ℝ) ^ (-((1 - ε) * ΔA)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hΔ_nn : 0 ≤ ΔA := by
                have := deltaA_ge_half_n h2lt
                linarith [Nat.cast_nonneg (α := ℝ) n]
              dsimp [η]; nlinarith
      have hN_ge : (2 : ℝ) ^ ((1 - ε) * ΔA) ≤ (approximationProfile (d n) f : ℝ) := by
        calc (2 : ℝ) ^ ((1 - ε) * ΔA) = ((2 : ℝ) ^ (-((1 - ε) * ΔA)))⁻¹ := by
              rw [Real.rpow_neg (by positivity), inv_inv]
          _ ≤ (condCollisionProb (d n) f)⁻¹ := inv_anti₀ hccp_pos hccp_le
          _ ≤ (approximationProfile (d n) f : ℝ) := hcs
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN_ge
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    have hunion : (A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ) ≤ ((A ∩ B).card : ℝ) := by
      have h1 := Finset.card_union_add_card_inter A B
      have h2 : (A ∪ B).card ≤ Fintype.card (BoolFun n) := Finset.card_le_univ _
      have h1R : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast h1
      have h2R : ((A ∪ B).card : ℝ) ≤ (Fintype.card (BoolFun n) : ℝ) := by exact_mod_cast h2
      linarith
    have hB_comp : uniformBoolProb n (fun f => condNextClassAvg (d n) f ≤ T) =
        1 - uniformBoolProb n (fun f => T < condNextClassAvg (d n) f) := by
      unfold uniformBoolProb
      have hpart : (Finset.univ.filter (fun f : BoolFun n => condNextClassAvg (d n) f ≤ T)).card +
          (Finset.univ.filter (fun f : BoolFun n => T < condNextClassAvg (d n) f)).card =
          Fintype.card (BoolFun n) := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun f : BoolFun n => condNextClassAvg (d n) f ≤ T))
            (Finset.univ.filter (fun f : BoolFun n => T < condNextClassAvg (d n) f)) := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
        rw [← Finset.card_union_of_disjoint hdisj]
        have huniv : (Finset.univ.filter (fun f : BoolFun n => condNextClassAvg (d n) f ≤ T)) ∪
            (Finset.univ.filter (fun f : BoolFun n => T < condNextClassAvg (d n) f)) = Finset.univ := by
          ext f; simp [le_or_gt]
        rw [huniv, Finset.card_univ]
      have hpartR : ((Finset.univ.filter (fun f : BoolFun n => condNextClassAvg (d n) f ≤ T)).card : ℝ) +
          ((Finset.univ.filter (fun f : BoolFun n => T < condNextClassAvg (d n) f)).card : ℝ) =
          (Fintype.card (BoolFun n) : ℝ) := by exact_mod_cast hpart
      field_simp [hcard_pos.ne']
      linarith
    have hC_ge : ((A ∩ B).card : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_C
    have hdiv : ((A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ)) /
        (Fintype.card (BoolFun n) : ℝ) ≤ (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) :=
      div_le_div_of_nonneg_right (hunion.trans hC_ge) hcard_pos.le
    have hlhs_eq : ((A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ)) /
        (Fintype.card (BoolFun n) : ℝ) =
        uniformBoolProb n (fun f => (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * ΔA) ≤
          ((chowClass (d n) f).card : ℝ)) +
        uniformBoolProb n (fun f => condNextClassAvg (d n) f ≤ T) - 1 := by
      unfold uniformBoolProb; dsimp only [A, B]; field_simp [hcard_pos.ne']
    rw [hlhs_eq, hB_comp] at hdiv
    change uniformBoolProb n (fun f => (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * ΔA) ≤
          ((chowClass (d n) f).card : ℝ)) + (1 - (2 : ℝ) ^ (-(η * ΔA))) - 1 ≤
        (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
    linarith
  · filter_upwards with n
    unfold uniformBoolProb
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- **Unconditional Approximation-Profile Lower Bound in the Constant-Fraction Linear Regime**
    (zero external hypotheses): for every sequence `d` with `d(n) + 1 ≤ n / 32` eventually
    and every `ε > 0`, w.h.p. `log₂ N_{d(n)}(f) ≥ (1 - ε) · (A_{n, d(n)+1} - A_{n, d(n)})`. -/
theorem thm_approximationProfile_lower_unconditional_of_linear_frac {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 32)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) :=
  thm_approximationProfile_lower_of_collisionProb
    (isSubthresholdProfileSeq_of_linear_frac hd)
    (collisionProb_le_two_mul_rpow_of_linear_frac hd)
    hε

/-- **Unconditional Approximation-Profile Lower Bound for Every `IsLinearSubthresholdProfileSeq`**
    (closes the entire `n / log n ≲ d(n) = o(n)` band with zero external hypotheses!). -/
theorem thm_approximationProfile_lower_unconditional_of_linear_regime {d : ℕ → ℕ}
    (hd : IsLinearSubthresholdProfileSeq d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := by
  have hfrac : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 32 := by
    have hlt := hd.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))
    filter_upwards [hlt, Filter.eventually_ge_atTop 128] with n hlt_n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdn : (d n : ℝ) < (n : ℝ) / 64 := by
      have := (div_lt_iff₀ hn_pos).mp hlt_n
      linarith
    have hdn_nat : d n * 64 < n := by
      have : ((d n * 64 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  exact thm_approximationProfile_lower_unconditional_of_linear_frac hfrac hε

/-- **Unconditional Normalized Profile Lower Bound for Every `IsLinearSubthresholdProfileSeq`**:
    w.h.p. `log₂ N_{d(n)}(f) / C(n, d(n)+1) ≥ (1 - ε) · (n / 2)`. -/
theorem thm_normalizedProfile_lower_half_unconditional_of_linear_regime {d : ℕ → ℕ}
    (hd : IsLinearSubthresholdProfileSeq d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * ((n : ℝ) / 2) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)))
      atTop (nhds 1) := by
  have hε2 : 0 < ε / 2 := by positivity
  have hmain := thm_approximationProfile_lower_unconditional_of_linear_regime hd hε2
  have hdn_lt := hd.2.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 8)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds ?_ ?_
  · filter_upwards [hd.1.1, hdn_lt, Filter.eventually_ge_atTop (Nat.ceil (8 / ε) + 2)] with n h2lt hlt hn
    unfold uniformBoolProb
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hch_pos : (0 : ℝ) < (Nat.choose n (d n + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [le_div_iff₀ hch_pos]
      have hΔ : A_nd n (d n + 1) - A_nd n (d n) =
          ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) * (Nat.choose n (d n + 1) : ℝ) := by
        have := A_nd_succ_sub n (d n); linarith
      rw [hΔ] at hf
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 0 < n by omega)
      have hdn_bound : (d n : ℝ) < (ε / 8) * (n : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp hlt; linarith
      have h1_bound : (1 : ℝ) ≤ (ε / 8) * (n : ℝ) := by
        have hceil : 8 / ε ≤ (n : ℝ) := by
          have : Nat.ceil (8 / ε) ≤ n := by omega
          exact (Nat.le_ceil (8 / ε)).trans (by exact_mod_cast this)
        have := (div_le_iff₀ hε).mp hceil
        linarith
      have hfactor : (1 - ε) * ((n : ℝ) / 2) ≤
          (1 - ε / 2) * ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hsub_ge : (1 - ε / 2) * ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - ((d n : ℝ) + 1) := by linarith
        nlinarith [sq_nonneg ε]
      have hmul := mul_le_mul_of_nonneg_right hfactor hch_pos.le
      calc (1 - ε) * ((n : ℝ) / 2) * (Nat.choose n (d n + 1) : ℝ)
          ≤ (1 - ε / 2) * ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) * (Nat.choose n (d n + 1) : ℝ) := hmul
        _ = (1 - ε / 2) * (((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) * (Nat.choose n (d n + 1) : ℝ)) := by ring
        _ ≤ Real.logb 2 (approximationProfile (d n) f : ℝ) := hf)
  · filter_upwards with n
    unfold uniformBoolProb
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

end Anthony2026
