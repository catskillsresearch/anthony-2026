module

public import Anthony2026.LinearRegime

/-!
# Constant-Fraction Regime: Tighter Emptiness (`n / 20`), Emptiness Barrier, and Scoped Leaf

Extends `Anthony2026/LinearRegime.lean` into the constant-fraction range:

1. **Direct `L²` clean-ball averaging (`nearMinorArc_eq_empty_of_l2_bound`)**:
   Replaces the Markov/`Bad`-set step with direct `L²` averaging of the shifted Möbius
   coefficients over `x₀ ∈ Cube n` and weighted Cauchy–Schwarz, saving a full power of `m_{n,k}`:
   `nearMinorArc n k = ∅` whenever
   `4 · max ((∑_{|S| ≤ k} 2^{|S|})²) (4^k · m_{n,k}) · max ((log 2 / π²) A_{n,k}) 0 < 2^n`.
2. **Exact binary-entropy binomial bounds**:
   `m_{n,k} ≤ (n/k)^k · (n/(n-k))^{n-k}` and
   `∑_{|S| ≤ k} 2^{|S|} ≤ 2^k · (n/k)^k · (n/(n-k))^{n-k}`,
   pushing the unconditional collision and approximation-profile lower bounds from `n / 32`
   (3.125%) to `n / 20` (5%): `collisionProb_le_two_mul_rpow_of_twentieth` and
   `thm_approximationProfile_lower_unconditional_of_twentieth`.
3. **Constructive emptiness barrier (`nearMinorArc_nonempty_of_two_pow_lt`)**:
   The degree-`≤ k` projection of `1_{[k+1] ⊆ pos(x)}` (`nearMinorArcWitness n k`) lies in
   `minorArc n k` with exact energy `2^{n - 2k - 2}`, so `nearMinorArc n k ≠ ∅` whenever
   `2^{n - 2k - 2} < (log 2 / π²) A_{n,k}` (e.g. for all `k / n ≥ 1 / 5`). Thus emptiness of
   `nearMinorArc` cannot extend past `k / n ≈ 0.17`.
4. **Audited constant-fraction leaf (`ConstFracNearMinorArcHypothesis`)**:
   Scoped over `IsConstFracSubthresholdSeq` (`∃ c < 1/2`, eventually `d(n) + 1 ≤ c · n`),
   which contains `IsLinearSubthresholdProfileSeq`, is contained in `IsSubthresholdProfileSeq`,
   and excludes `nearThresholdSeq` (`not_isConstFracSubthresholdSeq_nearThresholdSeq`).
   Implies the full approximation-profile lower bound for every constant-fraction sequence
   (`thm_approximationProfile_lower_of_constFracNearMinorArc`).
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter MeasureTheory

/-! ## Section 1: Direct `L²` Clean-Ball Averaging and Tighter Emptiness -/

/-- Weighted subset sum `∑_{|S| ≤ k} 2^{|S|}`. -/
noncomputable def sumTwoPowCard (n k : ℕ) : ℝ :=
  ∑ S : SubsetsLe n k, (2 : ℝ) ^ S.1.card

lemma sumTwoPowCard_eq_sum_choose (n k : ℕ) :
    sumTwoPowCard n k = ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j * (Nat.choose n j : ℝ) := by
  classical
  unfold sumTwoPowCard
  have hsub : (∑ S : SubsetsLe n k, (2 : ℝ) ^ S.1.card) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k), (2 : ℝ) ^ S.card :=
    (Finset.sum_subtype (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k))
      (p := fun S : Finset (Fin n) => S.card ≤ k) (fun _ => by simp)
      (fun S => (2 : ℝ) ^ S.card)).symm
  rw [hsub]
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)) =
      (Finset.range (k + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, h⟩ => by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    have hconst : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), (2 : ℝ) ^ S.card =
        ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), (2 : ℝ) ^ j := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

lemma sumTwoPowCard_pos (n k : ℕ) : 0 < sumTwoPowCard n k := by
  unfold sumTwoPowCard
  refine Finset.sum_pos (fun S _ => by positivity) ⟨⟨∅, Nat.zero_le k⟩, Finset.mem_univ _⟩

/-- **Tighter vanishing of `nearMinorArc` via direct `L²` averaging** (proved outright):
    whenever `4 · max ((∑_{|S| ≤ k} 2^{|S|})²) (4^k · m_{n,k}) · max ((log 2 / π²) A_{n,k}) 0 < 2^n`,
    `nearMinorArc n k = ∅`. -/
theorem nearMinorArc_eq_empty_of_l2_bound {n k : ℕ}
    (hbound : 4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) *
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
  have hE_bound : 4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) * E < (2 : ℝ) ^ n := by
    have hE_le : E ≤ max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 :=
      hE_lt.le.trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hE_le (by positivity)).trans_lt hbound
  have hE_l2 : 4 * (sumTwoPowCard n k) ^ 2 * E < (2 : ℝ) ^ n := by
    have h1 : 4 * (sumTwoPowCard n k) ^ 2 * E ≤
        4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) * E := by
      gcongr; exact le_max_left _ _
    exact h1.trans_lt hE_bound
  have hE_parseval : 4 * (4 : ℝ) ^ k * (m_nd n k : ℝ) * E < (2 : ℝ) ^ n := by
    have h1 : 4 * ((4 : ℝ) ^ k * (m_nd n k : ℝ)) * E ≤
        4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) * E := by
      gcongr; exact le_max_right _ _
    linarith
  let m : Cube n → ℤ := fun x => round (torusPhase η x)
  let r : Cube n → ℝ := fun x => torusPhase η x - (m x : ℝ)
  have hr_sq : ∀ x : Cube n, (r x) ^ 2 = (distZ (torusPhase η x)) ^ 2 := by
    intro x; dsimp [r, m, distZ]; rw [sq_abs]
  have hsum_avg : ∑ x₀ : Cube n, ∑ S : SubsetsLe n k,
      (mobiusCoeff (fun y => r (xorCube x₀ y)) S.1) ^ 2 / (2 : ℝ) ^ S.1.card ≤
      sumTwoPowCard n k * E := by
    have hpoint : ∀ (x₀ : Cube n) (S : SubsetsLe n k),
        (mobiusCoeff (fun y => r (xorCube x₀ y)) S.1) ^ 2 / (2 : ℝ) ^ S.1.card ≤
          ∑ T ∈ S.1.powerset, (r (xorCube x₀ (indCube T))) ^ 2 := by
      intro x₀ S
      rw [div_le_iff₀ (by positivity)]
      unfold mobiusCoeff
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S.1.powerset
        (fun T => (-1 : ℝ) ^ (S.1.card - T.card))
        (fun T => r (xorCube x₀ (indCube T)))
      have h1 : (∑ T ∈ S.1.powerset, ((-1 : ℝ) ^ (S.1.card - T.card)) ^ 2) = (2 : ℝ) ^ S.1.card := by
        have hsq : ∀ T ∈ S.1.powerset, ((-1 : ℝ) ^ (S.1.card - T.card)) ^ 2 = (1 : ℝ) := by
          intro T _
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        rw [Finset.sum_congr rfl hsq, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [h1] at hcs
      linarith
    calc ∑ x₀ : Cube n, ∑ S : SubsetsLe n k,
          (mobiusCoeff (fun y => r (xorCube x₀ y)) S.1) ^ 2 / (2 : ℝ) ^ S.1.card
        ≤ ∑ x₀ : Cube n, ∑ S : SubsetsLe n k, ∑ T ∈ S.1.powerset, (r (xorCube x₀ (indCube T))) ^ 2 :=
          Finset.sum_le_sum (fun x₀ _ => Finset.sum_le_sum (fun S _ => hpoint x₀ S))
      _ = ∑ S : SubsetsLe n k, ∑ x₀ : Cube n, ∑ T ∈ S.1.powerset, (r (xorCube x₀ (indCube T))) ^ 2 :=
          Finset.sum_comm
      _ = ∑ S : SubsetsLe n k, ∑ T ∈ S.1.powerset, ∑ x₀ : Cube n, (r (xorCube x₀ (indCube T))) ^ 2 := by
          apply Finset.sum_congr rfl; intro S _; exact Finset.sum_comm
      _ = ∑ S : SubsetsLe n k, ∑ _T ∈ S.1.powerset, E := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T _
          have hbij : ∑ x₀ : Cube n, (r (xorCube x₀ (indCube T))) ^ 2 = ∑ x : Cube n, (r x) ^ 2 := by
            refine Finset.sum_bij (fun x₀ _ => xorCube x₀ (indCube T)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ _ x₂ _ h
              funext i
              have hi := congrFun h i
              unfold xorCube at hi
              cases hT : indCube T i <;> cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
            · intro x _
              refine ⟨xorCube x (indCube T), Finset.mem_univ _, ?_⟩
              funext i; unfold xorCube; cases x i <;> cases indCube T i <;> rfl
            · intro _ _; rfl
          rw [hbij]
          dsimp [E, torusEnergy]
          exact Finset.sum_congr rfl (fun x _ => hr_sq x)
      _ = sumTwoPowCard n k * E := by
          unfold sumTwoPowCard
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hx₀_ex : ∃ x₀ : Cube n,
      (2 : ℝ) ^ n * (∑ S : SubsetsLe n k,
        (mobiusCoeff (fun y => r (xorCube x₀ y)) S.1) ^ 2 / (2 : ℝ) ^ S.1.card) ≤
      sumTwoPowCard n k * E := by
    by_contra hall
    push Not at hall
    have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by
      simp [Cube, Fintype.card_pi, Fintype.card_bool]
    have hsum_gt : (Fintype.card (Cube n) : ℝ) * (sumTwoPowCard n k * E) <
        (2 : ℝ) ^ n * ∑ x₀ : Cube n, ∑ S : SubsetsLe n k,
          (mobiusCoeff (fun y => r (xorCube x₀ y)) S.1) ^ 2 / (2 : ℝ) ^ S.1.card := by
      rw [Finset.mul_sum]
      calc (Fintype.card (Cube n) : ℝ) * (sumTwoPowCard n k * E)
          = ∑ _x₀ : Cube n, (sumTwoPowCard n k * E) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ x₀ : Cube n, (2 : ℝ) ^ n * ∑ S : SubsetsLe n k,
              (mobiusCoeff (fun y => r (xorCube x₀ y)) S.1) ^ 2 / (2 : ℝ) ^ S.1.card :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x₀ _ => hall x₀)
    rw [hcard] at hsum_gt
    have hle := mul_le_mul_of_nonneg_left hsum_avg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    linarith
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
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
  have hb_eq : ∀ S : SubsetsLe n k, b S = mobiusCoeff (fun y => r (xorCube x₀ y)) S.1 := by
    intro S
    have hrec : b S = mobiusCoeff (fun y => q (xorCube x₀ y)) S.1 := by
      rw [← mobiusCoeff_polyEval b S]
      unfold mobiusCoeff
      apply Finset.sum_congr rfl
      intro T _
      dsimp only; rw [hq_poly]
    rw [hrec]
    unfold mobiusCoeff
    apply Finset.sum_congr rfl
    intro T hT
    have hTcard : T.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans S.2
    have hm'_eq : m' (xorCube x₀ (indCube T)) = m (xorCube x₀ (indCube T)) := by
      dsimp [m', a']
      rw [xorCube_involutive]
      exact polyEval_mobiusCoeff_eq (fun y => m (xorCube x₀ y)) T hTcard
    dsimp only [q, r]
    rw [hm'_eq]
  have hsum_b_sq : (∑ S : SubsetsLe n k, |b S|) ^ 2 ≤
      sumTwoPowCard n k * ∑ S : SubsetsLe n k, (b S) ^ 2 / (2 : ℝ) ^ S.1.card := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SubsetsLe n k))
      (fun S => Real.sqrt ((2 : ℝ) ^ S.1.card))
      (fun S => |b S| / Real.sqrt ((2 : ℝ) ^ S.1.card))
    have hlhs : ∑ S : SubsetsLe n k,
        Real.sqrt ((2 : ℝ) ^ S.1.card) * (|b S| / Real.sqrt ((2 : ℝ) ^ S.1.card)) =
        ∑ S : SubsetsLe n k, |b S| := by
      apply Finset.sum_congr rfl
      intro S _
      have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ S.1.card) := by positivity
      field_simp [hpos.ne']
    have hrhs1 : ∑ S : SubsetsLe n k, (Real.sqrt ((2 : ℝ) ^ S.1.card)) ^ 2 = sumTwoPowCard n k := by
      unfold sumTwoPowCard
      apply Finset.sum_congr rfl
      intro S _
      exact Real.sq_sqrt (by positivity)
    have hrhs2 : ∑ S : SubsetsLe n k, (|b S| / Real.sqrt ((2 : ℝ) ^ S.1.card)) ^ 2 =
        ∑ S : SubsetsLe n k, (b S) ^ 2 / (2 : ℝ) ^ S.1.card := by
      apply Finset.sum_congr rfl
      intro S _
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have hsum_b_lt_half : ∑ S : SubsetsLe n k, |b S| ≤ 1 / 2 := by
    have h4 : 4 * (2 : ℝ) ^ n * (∑ S : SubsetsLe n k, |b S|) ^ 2 < (2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ n * (∑ S : SubsetsLe n k, (b S) ^ 2 / (2 : ℝ) ^ S.1.card) ≤
          sumTwoPowCard n k * E := by
        simpa only [hb_eq] using hx₀
      calc 4 * (2 : ℝ) ^ n * (∑ S : SubsetsLe n k, |b S|) ^ 2
          ≤ 4 * (2 : ℝ) ^ n * (sumTwoPowCard n k *
              ∑ S : SubsetsLe n k, (b S) ^ 2 / (2 : ℝ) ^ S.1.card) :=
            mul_le_mul_of_nonneg_left hsum_b_sq (by positivity)
        _ = 4 * sumTwoPowCard n k *
              ((2 : ℝ) ^ n * ∑ S : SubsetsLe n k, (b S) ^ 2 / (2 : ℝ) ^ S.1.card) := by ring
        _ ≤ 4 * sumTwoPowCard n k * (sumTwoPowCard n k * E) :=
            mul_le_mul_of_nonneg_left h1 (by have := sumTwoPowCard_pos n k; positivity)
        _ = 4 * (sumTwoPowCard n k) ^ 2 * E := by ring
        _ < (2 : ℝ) ^ n := hE_l2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq_lt : (∑ S : SubsetsLe n k, |b S|) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
    have hnn : 0 ≤ ∑ S : SubsetsLe n k, |b S| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith
  have hq_half : ∀ x : Cube n, |q x| ≤ 1 / 2 := by
    intro x
    have hxq : q x = polyEval b (xorCube x₀ x) := by
      have := hq_poly (xorCube x₀ x)
      rwa [xorCube_involutive] at this
    rw [hxq]
    unfold polyEval
    calc |∑ S : SubsetsLe n k, if ∀ i ∈ S.1, xorCube x₀ x i = true then b S else 0|
        ≤ ∑ S : SubsetsLe n k, |if ∀ i ∈ S.1, xorCube x₀ x i = true then b S else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : SubsetsLe n k, |b S| := by
          apply Finset.sum_le_sum; intro S _; split_ifs <;> simp [abs_nonneg]
      _ ≤ 1 / 2 := hsum_b_lt_half
  have hsum_q_sq : ∑ x : Cube n, (q x) ^ 2 = E := by
    dsimp [E, torusEnergy]
    apply Finset.sum_congr rfl
    intro x _
    have hdist : distZ (torusPhase η x) = |q x| := by
      have hsplit : torusPhase η x = q x + (m' x : ℝ) := by dsimp [q]; ring
      rw [hsplit, distZ_add_int, distZ_eq_abs_of_abs_le_half (hq_half x)]
    rw [hdist, sq_abs]
  let c' : SubsetsLe n k → ℤ := shiftCoeffs x₀ a'
  have hm'_eq_poly : ∀ x : Cube n, m' x = polyEval c' x := fun x => polyEval_xorCube x₀ a' x
  by_cases hc'_zero : ∀ S : SubsetsLe n k, c' S = 0
  · apply hη_not_maj
    refine ⟨hη_cube, fun x => ?_⟩
    have hmx : m' x = 0 := by
      rw [hm'_eq_poly x]
      unfold polyEval
      exact Finset.sum_eq_zero (fun S _ => by simp [hc'_zero S])
    have hqx : torusPhase η x = q x := by dsimp [q]; rw [hmx]; simp
    rw [hqx]
    exact hq_half x
  · push Not at hc'_zero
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
      exact_mod_cast Int.one_le_abs hS₀_ne
    have hd_ge_half : (1 / 2 : ℝ) ≤ |d S₀| := by
      have htri : |(c' S₀ : ℝ)| ≤ |η S₀| + |d S₀| := by
        have : (c' S₀ : ℝ) = η S₀ - d S₀ := by dsimp [d]; ring
        rw [this]; exact abs_sub _ _
      linarith
    have hparseval := sq_le_four_pow_mul_m_nd_mul_sum_sq d S₀
    have hsum_d : ∑ x : Cube n, (torusPhase d x) ^ 2 = E := by
      rw [← hsum_q_sq]
      exact Finset.sum_congr rfl (fun x _ => by rw [hq_eq_d x])
    rw [hsum_d] at hparseval
    have hsq_ge : (1 / 4 : ℝ) ≤ (d S₀) ^ 2 := by rw [← sq_abs]; nlinarith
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
    linarith

/-! ## Section 2: Exact Binary-Entropy Bounds and Unconditional `n / 20` Theorems -/

/-- Exact binary-entropy binomial-tail bound: for `1 ≤ k` and `2 * k ≤ n`,
    `m_{n, k} ≤ (n / k)^k · (n / (n - k))^{n - k}`. -/
lemma m_nd_le_binaryEntropy_pow {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    (m_nd n k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : k < n := by omega
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
  have hr_pos : 0 < r := div_pos hk_pos hnk_pos
  have hr_le1 : r ≤ 1 := by
    rw [div_le_one hnk_pos]
    have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have h1 : r ^ k * (m_nd n k : ℝ) ≤ (r + 1) ^ n := by
    unfold m_nd
    rw [Nat.cast_sum, Finset.mul_sum]
    calc ∑ j ∈ Finset.range (k + 1), r ^ k * (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), r ^ j * (Nat.choose n j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_pos.le hr_le1 hjk)
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), r ^ j * (Nat.choose n j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_mono (by omega)
          · intro _ _ _; positivity
      _ = (r + 1) ^ n := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro j _; rw [one_pow, mul_one]
  have hr1 : r + 1 = (n : ℝ) / ((n : ℝ) - (k : ℝ)) := by
    dsimp [r]; field_simp [hnk_pos.ne']; ring
  rw [hr1] at h1
  have hpow : r ^ k * (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)) =
      ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ n := by
    have hmul : r ^ k * ((n : ℝ) / (k : ℝ)) ^ k = ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ k := by
      rw [← mul_pow]
      congr 1; dsimp [r]; field_simp [hk_pos.ne', hnk_pos.ne']
    rw [← mul_assoc, hmul, ← pow_add, Nat.add_sub_of_le (by omega)]
  have h2 : r ^ k * (m_nd n k : ℝ) ≤
      r ^ k * (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)) := by
    rw [hpow]; exact h1
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Weighted binary-entropy bound: for `1 ≤ k` and `2 * k ≤ n`,
    `sumTwoPowCard n k ≤ 2^k · (n / k)^k · (n / (n - k))^{n - k}`. -/
lemma sumTwoPowCard_le_binaryEntropy_pow {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    sumTwoPowCard n k ≤
      (2 : ℝ) ^ k * (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)) := by
  have hle : sumTwoPowCard n k ≤ (2 : ℝ) ^ k * (m_nd n k : ℝ) := by
    rw [sumTwoPowCard_eq_sum_choose]
    unfold m_nd
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjk) (Nat.cast_nonneg _)
  exact hle.trans (mul_le_mul_of_nonneg_left (m_nd_le_binaryEntropy_pow hk1 h2k) (by positivity))

/-- Constant-fraction subthreshold sequence class: `∃ c < 1/2`, eventually `d(n) + 1 ≤ c · n`.
    Contains `IsLinearSubthresholdProfileSeq`, is contained in `IsSubthresholdProfileSeq`,
    and excludes near-threshold sequences such as `nearThresholdSeq`. -/
def IsConstFracSubthresholdSeq (d : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, c < 1 / 2 ∧ ∀ᶠ n : ℕ in atTop, ((d n + 1 : ℕ) : ℝ) ≤ c * (n : ℝ)

theorem isConstFracSubthresholdSeq_of_linear {d : ℕ → ℕ}
    (hd : IsLinearSubthresholdProfileSeq d) :
    IsConstFracSubthresholdSeq d := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  have hlt := hd.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hlt, Filter.eventually_ge_atTop 16] with n hlt_n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdn : (d n : ℝ) < (n : ℝ) / 8 := by
    have := (div_lt_iff₀ hn_pos).mp hlt_n; linarith
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast; linarith

theorem not_isConstFracSubthresholdSeq_nearThresholdSeq :
    ¬ IsConstFracSubthresholdSeq nearThresholdSeq := by
  rintro ⟨c, hc, hle⟩
  have hspec := nearThresholdSeq_spec
  have hgap := nearGap_div_sqrt_log
  have hdiv : Tendsto (fun n : ℕ => nearGap n / (n : ℝ)) atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := (Real.continuous_sqrt.tendsto 0).comp (h1.comp tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def, Real.sqrt_zero] using h2
    have hmul := hgap.mul hlog
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hn_pos.le]
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsqlog_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsqlog_ne, hsqn_ne]
    rw [Real.sq_sqrt hn_pos.le]
  have heps : 0 < (1 / 2 - c) / 2 := by linarith
  have hdiv_lt := hdiv.eventually (gt_mem_nhds heps)
  have hcontra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hspec, hle, hdiv_lt, Filter.eventually_ge_atTop (Nat.ceil (4 / (1 / 2 - c)) + 4)]
      with n hsp hcn hglt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hgn : nearGap n < ((1 / 2 - c) / 2) * (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hglt; linarith
    have h1 : (1 : ℝ) ≤ ((1 / 2 - c) / 4) * (n : ℝ) := by
      have hceil : 4 / (1 / 2 - c) ≤ (n : ℝ) := by
        have : Nat.ceil (4 / (1 / 2 - c)) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have := (div_le_iff₀ (show (0 : ℝ) < 1 / 2 - c by linarith)).mp hceil
      linarith
    have hupper := hsp.2.2.2.2
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcontra
  exact hN N le_rfl

/-- Every constant-fraction subthreshold sequence is an `IsSubthresholdProfileSeq`. -/
theorem isSubthresholdProfileSeq_of_constFrac {d : ℕ → ℕ}
    (hd : IsConstFracSubthresholdSeq d) :
    IsSubthresholdProfileSeq d := by
  obtain ⟨c, hc, hle⟩ := hd
  set γ : ℝ := 1 / 2 - c
  have hγ : 0 < γ := by dsimp [γ]; linarith
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hle, Filter.eventually_ge_atTop 4] with n hdn hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt : 2 * ((d n + 1 : ℕ) : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hlt
  · refine Filter.tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
    filter_upwards [hle] with n hdn
    dsimp [γ]; linarith
  · have hupper : Tendsto (fun n : ℕ => (1 / (γ ^ 2)) / (n : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 / (γ ^ 2) : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hle, Filter.eventually_ge_atTop 4] with n hdn hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h2lt : 2 * (d n + 1) < n := by
        have : 2 * ((d n + 1 : ℕ) : ℝ) < (n : ℝ) := by nlinarith
        exact_mod_cast this
      have hΔ : 0 < A_nd n (d n + 1) - A_nd n (d n) := by
        have := deltaA_ge_half_n h2lt; linarith
      exact div_nonneg (Nat.cast_nonneg _) hΔ.le
    · filter_upwards [hle, Filter.eventually_ge_atTop (Nat.ceil (2 / γ) + 4)] with n hdn hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2lt : 2 * (d n + 1) < n := by
        have : 2 * ((d n + 1 : ℕ) : ℝ) < (n : ℝ) := by nlinarith
        exact_mod_cast this
      have h2le : 2 * d n + 2 ≤ n := by omega
      have hgap : (d n : ℝ) + 1 < (n : ℝ) / 2 := by
        have : (2 * (d n + 1) : ℝ) < (n : ℝ) := by exact_mod_cast h2lt
        linarith
      have hr := near_ratio_le h2le hgap
      have hdn' : (d n : ℝ) + 1 ≤ c * (n : ℝ) := by push_cast at hdn; exact hdn
      have h1 : γ * (n : ℝ) ≤ (n : ℝ) / 2 - ((d n : ℝ) + 1) := by dsimp [γ]; linarith
      have h2 : γ * (n : ℝ) ≤ (n : ℝ) - 2 * (d n : ℝ) - 1 := by
        have hceil : 2 / γ ≤ (n : ℝ) := by
          have : Nat.ceil (2 / γ) ≤ n := by omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        have h1le : (1 : ℝ) ≤ γ * (n : ℝ) := by
          have := (div_le_iff₀ hγ).mp hceil; linarith
        dsimp [γ] at h1le ⊢; linarith
      have hden : γ ^ 2 * (n : ℝ) ^ 2 ≤
          ((n : ℝ) - 2 * (d n : ℝ) - 1) * ((n : ℝ) / 2 - ((d n : ℝ) + 1)) := by
        have hγn : 0 ≤ γ * (n : ℝ) := by positivity
        nlinarith
      have hnum : (d n : ℝ) + 1 ≤ (n : ℝ) := by nlinarith
      calc (m_nd n (d n) : ℝ) / (A_nd n (d n + 1) - A_nd n (d n))
          ≤ ((d n : ℝ) + 1) / (((n : ℝ) - 2 * (d n : ℝ) - 1) * ((n : ℝ) / 2 - ((d n : ℝ) + 1))) := hr
        _ ≤ (n : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (1 / γ ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne', hγ.ne']

/-- Monotonicity of binary entropy on `(0, 1/20]`. -/
lemma binaryEntropy_le_twentieth {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 20) :
    t * Real.log (1 / t) + (1 - t) * Real.log (1 / (1 - t)) ≤
      (1 / 20) * Real.log 20 + (19 / 20) * Real.log (20 / 19) := by
  have h1mt : 0 < 1 - t := by linarith
  have hkl1 : Real.log (1 / (20 * t)) ≤ 1 / (20 * t) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hkl2 : Real.log (19 / (20 * (1 - t))) ≤ 19 / (20 * (1 - t)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsum_kl : t * Real.log (1 / (20 * t)) + (1 - t) * Real.log (19 / (20 * (1 - t))) ≤ 0 := by
    have hm1 := mul_le_mul_of_nonneg_left hkl1 ht_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hkl2 h1mt.le
    have hc1 : t * (1 / (20 * t) - 1) = 1 / 20 - t := by field_simp [ht_pos.ne']
    have hc2 : (1 - t) * (19 / (20 * (1 - t)) - 1) = 19 / 20 - (1 - t) := by
      field_simp [h1mt.ne']
    rw [hc1] at hm1; rw [hc2] at hm2
    linarith
  have hsplit1 : Real.log (1 / t) = Real.log 20 + Real.log (1 / (20 * t)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [ht_pos.ne']
  have hsplit2 : Real.log (1 / (1 - t)) = Real.log (20 / 19) + Real.log (19 / (20 * (1 - t))) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [h1mt.ne']
  rw [hsplit1, hsplit2]
  have hlog_cmp : Real.log (20 / 19) ≤ Real.log 20 :=
    Real.log_le_log (by positivity) (by norm_num)
  nlinarith

/-- **Unconditional Chow Collision Bound for `d(n) + 1 ≤ n / 20`** (5% linear fraction!). -/
theorem collisionProb_le_two_mul_rpow_of_twentieth {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 20) :
    ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) /
        ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        2 * (2 : ℝ) ^ (-A_nd n (d n + 1)) := by
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      4 * max ((sumTwoPowCard n (d n + 1)) ^ 2) ((4 : ℝ) ^ (d n + 1) * (m_nd n (d n + 1) : ℝ)) *
        max ((Real.log 2 / Real.pi ^ 2) * A_nd n (d n + 1)) 0 < (2 : ℝ) ^ n := by
    filter_upwards [hd, Filter.eventually_ge_atTop 600] with n hdn hn600
    set k : ℕ := d n + 1
    have hk1 : 1 ≤ k := Nat.succ_pos (d n)
    have h2k : 2 * k ≤ n := by omega
    have hk20 : (k : ℝ) ≤ (n : ℝ) / 20 := by
      have : k * 20 ≤ n := by omega
      have : (k : ℝ) * 20 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by linarith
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
          rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        linarith
      rcases le_or_gt 0 (A_nd n k) with hAnn | hAneg
      · exact max_le ((mul_le_mul_of_nonneg_right hconst_le hAnn).trans (by linarith)) (by positivity)
      · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hAneg.le).trans (by positivity))
          (by positivity)
    set B : ℝ := ((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)
    have hB_pos : 0 < B := by positivity
    have hB_ge1 : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ (m_nd n k : ℝ) := by exact_mod_cast m_nd_pos n k
      exact h1.trans (m_nd_le_binaryEntropy_pow hk1 h2k)
    have hm_le : (m_nd n k : ℝ) ≤ B := m_nd_le_binaryEntropy_pow hk1 h2k
    have hS_le : sumTwoPowCard n k ≤ (2 : ℝ) ^ k * B := sumTwoPowCard_le_binaryEntropy_pow hk1 h2k
    have hmax_le : max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) ≤
        (4 : ℝ) ^ k * B ^ 2 := by
      have h4eq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      refine max_le ?_ ?_
      · calc (sumTwoPowCard n k) ^ 2
            ≤ ((2 : ℝ) ^ k * B) ^ 2 := pow_le_pow_left₀ (sumTwoPowCard_pos n k).le hS_le 2
          _ = (4 : ℝ) ^ k * B ^ 2 := by rw [mul_pow, h4eq]
      · have hB_le_sq : B ≤ B ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left (hm_le.trans hB_le_sq) (by positivity)
    have hstep1 : 4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) *
        max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 ≤
        4 * (n : ℝ) * (4 : ℝ) ^ k * B ^ 3 := by
      calc 4 * max ((sumTwoPowCard n k) ^ 2) ((4 : ℝ) ^ k * (m_nd n k : ℝ)) *
            max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0
          ≤ 4 * ((4 : ℝ) ^ k * B ^ 2) * ((n : ℝ) * B) := by
            have hA_B : max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 ≤ (n : ℝ) * B :=
              hA_le.trans (mul_le_mul_of_nonneg_left hm_le hn_pos.le)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) hA_B
              (le_max_right _ _) (by positivity)
        _ = 4 * (n : ℝ) * (4 : ℝ) ^ k * B ^ 3 := by ring
    have hlogB : Real.log B ≤ (n : ℝ) * ((1 / 20) * Real.log 20 + (19 / 20) * Real.log (20 / 19)) := by
      dsimp [B]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      set t : ℝ := (k : ℝ) / (n : ℝ)
      have ht_pos : 0 < t := div_pos hk_pos hn_pos
      have ht_le : t ≤ 1 / 20 := (div_le_iff₀ hn_pos).mpr (by linarith)
      have h1mt : 1 - t = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
        dsimp [t]; field_simp [hn_pos.ne']
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [hnk_cast]
      have hlhs : (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
          ((n : ℝ) - (k : ℝ)) * Real.log ((n : ℝ) / ((n : ℝ) - (k : ℝ))) =
          (n : ℝ) * (t * Real.log (1 / t) + (1 - t) * Real.log (1 / (1 - t))) := by
        have ha1 : (n : ℝ) / (k : ℝ) = 1 / t := by dsimp [t]; field_simp [hk_pos.ne', hn_pos.ne']
        have ha2 : (n : ℝ) / ((n : ℝ) - (k : ℝ)) = 1 / (1 - t) := by
          rw [h1mt]; field_simp [hnk_pos.ne', hn_pos.ne']
        rw [ha1, ha2, h1mt]
        dsimp [t]; field_simp [hn_pos.ne']
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left (binaryEntropy_le_twentieth ht_pos ht_le) hn_pos.le
    have hlog20 : Real.log 20 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (20 : ℝ) ≤ (2.718 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have hlog2019 : Real.log (20 / 19 : ℝ) ≤ 1 / 19 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 19)
      linarith
    have hlogn : Real.log (n : ℝ) ≤ 5 + (n : ℝ) / 120 := by
      have h1 : Real.log ((n : ℝ) / 120) ≤ (n : ℝ) / 120 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (n : ℝ) = Real.log 120 + Real.log ((n : ℝ) / 120) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
      have h120 : Real.log 120 ≤ 5 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (120 : ℝ) ≤ (2.71 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) he 5
          _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith
    have hlog_lt : Real.log (4 * (n : ℝ) * (4 : ℝ) ^ k * B ^ 3) < (n : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      rw [hlog4]
      have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
      have hnR : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn600
      have hB3 : 3 * Real.log B ≤ (n : ℝ) * (3 / 5) := by
        have hrate : (1 / 20 : ℝ) * Real.log 20 + (19 / 20 : ℝ) * Real.log (20 / 19 : ℝ) ≤ 1 / 5 := by
          linarith
        nlinarith
      push_cast
      nlinarith
    have hpow_lt : 4 * (n : ℝ) * (4 : ℝ) ^ k * B ^ 3 < (2 : ℝ) ^ n := by
      have hpos : 0 < 4 * (n : ℝ) * (4 : ℝ) ^ k * B ^ 3 := by positivity
      rw [← Real.exp_log hpos]
      calc Real.exp (Real.log (4 * (n : ℝ) * (4 : ℝ) ^ k * B ^ 3))
          < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlog_lt
        _ = (2 : ℝ) ^ n := by
            rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact hstep1.trans_lt hpow_lt
  filter_upwards [hbound_ev] with n hbd
  rw [collisionProb_eq_majorArc_add_minorArc, minorArc_integral_eq_far_add_near,
      nearMinorArc_eq_empty_of_l2_bound hbd, MeasureTheory.setIntegral_empty, add_zero]
  have hmaj := majorArc_integral_le n (d n + 1)
  have hfar := farMinorArc_integral_le n (d n + 1)
  linarith

/-- **Unconditional Approximation-Profile Lower Bound for `d(n) + 1 ≤ n / 20`**
    (zero external hypotheses, 5% constant linear fraction). -/
theorem thm_approximationProfile_lower_unconditional_of_twentieth {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, d n + 1 ≤ n / 20)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := by
  have hcf : IsConstFracSubthresholdSeq d := by
    refine ⟨1 / 20, by norm_num, ?_⟩
    filter_upwards [hd] with n hdn
    have : (d n + 1) * 20 ≤ n := by omega
    have : ((d n + 1 : ℕ) : ℝ) * 20 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  exact thm_approximationProfile_lower_of_collisionProb
    (isSubthresholdProfileSeq_of_constFrac hcf)
    (collisionProb_le_two_mul_rpow_of_twentieth hd)
    hε

/-! ## Section 3: Constructive Emptiness Barrier for `nearMinorArc` -/

/-- The initial `(k + 1)`-element subset `{0, 1, ..., k} ⊆ Fin n`. -/
def initSubset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k + 1)

lemma card_initSubset {n k : ℕ} (hk : k + 1 ≤ n) : (initSubset n k).card = k + 1 := by
  have hbij : (initSubset n k).card = (Finset.range (k + 1)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hjlt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Degree-`≤ k` projection of the degree-`(k + 1)` indicator `1_{initSubset n k ⊆ pos(x)}`:
    `η_S = (-1)^{k - |S|} · 2^{|S| - (k + 1)}` for `S ⊆ initSubset n k` (with `|S| ≤ k`), else `0`. -/
noncomputable def nearMinorArcWitness (n k : ℕ) : SubsetsLe n k → ℝ :=
  fun S => if S.1 ⊆ initSubset n k then
    (-1 : ℝ) ^ (k - S.1.card) * (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ))
  else 0

/-- Expansion of `chi K x = ∏_{i ∈ K} signReal (x i)` in the indicator basis:
    `chi K x = ∑_{S ⊆ K} (-1)^{|K| - |S|} · 2^{|S|} · 1_{S ⊆ pos(x)}`. -/
lemma chi_eq_sum_indicator {n : ℕ} (K : Finset (Fin n)) (x : Cube n) :
    chi K x = ∑ S ∈ K.powerset, (-1 : ℝ) ^ (K.card - S.card) * (2 : ℝ) ^ S.card *
      (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) := by
  classical
  have h1 : chi K x = ∏ i ∈ K, ((2 : ℝ) * (if x i = true then (1 : ℝ) else 0) + (-1 : ℝ)) := by
    unfold chi
    apply Finset.prod_congr rfl
    intro i _
    cases x i <;> norm_num [signReal]
  rw [h1, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  have hSK : S ⊆ K := Finset.mem_powerset.mp hS
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset hSK, ← ite_forall_eq_prod]
  ring

/-- Exact evaluation of `torusPhase (nearMinorArcWitness n k) x`:
    `ψ_η(x) = 1_{K ⊆ pos(x)} - 2^{-(k + 1)} · chi K x`. -/
lemma torusPhase_nearMinorArcWitness {n k : ℕ} (hk : k + 1 ≤ n) (x : Cube n) :
    torusPhase (nearMinorArcWitness n k) x =
      (if ∀ i ∈ initSubset n k, x i = true then (1 : ℝ) else 0) -
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * chi (initSubset n k) x := by
  classical
  set K := initSubset n k
  have hKcard : K.card = k + 1 := card_initSubset hk
  rw [chi_eq_sum_indicator K x, Finset.mul_sum]
  have hsplit : ∑ S ∈ K.powerset,
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
        ((-1 : ℝ) ^ (K.card - S.card) * (2 : ℝ) ^ S.card *
          (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0)) =
      (if ∀ i ∈ K, x i = true then (1 : ℝ) else 0) +
      ∑ S ∈ K.powerset.erase K,
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
          ((-1 : ℝ) ^ (K.card - S.card) * (2 : ℝ) ^ S.card *
            (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0)) := by
    have hKmem : K ∈ K.powerset := Finset.mem_powerset.mpr Subset.rfl
    rw [← Finset.add_sum_erase _ _ hKmem]
    congr 1
    rw [hKcard, Nat.sub_self, pow_zero, one_mul, ← zpow_natCast (2 : ℝ) (k + 1),
        ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]
  rw [hsplit]
  have hphase : torusPhase (nearMinorArcWitness n k) x =
      ∑ S ∈ K.powerset.erase K,
        (-1 : ℝ) ^ (k - S.card) * (2 : ℝ) ^ ((S.card : ℤ) - (k + 1 : ℤ)) *
          (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) := by
    unfold torusPhase nearMinorArcWitness
    have h1 : (∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then
          if S.1 ⊆ K then (-1 : ℝ) ^ (k - S.1.card) * (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ))
          else 0 else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : SubsetsLe n k => S.1 ⊆ K),
          (-1 : ℝ) ^ (k - S.1.card) * (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ)) *
            (if ∀ i ∈ S.1, x i = true then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
    rw [h1]
    refine Finset.sum_bij (fun S _ => S.1) ?_ ?_ ?_ ?_
    · intro S hS
      have hSK : S.1 ⊆ K := (Finset.mem_filter.mp hS).2
      have hne : S.1 ≠ K := fun heq => by have := S.2; rw [heq, hKcard] at this; omega
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hSK⟩
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro S hS
      have ⟨hne, hpow⟩ := Finset.mem_erase.mp hS
      have hSK : S ⊆ K := Finset.mem_powerset.mp hpow
      have hlt : S.card < K.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSK, hne⟩)
      have hle : S.card ≤ k := by rw [hKcard] at hlt; omega
      exact ⟨⟨S, hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSK⟩, rfl⟩
    · intro _ _; rfl
  rw [hphase]
  have hneg : -(∑ S ∈ K.powerset.erase K,
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
        ((-1 : ℝ) ^ (K.card - S.card) * (2 : ℝ) ^ S.card *
          (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0))) =
      ∑ S ∈ K.powerset.erase K,
        (-1 : ℝ) ^ (k - S.card) * (2 : ℝ) ^ ((S.card : ℤ) - (k + 1 : ℤ)) *
          (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have ⟨hne, hpow⟩ := Finset.mem_erase.mp hS
    have hlt : S.card < K.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hpow, hne⟩)
    have hle : S.card ≤ k := by rw [hKcard] at hlt; omega
    have hsub : K.card - S.card = (k - S.card) + 1 := by rw [hKcard]; omega
    rw [hsub, pow_succ]
    have hpow2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ S.card =
        (2 : ℝ) ^ ((S.card : ℤ) - (k + 1 : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) S.card, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -((k + 1 : ℕ) : ℤ) + (S.card : ℤ) = (S.card : ℤ) - (k + 1 : ℤ) := by omega
      rw [hexp]
    calc -((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
            ((-1 : ℝ) ^ (k - S.card) * (-1 : ℝ) * (2 : ℝ) ^ S.card *
              (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0)))
        = (-1 : ℝ) ^ (k - S.card) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ S.card) *
            (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) := by ring
      _ = (-1 : ℝ) ^ (k - S.card) * (2 : ℝ) ^ ((S.card : ℤ) - (k + 1 : ℤ)) *
            (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) := by rw [hpow2]
  linarith

lemma nearMinorArcWitness_mem_minorArc {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    nearMinorArcWitness n k ∈ minorArc n k := by
  refine ⟨?_, ?_⟩
  · intro S _
    unfold nearMinorArcWitness
    split_ifs
    · have hexp : (S.1.card : ℤ) - (k + 1 : ℤ) ≤ -1 := by
        have : (S.1.card : ℤ) ≤ (k : ℤ) := by exact_mod_cast S.2
        linarith
      have hpow_le : (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ)) ≤ 1 / 2 := by
        calc (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ))
            ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
          _ = 1 / 2 := by norm_num
      have habs : |(-1 : ℝ) ^ (k - S.1.card) * (2 : ℝ) ^ ((S.1.card : ℤ) - (k + 1 : ℤ))| ≤ 1 / 2 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
        exact hpow_le
      rw [abs_le] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    · constructor <;> norm_num
  · intro hmaj
    have hall := hmaj.2 (fun _ => true)
    rw [torusPhase_nearMinorArcWitness hk] at hall
    have hchi : chi (initSubset n k) (fun _ => true) = 1 := by
      unfold chi; exact Finset.prod_eq_one (fun _ _ => by simp [signReal])
    rw [hchi, mul_one, ite_eq_left_iff.mpr (fun hn => absurd (fun _ _ => rfl) hn)] at hall
    have h2le : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 / 4 := by
      have hexp : -((k + 1 : ℕ) : ℤ) ≤ -2 := by omega
      calc (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
        _ = 1 / 4 := by norm_num
    rw [abs_le] at hall
    linarith

/-- Exact energy of `nearMinorArcWitness n k`: `torusEnergy = 2^{n - 2k - 2}`. -/
theorem torusEnergy_nearMinorArcWitness {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    torusEnergy (nearMinorArcWitness n k) = (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 2) := by
  unfold torusEnergy
  have hpoint : ∀ x : Cube n,
      (distZ (torusPhase (nearMinorArcWitness n k) x)) ^ 2 =
        (2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) := by
    intro x
    rw [torusPhase_nearMinorArcWitness hk]
    have hchi_abs : |chi (initSubset n k) x| = 1 := by
      unfold chi
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun i _ => by cases x i <;> simp [signReal])
    have h2le : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
      have hexp : -((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
      calc (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
        _ = 1 / 2 := by norm_num
    set z : ℤ := if ∀ i ∈ initSubset n k, x i = true then 1 else 0
    have hint : (if ∀ i ∈ initSubset n k, x i = true then (1 : ℝ) else 0) = (z : ℝ) := by
      dsimp [z]; split_ifs <;> simp
    rw [hint, sub_eq_add_neg, add_comm, distZ_add_int, distZ_neg,
        distZ_eq_abs_of_abs_le_half (by rw [abs_mul, abs_of_pos (by positivity), hchi_abs, mul_one]; exact h2le)]
    rw [abs_mul, abs_of_pos (by positivity), hchi_abs, mul_one, ← zpow_natCast _ 2,
        ← zpow_mul]
    congr 1; ring
  simp_rw [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ (n : ℤ) := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  rw [hcard, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; push_cast; ring

/-- **Constructive emptiness barrier**: whenever `1 ≤ k`, `k + 1 ≤ n`, and
    `2^{n - 2k - 2} < (log 2 / π²) A_{n, k}`, `nearMinorArc n k` is nonempty!
    In particular, emptiness of `nearMinorArc` cannot extend past `k / n ≈ 0.17`. -/
theorem nearMinorArc_nonempty_of_two_pow_lt {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n)
    (hlt : (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 2) < (Real.log 2 / Real.pi ^ 2) * A_nd n k) :
    (nearMinorArc n k).Nonempty := by
  refine ⟨nearMinorArcWitness n k, nearMinorArcWitness_mem_minorArc hk1 hk, ?_⟩
  intro hfar
  have hge := hfar.2
  rw [torusEnergy_nearMinorArcWitness hk1 hk] at hge
  linarith


/-- Elementary lower bound on a central-like binomial coefficient via the maximum term of
    `(p + (1 - p))^n = 1` at `p = k / n`:
    `((n / k)^k · (n / (n - k))^{n - k}) / (n + 1) ≤ Nat.choose n k`. -/
lemma choose_ge_binaryEntropy_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)) / ((n : ℝ) + 1) ≤
      (Nat.choose n k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  set p : ℝ := (k : ℝ) / (n : ℝ)
  set q : ℝ := 1 - p
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have hq_eq : q = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by dsimp [q, p]; field_simp [hn_pos.ne']
  have hq_pos : 0 < q := by rw [hq_eq]; exact div_pos hnk_pos hn_pos
  let f : ℕ → ℝ := fun j => (Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)
  have hstep_le : ∀ j : ℕ, j < k → f j ≤ f (j + 1) := by
    intro j hj
    have hjn : j + 1 ≤ n := by omega
    have hrec : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose n j : ℝ) * ((n : ℝ) - (j : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq n j
      have hR : ((Nat.choose n (j + 1) * (j + 1) : ℕ) : ℝ) =
          ((Nat.choose n j * (n - j) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show j ≤ n by omega)] at hR
      linarith
    have hratio : ((j : ℝ) + 1) * q ≤ ((n : ℝ) - (j : ℝ)) * p := by
      rw [hq_eq]; dsimp [p]
      have hjR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
      have h1 : ((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) ≤ ((n : ℝ) - (j : ℝ)) * (k : ℝ) := by nlinarith
      calc ((j : ℝ) + 1) * (((n : ℝ) - (k : ℝ)) / (n : ℝ))
          = (((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) / (n : ℝ) := by ring
        _ ≤ (((n : ℝ) - (j : ℝ)) * (k : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
        _ = ((n : ℝ) - (j : ℝ)) * ((k : ℝ) / (n : ℝ)) := by ring
    dsimp [f]
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ q, pow_succ p]
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hmul : (Nat.choose n j : ℝ) * ((j : ℝ) + 1) * q ≤
        (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) * p := by
      calc (Nat.choose n j : ℝ) * ((j : ℝ) + 1) * q
          = (Nat.choose n j : ℝ) * (((j : ℝ) + 1) * q) := by ring
        _ ≤ (Nat.choose n j : ℝ) * (((n : ℝ) - (j : ℝ)) * p) :=
            mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = ((Nat.choose n j : ℝ) * ((n : ℝ) - (j : ℝ))) * p := by ring
        _ = ((Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1)) * p := by rw [← hrec]
        _ = (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) * p := by ring
    have hcore : (Nat.choose n j : ℝ) * q ≤ (Nat.choose n (j + 1) : ℝ) * p := by nlinarith
    have hpow_nn : 0 ≤ p ^ j * q ^ (n - (j + 1)) := by positivity
    have := mul_le_mul_of_nonneg_right hcore hpow_nn
    linarith
  have hstep_ge : ∀ j : ℕ, k ≤ j → j < n → f (j + 1) ≤ f j := by
    intro j hkj hjn
    have hrec : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose n j : ℝ) * ((n : ℝ) - (j : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq n j
      have hR : ((Nat.choose n (j + 1) * (j + 1) : ℕ) : ℝ) =
          ((Nat.choose n j * (n - j) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show j ≤ n by omega)] at hR
      linarith
    have hratio : ((n : ℝ) - (j : ℝ)) * p ≤ ((j : ℝ) + 1) * q := by
      rw [hq_eq]; dsimp [p]
      have hjR : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      have h1 : ((n : ℝ) - (j : ℝ)) * (k : ℝ) ≤ ((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by nlinarith
      calc ((n : ℝ) - (j : ℝ)) * ((k : ℝ) / (n : ℝ))
          = (((n : ℝ) - (j : ℝ)) * (k : ℝ)) / (n : ℝ) := by ring
        _ ≤ (((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
        _ = ((j : ℝ) + 1) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by ring
    dsimp [f]
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ q, pow_succ p]
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hmul : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) * p ≤
        (Nat.choose n j : ℝ) * ((j : ℝ) + 1) * q := by
      calc (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) * p
          = (Nat.choose n j : ℝ) * ((n : ℝ) - (j : ℝ)) * p := by rw [hrec]
        _ = (Nat.choose n j : ℝ) * (((n : ℝ) - (j : ℝ)) * p) := by ring
        _ ≤ (Nat.choose n j : ℝ) * (((j : ℝ) + 1) * q) :=
            mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (Nat.choose n j : ℝ) * ((j : ℝ) + 1) * q := by ring
    have hcore : (Nat.choose n (j + 1) : ℝ) * p ≤ (Nat.choose n j : ℝ) * q := by nlinarith
    have hpow_nn : 0 ≤ p ^ j * q ^ (n - (j + 1)) := by positivity
    have := mul_le_mul_of_nonneg_right hcore hpow_nn
    linarith
  have hmax : ∀ j : ℕ, j ≤ n → f j ≤ f k := by
    intro j hj
    rcases le_or_gt j k with hjk | hkj
    · have hup : ∀ m : ℕ, j + m ≤ k → f j ≤ f (j + m) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have h1 : f j ≤ f (j + m) := ih (by omega)
          have h2 : f (j + m) ≤ f (j + m + 1) := hstep_le (j + m) (by omega)
          exact h1.trans h2
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hjk
      rw [hm]; exact hup m (by omega)
    · have hdown : ∀ m : ℕ, k + m ≤ n → f (k + m) ≤ f k := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have h1 : f (k + m + 1) ≤ f (k + m) := hstep_ge (k + m) (by omega) (by omega)
          have h2 : f (k + m) ≤ f k := ih (by omega)
          exact h1.trans h2
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkj.le
      rw [hm]; exact hdown m (by omega)
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), f j = 1 := by
    have hadd := add_pow p q n
    have hpq : p + q = 1 := by dsimp [q]; ring
    rw [hpq, one_pow] at hadd
    rw [hadd]
    apply Finset.sum_congr rfl
    intro j _; dsimp [f]; ring
  have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) * f k := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), f j := hsum_eq.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), f k :=
          Finset.sum_le_sum (fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = ((n : ℝ) + 1) * f k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hinv : p ^ k * q ^ (n - k) *
      (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)) = 1 := by
    have h1 : p * ((n : ℝ) / (k : ℝ)) = 1 := by dsimp [p]; field_simp [hk_pos.ne', hn_pos.ne']
    have h2 : q * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) = 1 := by
      rw [hq_eq]; field_simp [hnk_pos.ne', hn_pos.ne']
    calc p ^ k * q ^ (n - k) *
          (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k))
        = (p * ((n : ℝ) / (k : ℝ))) ^ k * (q * ((n : ℝ) / ((n : ℝ) - (k : ℝ)))) ^ (n - k) := by
          rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [h1, h2, one_pow, one_pow, mul_one]
  rw [div_le_iff₀ (by positivity)]
  dsimp [f] at h1_le
  have hmul := mul_le_mul_of_nonneg_right h1_le
    (by positivity : 0 ≤ ((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k))
  have hrhs : ((n : ℝ) + 1) * ((Nat.choose n k : ℝ) * p ^ k * q ^ (n - k)) *
      (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k)) =
      (Nat.choose n k : ℝ) * ((n : ℝ) + 1) := by
    calc ((n : ℝ) + 1) * ((Nat.choose n k : ℝ) * p ^ k * q ^ (n - k)) *
          (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k))
        = (Nat.choose n k : ℝ) * ((n : ℝ) + 1) *
            (p ^ k * q ^ (n - k) *
              (((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ (n - k))) := by ring
      _ = (Nat.choose n k : ℝ) * ((n : ℝ) + 1) := by rw [hinv, mul_one]
  rw [hrhs, one_mul] at hmul
  exact hmul

/-- **Concrete constructive emptiness barrier at `k = n / 5`** (20%):
    for all sufficiently large `n`, `nearMinorArc n (n / 5)` is nonempty. -/
theorem nearMinorArc_nonempty_of_fifth :
    ∀ᶠ n : ℕ in atTop, (nearMinorArc n (n / 5)).Nonempty := by
  filter_upwards [Filter.eventually_ge_atTop 100] with n hn
  set k : ℕ := n / 5
  have hk1 : 1 ≤ k := by omega
  have hk15 : 15 ≤ k := by omega
  have h5k : 5 * k ≤ n := by omega
  have h5k4 : n ≤ 5 * k + 4 := by omega
  have hk_lt : k + 1 ≤ n := by omega
  refine nearMinorArc_nonempty_of_two_pow_lt hk1 hk_lt ?_
  have hch_mono : Nat.choose (5 * k) k ≤ Nat.choose n k := Nat.choose_le_choose k h5k
  have hch_5k := choose_ge_binaryEntropy_pow (n := 5 * k) (k := k) hk1 (by omega)
  have h5k_pow : ((5 * k : ℕ) : ℝ) / (k : ℝ) = 5 := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk_ne]
  have h5k_sub : ((5 * k : ℕ) : ℝ) / (((5 * k : ℕ) : ℝ) - (k : ℝ)) = 5 / 4 := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk_ne]; ring
  have h4k : 5 * k - k = 4 * k := by omega
  rw [h5k_pow, h5k_sub, h4k] at hch_5k
  have h12 : (12 : ℝ) ^ k ≤ (5 : ℝ) ^ k * (5 / 4 : ℝ) ^ (4 * k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hch_ge : (12 : ℝ) ^ k / (5 * (k : ℝ) + 1) ≤ (Nat.choose n k : ℝ) := by
    have hcast : ((5 * k : ℕ) : ℝ) = 5 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hch_5k
    calc (12 : ℝ) ^ k / (5 * (k : ℝ) + 1)
        ≤ ((5 : ℝ) ^ k * (5 / 4 : ℝ) ^ (4 * k)) / (5 * (k : ℝ) + 1) :=
          div_le_div_of_nonneg_right h12 (by positivity)
      _ ≤ (Nat.choose (5 * k) k : ℝ) := hch_5k
      _ ≤ (Nat.choose n k : ℝ) := by exact_mod_cast hch_mono
  have hA_ge : ((n : ℝ) / 2 - (k : ℝ)) * (Nat.choose n k : ℝ) ≤ A_nd n k := by
    unfold A_nd
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    refine Finset.single_le_sum (f := fun j : ℕ => ((n : ℝ) / 2 - (j : ℝ)) * (Nat.choose n j : ℝ)) (fun j hj => ?_) hmem
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : (j : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 * j : ℕ) ≤ n := by omega
      have : (2 * j : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hcoef : (1 / 6 : ℝ) * (12 : ℝ) ^ k ≤ A_nd n k := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hnk : (k : ℝ) ≤ (n : ℝ) / 2 - (k : ℝ) := by
      have : (5 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5k
      linarith
    have hfrac : (1 / 6 : ℝ) ≤ (k : ℝ) / (5 * (k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc (1 / 6 : ℝ) * (12 : ℝ) ^ k
        ≤ ((k : ℝ) / (5 * (k : ℝ) + 1)) * (12 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = (k : ℝ) * ((12 : ℝ) ^ k / (5 * (k : ℝ) + 1)) := by ring
      _ ≤ ((n : ℝ) / 2 - (k : ℝ)) * (Nat.choose n k : ℝ) :=
          mul_le_mul hnk hch_ge (by positivity) (by linarith)
      _ ≤ A_nd n k := hA_ge
  have hlhs : (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 2) ≤ 4 * (8 : ℝ) ^ k := by
    have hexp : (n : ℤ) - 2 * (k : ℤ) - 2 ≤ 3 * (k : ℤ) + 2 := by omega
    calc (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 2)
        ≤ (2 : ℝ) ^ (3 * (k : ℤ) + 2) := zpow_le_zpow_right₀ (by norm_num) hexp
      _ = 4 * (8 : ℝ) ^ k := by
          rw [zpow_add₀ (by norm_num), zpow_mul, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
              show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num, zpow_natCast]; ring
  have hconst : (1 / 16 : ℝ) < Real.log 2 / Real.pi ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    nlinarith
  have hratio : (400 : ℝ) < (3 / 2 : ℝ) ^ k := by
    calc (400 : ℝ) < (3 / 2 : ℝ) ^ (15 : ℕ) := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk15
  have hpow_cmp : 4 * (8 : ℝ) ^ k < (1 / 96 : ℝ) * (12 : ℝ) ^ k := by
    have h12_eq : (12 : ℝ) ^ k = (3 / 2 : ℝ) ^ k * (8 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h12_eq]
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
    nlinarith
  have hrhs_gt : (1 / 96 : ℝ) * (12 : ℝ) ^ k < (Real.log 2 / Real.pi ^ 2) * A_nd n k := by
    calc (1 / 96 : ℝ) * (12 : ℝ) ^ k
        = (1 / 16 : ℝ) * ((1 / 6 : ℝ) * (12 : ℝ) ^ k) := by ring
      _ < (Real.log 2 / Real.pi ^ 2) * ((1 / 6 : ℝ) * (12 : ℝ) ^ k) :=
          mul_lt_mul_of_pos_right hconst (by positivity)
      _ ≤ (Real.log 2 / Real.pi ^ 2) * A_nd n k :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
  linarith

/-! ## Section 4: Audited Scoped Leaf for the Remaining Constant-Fraction Range -/

/-- **Scoped constant-fraction near-minor-arc hypothesis** (audited against prior refutations):
    for every constant-fraction subthreshold sequence `d` (`∃ c < 1/2`, eventually `d(n)+1 ≤ c n`)
    and every `δ > 0`, eventually
    `∫_{nearMinorArc n (d n + 1)} torusKernel η ≤ 2^{-A_{n, d(n)+1} + δ · (A_{n, d(n)+1} - A_{n, d(n)})}`.

    Already proved unconditionally for `c ≤ 1/20` (with integral `= 0`); excludes `nearThresholdSeq`
    (`not_isConstFracSubthresholdSeq_nearThresholdSeq`) and all arbitrary-lattice counterexamples. -/
def ConstFracNearMinorArcHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsConstFracSubthresholdSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      (∫ η in nearMinorArc n (d n + 1), torusKernel η) ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))

/-- Under `ConstFracNearMinorArcHypothesis`, the full approximation-profile lower bound holds
    for every constant-fraction subthreshold sequence `d`. -/
theorem thm_approximationProfile_lower_of_constFracNearMinorArc
    (hH : ConstFracNearMinorArcHypothesis)
    {d : ℕ → ℕ} (hd : IsConstFracSubthresholdSeq d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := by
  have hsub := isSubthresholdProfileSeq_of_constFrac hd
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
    have hδ2 : 0 < δ / 2 := by positivity
    have hnear := hH d hd (δ / 2) hδ2
    have hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n)) :=
      (hΔ_atTop.const_mul_atTop hδ2).eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [hnear, hge2] with n hnear_n h2
    have hcol_le : ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) /
        ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
      rw [collisionProb_eq_majorArc_add_minorArc, minorArc_integral_eq_far_add_near]
      have hmaj := majorArc_integral_le n (d n + 1)
      have hfar := farMinorArc_integral_le n (d n + 1)
      have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ ((δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) := by
        calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have hΔ_nn : 0 ≤ (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n)) := by linarith
      have h1 : (2 : ℝ) ^ (-A_nd n (d n + 1)) ≤
          (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (∫ η in majorArc n (d n + 1), torusKernel η) +
            ((∫ η in farMinorArc n (d n + 1), torusKernel η) +
             (∫ η in nearMinorArc n (d n + 1), torusKernel η))
          ≤ 3 * (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) := by
            linarith
        _ ≤ (2 : ℝ) ^ ((δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) *
            (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [collisionProb_eq_expectedRivals] at hcol_le
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hmul := (div_le_iff₀ hpos).mp hcol_le
    calc 1 + expectedRivals n (d n + 1)
        ≤ (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) *
            (2 : ℝ) ^ (2 ^ n) := hmul
      _ = (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) *
            (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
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

end Anthony2026
