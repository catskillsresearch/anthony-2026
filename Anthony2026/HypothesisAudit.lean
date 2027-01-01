module

public import Anthony2026.MinorArc
public import Anthony2026.ThresholdDegree

@[expose] public section

namespace Anthony2026

open Filter Topology

/-- **Refutation of `SubthresholdLatticeThetaHypothesis` (H2b) as stated.**
    The zero lattice `Λ_n = ⊥`, with `A_n = 2 · 2^n`, `m_n = 0`, `s_n = 1`, `F_n = ∅` and `δ = 1`,
    satisfies every hypothesis clause (the semistability clause is vacuous because every
    sublattice of `⊥` has rank `0`), while the left side equals `1` and the right side
    `2^{2^n - 2·2^n + 1}` tends to `0`. -/
theorem not_subthresholdLatticeThetaHypothesis : ¬ SubthresholdLatticeThetaHypothesis := by
  intro h
  have hbot : ∀ n : ℕ, ∀ P : Submodule ℤ (IntFun n), P ≤ (⊥ : Submodule ℤ (IntFun n)) →
      0 < latticeRank P → False := by
    intro n P hP hr
    have hP0 : P = ⊥ := le_bot_iff.mp hP
    subst hP0
    have h0 : latticeRank (⊥ : Submodule ℤ (IntFun n)) = 0 := by
      simp [latticeRank]
    omega
  have := h (fun _ => ⊥) (fun n => 2 * (2 : ℝ) ^ n) (fun _ => 1) (fun _ => 0) (fun _ => ∅)
    (Filter.Eventually.of_forall fun n => ⟨Nat.two_pow_pos n, by norm_num⟩)
    (by simp)
    (Filter.Eventually.of_forall fun n P hP hr => (hbot n P hP hr).elim)
    (Filter.Eventually.of_forall fun n φ hφ => by simp at hφ)
    1 one_pos
  obtain ⟨n, hn, hn1⟩ := (this.and (Filter.eventually_ge_atTop 1)).exists
  simp only [Finset.sum_empty, add_zero] at hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have hexp : (2 : ℝ) ^ n - 2 * (2 : ℝ) ^ n + 1 * 1 ≤ -1 := by linarith
  have hle : (2 : ℝ) ^ ((2 : ℝ) ^ n - 2 * (2 : ℝ) ^ n + 1 * 1) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have hchain := hn.trans (hle.trans_eq hhalf)
  norm_num at hchain

/-- **Refutation of `SubthresholdLargeWeightTailHypothesis` (H3b) as stated.**
    The same zero-lattice instance makes the left side equal to `1` while the right side is
    half of `2^{2^n - 2·2^n + 1}`, which tends to `0`. -/
theorem not_subthresholdLargeWeightTailHypothesis : ¬ SubthresholdLargeWeightTailHypothesis := by
  intro h
  have hbot : ∀ n : ℕ, ∀ P : Submodule ℤ (IntFun n), P ≤ (⊥ : Submodule ℤ (IntFun n)) →
      0 < latticeRank P → False := by
    intro n P hP hr
    have hP0 : P = ⊥ := le_bot_iff.mp hP
    subst hP0
    have h0 : latticeRank (⊥ : Submodule ℤ (IntFun n)) = 0 := by
      simp [latticeRank]
    omega
  have := h (fun _ => ⊥) (fun n => 2 * (2 : ℝ) ^ n) (fun _ => 1) (fun _ => 0) (fun _ => ∅)
    (Filter.Eventually.of_forall fun n => ⟨Nat.two_pow_pos n, by norm_num⟩)
    (by simp)
    (Filter.Eventually.of_forall fun n P hP hr => (hbot n P hP hr).elim)
    (Filter.Eventually.of_forall fun n φ hφ => by simp at hφ)
    1 one_pos
  obtain ⟨n, hn, hn1⟩ := (this.and (Filter.eventually_ge_atTop 1)).exists
  have htail : rmLargeWeightTail (⊥ : Submodule ℤ (IntFun n)) (2 * (2 : ℝ) ^ n) 0 ∅ = ∅ := by
    simp [rmLargeWeightTail]
  rw [htail] at hn
  simp only [Finset.sum_empty, add_zero] at hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have hexp : (2 : ℝ) ^ n - 2 * (2 : ℝ) ^ n + 1 * 1 ≤ -1 := by linarith
  have hle : (2 : ℝ) ^ ((2 : ℝ) ^ n - 2 * (2 : ℝ) ^ n + 1 * 1) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have hpos : 0 < (2 : ℝ) ^ ((2 : ℝ) ^ n - 2 * (2 : ℝ) ^ n + 1 * 1) := by positivity
  have hchain := hn.trans (mul_le_mul_of_nonneg_left (hle.trans_eq hhalf) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  linarith

/-! ## Near-threshold sequences in the original profile class -/

/-- The offset `√n · log log n`. -/
noncomputable def nearGap (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- A near-threshold level `d(n) = ⌊n/2 - √n · log log n⌋ - 1`, which lies above Anthony's
    threshold `ℓ_n` for large `n`. -/
noncomputable def nearThresholdSeq (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / 2 - nearGap n) - 1

lemma tendsto_loglog_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_nearGap_atTop : Tendsto nearGap atTop atTop := by
  refine Filter.Tendsto.atTop_mul_atTop₀ ?_ tendsto_loglog_atTop
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) : Real.log y ≤ 4 * y ^ ((1 : ℝ) / 4) := by
  have hq : 0 < y ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hy _
  have h := Real.log_le_sub_one_of_pos hq
  rw [Real.log_rpow hy] at h
  linarith

lemma tendsto_loglog_div_sqrt_log :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)))
      atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => 4 * Real.log (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlogn
    have h4 := h.const_mul 4
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [neg_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [tendsto_loglog_atTop.eventually (Filter.eventually_ge_atTop 0),
      hlogn.eventually (Filter.eventually_gt_atTop 0)] with n h1 h2
    exact div_nonneg h1 (Real.sqrt_nonneg _)
  · filter_upwards [hlogn.eventually (Filter.eventually_gt_atTop 1)] with n hn
    have hL : 0 < Real.log (n : ℝ) := by linarith
    have hb := log_le_four_rpow_quarter hL
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hL)]
    calc Real.log (Real.log (n : ℝ)) ≤ 4 * Real.log (n : ℝ) ^ ((1 : ℝ) / 4) := hb
      _ = 4 * Real.log (n : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hL]
        congr 2
        ring

lemma nearGap_div_sqrt_log :
    Tendsto (fun n : ℕ => nearGap n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
  refine tendsto_loglog_div_sqrt_log.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold nearGap
  rw [Real.sqrt_mul hn0.le]
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  field_simp

/-- Eventually the near-threshold level is positive, below `n / 2`, and its successor is the
    floor `⌊n/2 - √n log log n⌋`. -/
lemma nearThresholdSeq_spec : ∀ᶠ n : ℕ in atTop,
    1 ≤ Nat.floor ((n : ℝ) / 2 - nearGap n) ∧
    nearThresholdSeq n + 1 = Nat.floor ((n : ℝ) / 2 - nearGap n) ∧
    2 * (nearThresholdSeq n + 1) < n ∧
    nearGap n ≤ (n : ℝ) / 2 - ((nearThresholdSeq n + 1 : ℕ) : ℝ) ∧
    (n : ℝ) / 2 - ((nearThresholdSeq n + 1 : ℕ) : ℝ) ≤ nearGap n + 1 := by
  filter_upwards [tendsto_nearGap_atTop.eventually (Filter.eventually_ge_atTop 3),
    Filter.eventually_ge_atTop 16384] with n hg hn
  have hnR : (16384 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) / 2 - nearGap n with hx
  have hx1 : 1 ≤ x := by
    -- g ≤ sqrt(n) * log n / something; crude: log log n ≤ sqrt n
    have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) / 4 := by
      have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
        have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogpos)
        have : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hlogpos]; ring
        rw [this]; linarith
      have h2 : 2 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) / 4 := by
        have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n); linarith
        have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
        have hsl : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogpos.le
        have hs4 : 8 ≤ Real.sqrt (n : ℝ) := by
          rw [show (8 : ℝ) = Real.sqrt 64 by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsn0 := Real.sqrt_nonneg (n : ℝ)
        have hsl0 := Real.sqrt_nonneg (Real.log (n : ℝ))
        have key : (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (Real.sqrt (n : ℝ) / 4) ^ 2 := by
          rw [div_pow, hsq, mul_pow, hsl]
          have hn1024 : (16384 : ℝ) ≤ (n : ℝ) := hnR
          have h4 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
            have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < n))
            have : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]; ring
            rw [this]; linarith
          have hs8 : 8 ≤ Real.sqrt (n : ℝ) := by
            rw [show (8 : ℝ) = Real.sqrt 64 by
              rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by linarith)
          nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key
      linarith
    have hgsqrt : nearGap n ≤ (n : ℝ) / 2 := by
      unfold nearGap
      have := mul_le_mul_of_nonneg_left hloglog (Real.sqrt_nonneg (n : ℝ))
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt (by linarith)
      have hsn0 := Real.sqrt_nonneg (n : ℝ)
      have hll0 : 0 ≤ Real.log (Real.log (n : ℝ)) := by
        unfold nearGap at hg
        by_contra hneg
        push Not at hneg
        nlinarith
      nlinarith
    have hg4 : nearGap n ≤ (n : ℝ) / 2 - 1 := by
      unfold nearGap
      have := mul_le_mul_of_nonneg_left hloglog (Real.sqrt_nonneg (n : ℝ))
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt (by linarith)
      have hprod : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / 2) = (n : ℝ) / 2 := by rw [← mul_div_assoc, hsq]
      linarith
    rw [hx]; linarith [hnR, hg4]
  have hfl1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx1)
  have hk : nearThresholdSeq n + 1 = Nat.floor x := by
    unfold nearThresholdSeq; rw [← hx]; omega
  have hfloor_le : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt_floor : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  refine ⟨hfl1, hk, ?_, ?_, ?_⟩
  · have : ((nearThresholdSeq n + 1 : ℕ) : ℝ) ≤ x := by rw [hk]; exact hfloor_le
    have h2 : (2 * ((nearThresholdSeq n + 1 : ℕ) : ℝ)) < n := by
      have : x < (n : ℝ) / 2 := by rw [hx]; linarith
      linarith
    exact_mod_cast h2
  · have : ((nearThresholdSeq n + 1 : ℕ) : ℝ) ≤ x := by rw [hk]; exact hfloor_le
    rw [hx] at this; linarith
  · have : x < ((nearThresholdSeq n + 1 : ℕ) : ℝ) + 1 := by rw [hk]; exact hlt_floor
    rw [hx] at this; linarith

lemma m_nd_le_two_pow (n k : ℕ) : (m_nd n k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : m_nd n k ≤ 2 ^ n := by
    unfold m_nd
    calc ∑ j ∈ Finset.range (k + 1), Nat.choose n j
        ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j := by
          rcases le_or_gt (k + 1) (n + 1) with hle | hgt
          · exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)
          · rw [← Finset.sum_subset (Finset.range_mono (le_of_lt hgt))]
            intro j _ hj
            simp only [Finset.mem_range, not_lt] at hj
            exact Nat.choose_eq_zero_of_lt (by omega)
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h

/-- Lower bound for `A_{n,k}` from the local error bound, for `k` in the central window. -/
lemma A_nd_ge_of_localErr {n k : ℕ} (hn : 4 ≤ n) (hk : k < n)
    (ht : 2 * |((n : ℝ) - 1) / 2 - (k : ℝ)| + 1 ≤ (n : ℝ) / 2) :
    (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) / (8 * Real.pi)) *
        Real.exp (-(8 / (n : ℝ) + (|((n : ℝ) - 1) / 2 - (k : ℝ)| + 1) *
          ((2 * |((n : ℝ) - 1) / 2 - (k : ℝ)| + 1) / (n : ℝ)) ^ 3) -
          2 * (((n : ℝ) - 1) / 2 - (k : ℝ)) ^ 2 / (n : ℝ)) ≤ A_nd n k := by
  have hb := localErr_bound hn hk ht
  set t : ℝ := ((n : ℝ) - 1) / 2 - (k : ℝ) with htdef
  have hApos : 0 < A_nd n k := by
    rw [A_nd_eq (by omega)]
    have : 0 < Nat.choose (n - 1) k := Nat.choose_pos (by omega)
    positivity
  have hlog : Real.log (A_nd n k / (2 : ℝ) ^ n) =
      localErr n k + (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) - 2 * t ^ 2 / (n : ℝ) := by
    unfold localErr
    rw [← htdef]
    ring
  have hlow : -(8 / (n : ℝ) + (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3) ≤ localErr n k :=
    (abs_le.mp hb).1
  have hexp : Real.exp (Real.log (A_nd n k / (2 : ℝ) ^ n)) = A_nd n k / (2 : ℝ) ^ n :=
    Real.exp_log (by positivity)
  have hsqrt : Real.exp ((1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi))) =
      Real.sqrt ((n : ℝ) / (8 * Real.pi)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  have hle : Real.exp (-(8 / (n : ℝ) + (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3) -
      2 * t ^ 2 / (n : ℝ) + (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi))) ≤
      A_nd n k / (2 : ℝ) ^ n := by
    rw [← hexp]
    apply Real.exp_le_exp.mpr
    rw [hlog]
    linarith
  rw [Real.exp_add, hsqrt] at hle
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ h2] at hle
  calc (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) / (8 * Real.pi)) *
        Real.exp (-(8 / (n : ℝ) + (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3) - 2 * t ^ 2 / (n : ℝ))
      = Real.exp (-(8 / (n : ℝ) + (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3) -
          2 * t ^ 2 / (n : ℝ)) * Real.sqrt ((n : ℝ) / (8 * Real.pi)) * (2 : ℝ) ^ n := by ring
    _ ≤ A_nd n k := hle

/-- Geometric comparison of consecutive binomial coefficients below the middle. -/
lemma choose_le_ratio_pow {n d j : ℕ} (hjd : j ≤ d) (hd : 2 * d + 2 ≤ n) :
    (Nat.choose n j : ℝ) ≤
      (Nat.choose n d : ℝ) * (((d : ℝ) + 1) / ((n : ℝ) - d)) ^ (d - j) := by
  induction h : d - j generalizing j with
  | zero =>
    have : j = d := by omega
    subst this; simp
  | succ m ih =>
    have hjd' : j + 1 ≤ d := by omega
    have hrec := ih hjd' (by omega)
    have hratio : (Nat.choose n j : ℝ) ≤
        (Nat.choose n (j + 1) : ℝ) * (((d : ℝ) + 1) / ((n : ℝ) - d)) := by
      have hnat : Nat.choose n (j + 1) * (j + 1) = Nat.choose n j * (n - j) :=
        Nat.choose_succ_right_eq n j
      have hcast : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (Nat.choose n j : ℝ) * ((n : ℝ) - j) := by
        have hnj : j ≤ n := by omega
        have := congrArg (fun t : ℕ => (t : ℝ)) hnat
        push_cast [Nat.cast_sub hnj] at this
        linarith
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hnd : (0 : ℝ) < (n : ℝ) - d := by
        have : (d : ℝ) + 1 ≤ (n : ℝ) / 2 := by
          have : (2 * d + 2 : ℝ) ≤ n := by exact_mod_cast hd
          linarith
        linarith
      have hnjpos : (0 : ℝ) < (n : ℝ) - j := by
        have : (j : ℝ) ≤ d := by exact_mod_cast hjd
        linarith
      rw [← mul_div_assoc, le_div_iff₀ hnd]
      have hle : ((j : ℝ) + 1) ≤ (d : ℝ) + 1 := by
        have : (j : ℝ) ≤ d := by exact_mod_cast hjd
        linarith
      have hle2 : (n : ℝ) - d ≤ (n : ℝ) - j := by
        have : (j : ℝ) ≤ d := by exact_mod_cast hjd
        linarith
      -- choose j * (j+1) = choose(j+1) * (n-j)
      have hcj : (Nat.choose n j : ℝ) = (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) / ((n : ℝ) - j) := by
        rw [eq_div_iff hnjpos.ne']; linarith
      rw [hcj, div_mul_eq_mul_div, div_le_iff₀ hnjpos]
      have hc : (0 : ℝ) ≤ (Nat.choose n (j + 1) : ℝ) := by positivity
      have h1 : ((j : ℝ) + 1) * ((n : ℝ) - d) ≤ ((d : ℝ) + 1) * ((n : ℝ) - j) :=
        mul_le_mul hle hle2 hnd.le (by positivity)
      nlinarith
    have hpow : (((d : ℝ) + 1) / ((n : ℝ) - d)) ^ (m + 1) =
        (((d : ℝ) + 1) / ((n : ℝ) - d)) ^ m * (((d : ℝ) + 1) / ((n : ℝ) - d)) := pow_succ _ _
    rw [hpow]
    have hr : 0 ≤ ((d : ℝ) + 1) / ((n : ℝ) - d) := by
      apply div_nonneg (by positivity)
      have : (2 * d + 2 : ℝ) ≤ n := by exact_mod_cast hd
      linarith
    calc (Nat.choose n j : ℝ)
        ≤ (Nat.choose n (j + 1) : ℝ) * (((d : ℝ) + 1) / ((n : ℝ) - d)) := hratio
      _ ≤ ((Nat.choose n d : ℝ) * (((d : ℝ) + 1) / ((n : ℝ) - d)) ^ m) *
            (((d : ℝ) + 1) / ((n : ℝ) - d)) :=
          mul_le_mul_of_nonneg_right hrec hr
      _ = (Nat.choose n d : ℝ) * ((((d : ℝ) + 1) / ((n : ℝ) - d)) ^ m *
            (((d : ℝ) + 1) / ((n : ℝ) - d))) := by ring

/-- `m_{n,d} · (n - 2d - 1) ≤ C(n, d) · (n - d)` below the middle. -/
lemma m_nd_mul_gap_le {n d : ℕ} (hd : 2 * d + 2 ≤ n) :
    (m_nd n d : ℝ) * ((n : ℝ) - 2 * d - 1) ≤ (Nat.choose n d : ℝ) * ((n : ℝ) - d) := by
  have hnd : (0 : ℝ) < (n : ℝ) - d := by
    have : (2 * d + 2 : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  set r : ℝ := ((d : ℝ) + 1) / ((n : ℝ) - d) with hrdef
  have hr0 : 0 ≤ r := div_nonneg (by positivity) hnd.le
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one hnd]
    have : (2 * d + 2 : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hsum : (m_nd n d : ℝ) ≤
      ∑ j ∈ Finset.range (d + 1), (Nat.choose n d : ℝ) * r ^ (d - j) := by
    unfold m_nd
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact choose_le_ratio_pow hjd hd
  have hgeo : ∑ j ∈ Finset.range (d + 1), r ^ (d - j) = ∑ i ∈ Finset.range (d + 1), r ^ i := by
    rw [← Finset.sum_range_reflect (fun i => r ^ i) (d + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    congr 1
  have hgeom_le : (∑ i ∈ Finset.range (d + 1), r ^ i) * (1 - r) ≤ 1 := by
    have h := geom_sum_mul_neg r (d + 1)
    have : 0 ≤ r ^ (d + 1) := pow_nonneg hr0 _
    linarith
  have h1r : 1 - r = ((n : ℝ) - 2 * d - 1) / ((n : ℝ) - d) := by
    rw [hrdef]
    field_simp
    ring
  have hgap_pos : 0 < (n : ℝ) - 2 * d - 1 := by
    have : (2 * d + 2 : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hm : (m_nd n d : ℝ) ≤ (Nat.choose n d : ℝ) * ∑ i ∈ Finset.range (d + 1), r ^ i := by
    calc (m_nd n d : ℝ)
        ≤ ∑ j ∈ Finset.range (d + 1), (Nat.choose n d : ℝ) * r ^ (d - j) := hsum
      _ = (Nat.choose n d : ℝ) * ∑ j ∈ Finset.range (d + 1), r ^ (d - j) := by rw [Finset.mul_sum]
      _ = (Nat.choose n d : ℝ) * ∑ i ∈ Finset.range (d + 1), r ^ i := by rw [hgeo]
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (d + 1), r ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hr0 _
  have hS : ∑ i ∈ Finset.range (d + 1), r ^ i ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith)]
    exact hgeom_le
  have hfin : (m_nd n d : ℝ) ≤ (Nat.choose n d : ℝ) * (((n : ℝ) - d) / ((n : ℝ) - 2 * d - 1)) := by
    have : 1 / (1 - r) = ((n : ℝ) - d) / ((n : ℝ) - 2 * d - 1) := by
      rw [h1r, one_div_div]
    rw [← this]
    exact hm.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hfin hgap_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hgap_pos.ne'] at hmul
  linarith

/-- Ratio bound for the near-threshold sequence:
    `m_{n,d} / ΔA ≤ (d+1) / ((n - 2d - 1) · (n/2 - (d+1)))`. -/
lemma near_ratio_le {n d : ℕ} (hd : 2 * d + 2 ≤ n) (hgap : (d : ℝ) + 1 < (n : ℝ) / 2) :
    (m_nd n d : ℝ) / (A_nd n (d + 1) - A_nd n d) ≤
      ((d : ℝ) + 1) / (((n : ℝ) - 2 * d - 1) * ((n : ℝ) / 2 - ((d : ℝ) + 1))) := by
  have hm := m_nd_mul_gap_le hd
  have hΔ := A_nd_succ_sub n d
  have hchoose : (Nat.choose n (d + 1) : ℝ) * ((d : ℝ) + 1) = (Nat.choose n d : ℝ) * ((n : ℝ) - d) := by
    have hnat := Nat.choose_succ_right_eq n d
    have hdn : d ≤ n := by omega
    have := congrArg (fun t : ℕ => (t : ℝ)) hnat
    push_cast [Nat.cast_sub hdn] at this
    linarith
  have hgap_pos : 0 < (n : ℝ) - 2 * d - 1 := by
    have : (2 * d + 2 : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hg2 : 0 < (n : ℝ) / 2 - ((d : ℝ) + 1) := by linarith
  have hΔpos : 0 < A_nd n (d + 1) - A_nd n d := by
    rw [hΔ]
    have hc : (0 : ℝ) < (Nat.choose n (d + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    push_cast
    exact mul_pos hg2 hc
  rw [div_le_div_iff₀ hΔpos (by positivity)]
  rw [hΔ]
  push_cast
  -- m * gapdiff * gap ≤ (d+1) * Δ
  have hch1 : (0 : ℝ) ≤ (Nat.choose n (d + 1) : ℝ) := by positivity
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- from hm: m * (n-2d-1) ≤ choose d * (n-d) = choose(d+1) * (d+1)
  have hm' : (m_nd n d : ℝ) * ((n : ℝ) - 2 * d - 1) ≤
      (Nat.choose n (d + 1) : ℝ) * ((d : ℝ) + 1) := by
    rw [hchoose]; exact hm
  have hmul := mul_le_mul_of_nonneg_right hm' hg2.le
  nlinarith

lemma nearThresholdSeq_gap_lower : ∀ᶠ n : ℕ in atTop,
    nearGap n ≤ (n : ℝ) / 2 - ((nearThresholdSeq n + 1 : ℕ) : ℝ) := by
  filter_upwards [nearThresholdSeq_spec] with n hn
  exact hn.2.2.2.1

lemma isSubthresholdProfileSeq_nearThresholdSeq : IsSubthresholdProfileSeq nearThresholdSeq := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [nearThresholdSeq_spec] with n hn
    exact hn.2.2.1
  · refine Filter.tendsto_atTop_mono' atTop ?_ tendsto_nearGap_atTop
    filter_upwards [nearThresholdSeq_spec] with n hn
    exact hn.2.2.2.1
  · have hbound : ∀ᶠ n : ℕ in atTop,
        (m_nd n (nearThresholdSeq n) : ℝ) /
            (A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n)) ≤
          1 / (Real.log (Real.log (n : ℝ))) ^ 2 := by
      filter_upwards [nearThresholdSeq_spec, tendsto_nearGap_atTop.eventually (Filter.eventually_ge_atTop 2),
        tendsto_loglog_atTop.eventually (Filter.eventually_ge_atTop 1),
        Filter.eventually_ge_atTop 4] with n hspec hg hll hn4
      have h2d : 2 * nearThresholdSeq n + 2 ≤ n := by
        have := hspec.2.2.1; omega
      have hgaplt : ((nearThresholdSeq n : ℕ) : ℝ) + 1 < (n : ℝ) / 2 := by
        have h1 := hspec.2.2.2.1
        have : (0 : ℝ) < nearGap n := by linarith
        push_cast at h1
        linarith
      have hratio := near_ratio_le h2d hgaplt
      refine hratio.trans ?_
      set d := nearThresholdSeq n
      have hgl := hspec.2.2.2.1
      have hgu := hspec.2.2.2.2
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hgap : nearGap n ≤ (n : ℝ) / 2 - ((d : ℝ) + 1) := by
        push_cast at hgl; exact hgl
      have hdle : ((d : ℝ) + 1) ≤ (n : ℝ) / 2 := by linarith
      have hden1 : nearGap n ≤ (n : ℝ) - 2 * d - 1 := by
        have hgu' : (n : ℝ) / 2 - ((d : ℝ) + 1) ≤ nearGap n + 1 := by
          push_cast at hgu; exact hgu
        linarith
      have hprod : nearGap n * nearGap n ≤
          ((n : ℝ) - 2 * d - 1) * ((n : ℝ) / 2 - ((d : ℝ) + 1)) :=
        mul_le_mul hden1 hgap (by linarith) (by linarith)
      have hnum : ((d : ℝ) + 1) ≤ (n : ℝ) / 2 := hdle
      have hsq : nearGap n ^ 2 = (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 := by
        unfold nearGap
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      calc ((d : ℝ) + 1) * (Real.log (Real.log (n : ℝ))) ^ 2
          ≤ ((n : ℝ) / 2) * (Real.log (Real.log (n : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ nearGap n * nearGap n * 1 := by
            rw [← sq, hsq]; nlinarith
        _ ≤ ((n : ℝ) - 2 * d - 1) * ((n : ℝ) / 2 - ((d : ℝ) + 1)) := by linarith
        _ = 1 * (((n : ℝ) - 2 * d - 1) * ((n : ℝ) / 2 - ((d : ℝ) + 1))) := by ring
    have hlim : Tendsto (fun n : ℕ => 1 / (Real.log (Real.log (n : ℝ))) ^ 2) atTop (nhds 0) := by
      have h := tendsto_loglog_atTop
      have h2 : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h
      exact tendsto_const_nhds.div_atTop h2
    refine squeeze_zero' ?_ hbound hlim
    filter_upwards [nearThresholdSeq_spec,
      tendsto_nearGap_atTop.eventually (Filter.eventually_ge_atTop 2)] with n hspec hg2
    have h2d : 2 * nearThresholdSeq n + 2 ≤ n := by have := hspec.2.2.1; omega
    have hΔ : 0 < A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n) := by
      rw [A_nd_succ_sub]
      have hgl := hspec.2.2.2.1
      have hgpos : 0 < nearGap n := by
        -- nearGap ≥ 2 eventually from the filter used above; use lower bound from gap
        have := hspec.2.2.2.1
        push_cast at this
        have hch : (0 : ℝ) ≤ (nearThresholdSeq n : ℝ) := by positivity
        linarith
      have : 0 < (n : ℝ) / 2 - ((nearThresholdSeq n + 1 : ℕ) : ℝ) := by linarith
      have hc : (0 : ℝ) < (Nat.choose n (nearThresholdSeq n + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      push_cast at this ⊢
      exact mul_pos this hc
    exact div_nonneg (by positivity) hΔ.le

lemma sub_div_self_eq {a b c : ℝ} (_hc : c ≠ 0) : (a - b) / c = a / c - b / c := sub_div a b c

lemma eventually_upperDeg_le_nearThresholdSeq : ∀ᶠ n : ℕ in atTop,
    upperDeg n ≤ nearThresholdSeq n := by
  have hu := upperDeg_asymptotic.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  have hg := nearGap_div_sqrt_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hu, hg, nearThresholdSeq_spec,
    tendsto_nearGap_atTop.eventually (Filter.eventually_ge_atTop 2),
    Filter.eventually_ge_atTop 3] with n hu hg hspec hg2 hn3
  have hsq : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hu' : (1 / 4) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (n : ℝ) / 2 - upperDeg n :=
    (lt_div_iff₀ hsq).mp hu
  have hg' : nearGap n < (1 / 8) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    (div_lt_iff₀ hsq).mp hg
  have hup := hspec.2.2.2.2
  -- n/2 - (d+1) ≤ g + 1, so n/2 - d ≤ g + 2
  have hreal : (upperDeg n : ℝ) ≤ (nearThresholdSeq n : ℝ) := by
    have h1 : (n : ℝ) / 2 - ((nearThresholdSeq n + 1 : ℕ) : ℝ) ≤ nearGap n + 1 := hup
    push_cast at h1
    nlinarith
  exact_mod_cast hreal

lemma approximationProfile_eq_one_of_detDeg_le {n d : ℕ} {f : BoolFun n} (h : detDeg f ≤ d) :
    approximationProfile d f = 1 :=
  (profile_eventually_one_iff f d).mpr h d le_rfl

/-- Eventually the profile increment `ΔA` of the near-threshold sequence is at least `4`. -/
lemma eventually_deltaA_near_ge_four : ∀ᶠ n : ℕ in atTop,
    4 ≤ A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n) := by
  filter_upwards [nearThresholdSeq_spec,
    tendsto_nearGap_atTop.eventually (Filter.eventually_ge_atTop 4),
    Filter.eventually_ge_atTop 8] with n hspec hg hn8
  rw [A_nd_succ_sub]
  have hgl := hspec.2.2.2.1
  push_cast at hgl ⊢
  have hgap : (4 : ℝ) ≤ (n : ℝ) / 2 - ((nearThresholdSeq n : ℝ) + 1) := by linarith
  have hk : nearThresholdSeq n + 1 ≤ n := by
    have := hspec.2.2.1; omega
  have hc : (1 : ℝ) ≤ (Nat.choose n (nearThresholdSeq n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  nlinarith

/-- **The original profile class admits near-threshold sequences, where the profile lower bound
    fails.** For `nearThresholdSeq`, which is a subthreshold profile sequence in the sense of
    `IsSubthresholdProfileSeq`, the probability that
    `log₂ N_{d(n)}(f) ≥ (1/2) (A_{n,d(n)+1} - A_{n,d(n)})` tends to `0`. -/
theorem tendsto_prob_profile_lower_nearThresholdSeq_zero :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - 1 / 2) * (A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n)) ≤
        Real.logb 2 (approximationProfile (nearThresholdSeq n) f : ℝ)))
      atTop (nhds 0) := by
  have hup := tendsto_prob_detDeg_le_upperDeg_unconditional
  have hcompl : Tendsto (fun n : ℕ => 1 -
      ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ)) atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hup
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => ?_) ?_ hcompl
  · unfold uniformBoolProb
    positivity
  · filter_upwards [eventually_upperDeg_le_nearThresholdSeq, eventually_deltaA_near_ge_four]
      with n hle hΔ
    unfold uniformBoolProb
    classical
    have hN0 : (Fintype.card (BoolFun n) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := BoolFun n)).ne'
    conv_rhs => rw [← div_self hN0, ← sub_div]
    apply div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub : (Finset.univ.filter (fun f : BoolFun n =>
        (1 - 1 / 2) * (A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n)) ≤
          Real.logb 2 (approximationProfile (nearThresholdSeq n) f : ℝ))) ⊆
        Finset.univ.filter (fun f : BoolFun n => ¬ detDeg f ≤ upperDeg n) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro hdet
      have hprof : approximationProfile (nearThresholdSeq n) f = 1 :=
        approximationProfile_eq_one_of_detDeg_le (hdet.trans hle)
      rw [hprof] at hf
      simp only [Nat.cast_one, Real.logb_one] at hf
      linarith
    have hcard := Finset.card_le_card hsub
    have hcomplcard : (Finset.univ.filter (fun f : BoolFun n => ¬ detDeg f ≤ upperDeg n)).card =
        Fintype.card (BoolFun n) -
          (Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card := by
      rw [Finset.filter_not]
      exact Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hle_card : (Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card ≤
        Fintype.card (BoolFun n) := Finset.card_le_univ _
    rw [hcomplcard] at hcard
    have hcast : ((Finset.univ.filter (fun f : BoolFun n =>
        (1 - 1 / 2) * (A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n)) ≤
          Real.logb 2 (approximationProfile (nearThresholdSeq n) f : ℝ))).card : ℝ) ≤
        (Fintype.card (BoolFun n) : ℝ) -
          ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) := by
      rw [← Nat.cast_sub hle_card]
      exact_mod_cast hcard
    have hN : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    calc ((Finset.univ.filter (fun f : BoolFun n =>
        (1 - 1 / 2) * (A_nd n (nearThresholdSeq n + 1) - A_nd n (nearThresholdSeq n)) ≤
          Real.logb 2 (approximationProfile (nearThresholdSeq n) f : ℝ))).card : ℝ)
        ≤ (Fintype.card (BoolFun n) : ℝ) -
          ((Finset.univ.filter (fun f : BoolFun n => detDeg f ≤ upperDeg n)).card : ℝ) := hcast


/-- **Refutation of `ConditionalAntiConcentrationHypothesis` (H0) as stated.**
    The near-threshold sequence `nearThresholdSeq` belongs to `IsSubthresholdProfileSeq`,
    but there the profile lower bound fails with probability tending to `1`. -/
theorem not_conditionalAntiConcentrationHypothesis : ¬ ConditionalAntiConcentrationHypothesis := by
  intro h
  have hlow := thm_approximationProfile_lower h isSubthresholdProfileSeq_nearThresholdSeq
    (ε := 1 / 2) (by norm_num)
  have hzero := tendsto_prob_profile_lower_nearThresholdSeq_zero
  have := tendsto_nhds_unique hlow hzero
  norm_num at this

/-- **Refutation of `SubthresholdExpectedRivalsHypothesis` (H1b) as stated.** -/
theorem not_subthresholdExpectedRivalsHypothesis : ¬ SubthresholdExpectedRivalsHypothesis :=
  fun h => not_conditionalAntiConcentrationHypothesis (conditionalAntiConcentration_of_expectedRivals h)

/-- **Refutation of `ChowCollisionHypothesis` (H2c) as stated.** -/
theorem not_chowCollisionHypothesis : ¬ ChowCollisionHypothesis :=
  fun h => not_subthresholdExpectedRivalsHypothesis (subthresholdExpectedRivals_iff_chowCollision.mpr h)

/-- **Refutation of `MinorArcIntegralHypothesis` (H3c) as stated.** -/
theorem not_minorArcIntegralHypothesis : ¬ MinorArcIntegralHypothesis :=
  fun h => not_chowCollisionHypothesis (chowCollision_of_minorArc h)

/-- **Refutation of `NearIntegerMinorArcHypothesis` (H4a) as stated.** -/
theorem not_nearIntegerMinorArcHypothesis : ¬ NearIntegerMinorArcHypothesis :=
  fun h => not_minorArcIntegralHypothesis (minorArc_of_nearMinorArc h)

/-! ## Tightened profile classes -/

/-- *Logarithmic subthreshold profile sequences*: `(d(n) + 1) · log (n + 2) / n → 0`.
    This is exactly the regime in which the approximation-profile lower bound is proved
    unconditionally in `Anthony2026/MinorArc.lean`. -/
def IsLogSubthresholdProfileSeq (d : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0)

/-- *Linear subthreshold profile sequences*: subthreshold profile sequences with `d(n) / n → 0`.
    Every such sequence satisfies `d(n) ≤ n / 4` eventually, hence lies below Anthony's
    threshold `ℓ_n ∼ n/2 - (1/2) √(n ln n)`. -/
def IsLinearSubthresholdProfileSeq (d : ℕ → ℕ) : Prop :=
  IsSubthresholdProfileSeq d ∧ Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)

theorem isLinearSubthresholdProfileSeq_of_tendsto_zero {d : ℕ → ℕ}
    (hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    IsLinearSubthresholdProfileSeq d :=
  ⟨isSubthresholdProfileSeq_of_tendsto_zero hd0, hd0⟩

theorem isLinearSubthresholdProfileSeq_of_log {d : ℕ → ℕ} (hd : IsLogSubthresholdProfileSeq d) :
    IsLinearSubthresholdProfileSeq d := by
  have hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
    · filter_upwards with n; positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Real.exp_one_lt_d9]
      have hdn : (d n : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (d n)
      calc (d n : ℝ) / (n : ℝ)
          ≤ ((d n + 1 : ℕ) : ℝ) * 1 / (n : ℝ) := by
            rw [mul_one]; exact div_le_div_of_nonneg_right hdn (Nat.cast_nonneg _)
        _ ≤ ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
  exact isLinearSubthresholdProfileSeq_of_tendsto_zero hd0

lemma nearGap_le_eighth : ∀ᶠ n : ℕ in atTop, nearGap n ≤ (n : ℝ) / 4 := by
  filter_upwards [Filter.eventually_ge_atTop 16384] with n hn
  have hnR : (16384 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogpos)
    have : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hlogpos]; ring
    rw [this]; linarith
  have h2 : 2 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) / 4 := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
    have hsl : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogpos.le
    have hlogn : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < n))
      have : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]; ring
      rw [this]; linarith
    have hs128 : 128 ≤ Real.sqrt (n : ℝ) := by
      rw [show (128 : ℝ) = Real.sqrt 16384 by
        rw [show (16384 : ℝ) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hnR
    have key : (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (Real.sqrt (n : ℝ) / 4) ^ 2 := by
      rw [div_pow, mul_pow, hsl, hsq]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key
  have hll : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) / 4 := by linarith
  unfold nearGap
  have := mul_le_mul_of_nonneg_left hll (Real.sqrt_nonneg (n : ℝ))
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt (by linarith)
  have hprod : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / 4) = (n : ℝ) / 4 := by
    rw [← mul_div_assoc, hsq]
  nlinarith

/-- The near-threshold sequence is not a linear subthreshold profile sequence. -/
theorem not_isLinearSubthresholdProfileSeq_nearThresholdSeq :
    ¬ IsLinearSubthresholdProfileSeq nearThresholdSeq := by
  intro h
  have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 8 : ℝ) ≤ (nearThresholdSeq n : ℝ) / (n : ℝ) := by
    filter_upwards [nearThresholdSeq_spec, nearGap_le_eighth,
      Filter.eventually_ge_atTop 16] with n hspec hg8 hn
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hup := hspec.2.2.2.2
    have hnpos : (0 : ℝ) < n := by linarith
    rw [le_div_iff₀ hnpos]
    have h1 : (n : ℝ) / 2 - ((nearThresholdSeq n + 1 : ℕ) : ℝ) ≤ nearGap n + 1 := hup
    push_cast at h1
    linarith
  have hlt := h.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨n, hn1, hn2⟩ := (hhalf.and hlt).exists
  linarith

end Anthony2026
