module

public import Anthony2026.ChowCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Asymptotic Bounds, Proposition 2.1, and Degree Location (Sections 2.2–2.3 & 3.2)

Derives from `local_asymptotic` (2.3) and `prob_small_chowClass_le`:
- **Rounding bounds (2.4)** (`eq:round`):
  `A_{n, ℓ_n - 1} ≤ 2^n - (1 - o(1)) R_n` and `A_{n, ℓ_n + 1} ≥ 2^n + (1 - o(1)) R_n`.
- **Proposition 2.1** (`prop:many`): for fixed `0 < γ < 1`,
  `Pr(|[f]_r| ≥ 2^{γ R_n} for all r < ℓ_n) ≥ 1 - 2^{-(1 - γ - o(1)) R_n}`.
- Lower bound of **Theorem 1**: `Pr(D_n < ℓ_n) → 0`.
- Asymptotics `(n/2 - ℓ_n) / √(n ln n) → 1/2`, `(n/2 - u_n) / √(n ln n) → 1/2`, and
  `A_{n, u_n} / 2^n - log_2 n → ∞` (hypothesis of Lemma 3.1).
-/

@[expose] public section

namespace Anthony2026

/-- Helper: `(log n)^2 / √(n * log n) → 0` as `n → ∞`. -/
lemma tendsto_log_sq_div_sqrt_mul_log :
    Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    simp only [one_mul, add_zero] at h
    exact h.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h
    exact h
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hn_pos)]
  have h3 : Real.sqrt ((Real.log (n : ℝ)) ^ 3) = Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    rw [show (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hlog_pos)]
  rw [h3]
  have hsq_l : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
  have hsq_n : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  field_simp
  rw [Real.sq_sqrt (le_of_lt hlog_pos)]

/-- Helper: `log n / n → 0` as `n → ∞`. -/
lemma tendsto_log_div_nat :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

/-- Helper: `Real.log (Real.log n) / Real.log n → 0` as `n → ∞`. -/
lemma tendsto_log_log_div_log :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `sParam n / √(n ln n) → 1 / 2` as `n → ∞`. -/
lemma tendsto_sParam_div :
    Filter.Tendsto (fun n : ℕ => sParam n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
  have hratio : Filter.Tendsto
      (fun n : ℕ => Real.log ((n : ℝ) / (8 * Real.pi)) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => Real.log (8 * Real.pi) / Real.log (n : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto (fun n : ℕ => 1 - Real.log (8 * Real.pi) / Real.log (n : ℝ))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    rw [Real.log_div (ne_of_gt hn_pos) (by positivity)]
    field_simp
  have hsq := (Real.continuous_sqrt.tendsto 1).comp hratio
  rw [Real.sqrt_one] at hsq
  have hmul : Filter.Tendsto
      (fun n : ℕ => (1 / 2) * Real.sqrt (Real.log ((n : ℝ) / (8 * Real.pi)) / Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using hsq.const_mul (1 / 2 : ℝ)
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 30] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h8pi : 8 * Real.pi < (n : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hn30 : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog8_pos : 0 ≤ Real.log ((n : ℝ) / (8 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (le_of_lt h8pi))
  unfold sParam
  rw [Real.sqrt_mul (le_of_lt hn_pos), Real.sqrt_mul (le_of_lt hn_pos),
    Real.sqrt_div hlog8_pos]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
  field_simp

/-- Asymptotic of `ℓ_n`: `(n / 2 - ℓ_n) / √(n ln n) → 1 / 2`. -/
theorem lowerDeg_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) / 2 - (lowerDeg n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
  have hzero : Filter.Tendsto
      (fun n : ℕ => (((n : ℝ) / 2 - (lowerDeg n : ℝ)) - sParam n) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      apply tendsto_const_nhds.div_atTop
      have hnl : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))
          Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact Filter.tendsto_atTop_mono (fun _ => le_refl _)
        ((Filter.tendsto_atTop.mpr (fun b => by
          filter_upwards [Filter.tendsto_atTop.mp hnl (max b 0 ^ 2)] with n hn
          calc b ≤ max b 0 := le_max_left _ _
            _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
            _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hn)))
    refine squeeze_zero_norm' ?_ hinv
    have hs_lt : ∀ᶠ n : ℕ in Filter.atTop, sParam n ≤ (n : ℝ) / 2 := by
      filter_upwards [tendsto_log_div_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        Filter.eventually_ge_atTop 30] with n hdiv hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_le : Real.log ((n : ℝ) / (8 * Real.pi)) ≤ Real.log (n : ℝ) := by
        apply Real.log_le_log (by positivity)
        have : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
        exact div_le_self (le_of_lt hn_pos) this
      have hprod_le : (n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)) ≤ (n : ℝ) ^ 2 := by
        have hln : Real.log (n : ℝ) ≤ (n : ℝ) := by
          have := (div_le_iff₀ hn_pos).mp hdiv; linarith
        nlinarith
      unfold sParam
      have hsq : Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi))) ≤ (n : ℝ) := by
        calc Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)))
            ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod_le
          _ = (n : ℝ) := Real.sqrt_sq (le_of_lt hn_pos)
      linarith
    filter_upwards [hs_lt, Filter.eventually_ge_atTop 3] with n hsn hn
    have hnn : 0 ≤ (n : ℝ) / 2 - sParam n := by linarith
    have hfl1 : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := Nat.floor_le hnn
    have hfl2 : (n : ℝ) / 2 - sParam n < (lowerDeg n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hsum := tendsto_sParam_div.add hzero
  rw [add_zero] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  ring

/-- Asymptotic of `u_n`: `(n / 2 - u_n) / √(n ln n) → 1 / 2`. -/
theorem upperDeg_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) / 2 - (upperDeg n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
  let tU : ℕ → ℝ := fun n =>
    (1 / 2) * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4))
  have htU_tend : Filter.Tendsto
      (fun n : ℕ => tU n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have hratio : Filter.Tendsto
        (fun n : ℕ => (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4) / Real.log (n : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 4 / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_log_log_div_log.const_mul 2)).sub h1
      simp only [mul_zero, sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      field_simp
    have hsq := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Real.sqrt_one] at hsq
    have hmul : Filter.Tendsto
        (fun n : ℕ => (1 / 2) * Real.sqrt ((Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4) / Real.log (n : ℝ)))
        Filter.atTop (nhds (1 / 2)) := by
      simpa using hsq.const_mul (1 / 2 : ℝ)
    refine hmul.congr' ?_
    filter_upwards [hratio.eventually (le_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 3] with n hpos hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnum_nn : 0 ≤ Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4 := by
      have := (div_nonneg_iff.mp hpos).resolve_right (fun h => not_lt.mpr h.2 hlog_pos)
      exact this.1
    simp only [tU]
    rw [Real.sqrt_mul (le_of_lt hn_pos), Real.sqrt_mul (le_of_lt hn_pos),
      Real.sqrt_div hnum_nn]
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
    field_simp
  have hzero : Filter.Tendsto
      (fun n : ℕ => (((n : ℝ) / 2 - (upperDeg n : ℝ)) - tU n) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      apply tendsto_const_nhds.div_atTop
      have hnl : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))
          Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact Filter.tendsto_atTop.mpr (fun b => by
        filter_upwards [Filter.tendsto_atTop.mp hnl (max b 0 ^ 2)] with n hn
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hn)
    refine squeeze_zero_norm' ?_ hinv
    have htU_lt : ∀ᶠ n : ℕ in Filter.atTop, tU n ≤ (n : ℝ) / 2 := by
      filter_upwards [htU_tend.eventually (ge_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        tendsto_log_div_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        Filter.eventually_ge_atTop 3] with n ht1 hdiv hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 2 := by
        have hln : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
          have := (div_le_iff₀ hn_pos).mp hdiv; linarith
        have hsq : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
        calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
            ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (n : ℝ) / 2 := Real.sqrt_sq (by positivity)
      have h1 : tU n ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have hpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          apply Real.sqrt_pos.mpr
          exact mul_pos hn_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        have := (div_le_iff₀ hpos).mp ht1; linarith
      linarith
    filter_upwards [htU_lt, Filter.eventually_ge_atTop 3] with n htn hn
    have hnn : 0 ≤ (n : ℝ) / 2 - tU n := by linarith
    have hc1 : (n : ℝ) / 2 - tU n ≤ (upperDeg n : ℝ) := Nat.le_ceil _
    have hc2 : (upperDeg n : ℝ) < (n : ℝ) / 2 - tU n + 1 := Nat.ceil_lt_add_one hnn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hsum := htU_tend.add hzero
  rw [add_zero] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  ring

/-- Upper rounding bound: `A_{n, ℓ_n - 1} ≤ 2^n - (1 - ε) * R_n` eventually. -/
lemma rounding_bound_sub_one (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      A_nd n (lowerDeg n - 1) ≤ (2 : ℝ) ^ n - (1 - ε) * RParam n := by
  obtain ⟨K, hK, N₀, hloc⟩ := local_asymptotic 2 (by norm_num)
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop,
      1 / 2 - δ < sParam n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ∧
      sParam n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < 1 / 2 + δ := by
    have ht := tendsto_sParam_div
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht δ hδ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ δ / (2 * K) := by
    have ht := tendsto_log_sq_div_sqrt_mul_log
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (δ / (2 * K)) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith
  have h3 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) ≤ min (δ ^ 2) (1 / 16) := by
    have ht := tendsto_log_div_nat
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (min (δ ^ 2) (1 / 16)) (lt_min (by positivity) (by norm_num))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop (max N₀ 40)] with n hs hKerr hdiv hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn40 : 40 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hS_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos)
  have h8pi_lt : 8 * Real.pi < (n : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    linarith
  have hs_lo : (1 / 2 - δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < sParam n :=
    (lt_div_iff₀ hS_pos).mp hs.1
  have hs_hi : sParam n < (1 / 2 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    (div_lt_iff₀ hS_pos).mp hs.2
  have hS_le_n4 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 4 := by
    have hdiv16 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 16 := le_trans hdiv (min_le_right _ _)
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) / 4) ^ 2 := by
      have := (div_le_iff₀ hn_pos).mp hdiv16
      nlinarith
    calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
        ≤ Real.sqrt (((n : ℝ) / 4) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = (n : ℝ) / 4 := Real.sqrt_sq (by positivity)
  have hs_le_n4 : sParam n ≤ (n : ℝ) / 4 := by
    have : δ ≤ 1 / 4 := min_le_right _ _
    nlinarith
  have hℓ_pos : 2 ≤ lowerDeg n := by
    unfold lowerDeg
    apply Nat.le_floor
    have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    linarith
  have hℓ_lt : lowerDeg n + 1 < n := by
    have hle : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := Nat.floor_le (by linarith)
    have hs_nn : 0 ≤ sParam n := by unfold sParam; positivity
    have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    have : (lowerDeg n : ℝ) + 1 < (n : ℝ) := by linarith
    exact_mod_cast this
  have hs_sq : 2 * (sParam n) ^ 2 / (n : ℝ) = (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) := by
    unfold sParam
    have harg_nn : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (by positivity)).mpr (le_of_lt h8pi_lt)))
    rw [mul_pow, Real.sq_sqrt harg_nn]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
  have hfl_le : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := Nat.floor_le (by linarith)
  have hfl_lt : (n : ℝ) / 2 - sParam n < (lowerDeg n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hR_div_N : RParam n / (2 : ℝ) ^ n = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold RParam
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hR_div_N_eq : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by
    rw [show Real.log (n : ℝ) / (n : ℝ) = ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2 by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos; field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hn_pos)]
  have hR_le_δ : RParam n / (2 : ℝ) ^ n ≤ δ := by
    rw [hR_div_N]
    calc Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
        ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (le_trans hdiv (min_le_left _ _))
      _ = δ := Real.sqrt_sq (le_of_lt hδ)
  have hErr_le : K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (δ / 2) * (RParam n / (2 : ℝ) ^ n) := by
    rw [hR_div_N, hR_div_N_eq]
    have hmul := (div_le_iff₀ hS_pos).mp hKerr
    have h1 : K * (Real.log (n : ℝ)) ^ 2 ≤ (δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have hKmul := mul_le_mul_of_nonneg_left hmul (le_of_lt hK)
      have hKeq : K * (δ / (2 * K) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          (δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have hKne : K ≠ 0 := ne_of_gt hK; field_simp
      linarith
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    linarith [h2, mul_div_assoc (δ / 2) (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) (n : ℝ)]
  have hS_ge2 : 2 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have h2 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    nlinarith
  set d1 := lowerDeg n - 1
  have hd1_cast : (d1 : ℝ) = (lowerDeg n : ℝ) - 1 := by
    have : 1 ≤ lowerDeg n := by omega
    rw [Nat.cast_sub this]; simp
  set t1 : ℝ := ((n : ℝ) - 1) / 2 - (d1 : ℝ)
  have ht1_ge : sParam n + 1 / 2 ≤ t1 := by simp only [t1, hd1_cast]; linarith only [hfl_le]
  have ht1_le : t1 ≤ sParam n + 3 / 2 := by simp only [t1, hd1_cast]; linarith only [hfl_lt]
  have ht1_abs : |t1| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have ht1_pos : 0 ≤ t1 := by
      have hs_nn : 0 ≤ sParam n := by unfold sParam; positivity
      linarith only [ht1_ge, hs_nn]
    rw [abs_of_nonneg ht1_pos]
    have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
    nlinarith only [ht1_le, hs_hi, hδ14, hS_ge2, hS_pos]
  have hloc1 := hloc n hnN0 d1 (by omega) ht1_abs
  have herr1 := (abs_le.mp hloc1).2
  have hlog_ub : Real.log (A_nd n d1 / (2 : ℝ) ^ n) ≤ -(1 - 3 * δ) * (RParam n / (2 : ℝ) ^ n) := by
    have hsub : 2 * (sParam n) ^ 2 / (n : ℝ) - 2 * t1 ^ 2 / (n : ℝ) ≤
        -2 * sParam n / (n : ℝ) := by
      have hsq : (sParam n + 1 / 2) ^ 2 ≤ t1 ^ 2 := by
        have hs_nn : 0 ≤ sParam n := by unfold sParam; positivity
        nlinarith only [ht1_ge, hs_nn]
      have hnum : 2 * (sParam n) ^ 2 - 2 * t1 ^ 2 ≤ -2 * sParam n := by nlinarith only [hsq]
      have hdiv_le := div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)
      rwa [sub_div] at hdiv_le
    have hs_div : (1 - 2 * δ) * (RParam n / (2 : ℝ) ^ n) ≤ 2 * sParam n / (n : ℝ) := by
      rw [hR_div_N, hR_div_N_eq]
      have h1 := div_le_div_of_nonneg_right (by linarith only [hs_lo] : (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * sParam n) (le_of_lt hn_pos)
      rwa [mul_div_assoc] at h1
    dsimp only [localErr] at herr1
    change Real.log (A_nd n d1 / (2 : ℝ) ^ n) - (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) +
        2 * t1 ^ 2 / (n : ℝ) ≤ K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) at herr1
    have hRN_nn : 0 ≤ RParam n / (2 : ℝ) ^ n := by rw [hR_div_N]; positivity
    have hcomb : -((1 - 2 * δ) * (RParam n / (2 : ℝ) ^ n)) + (δ / 2) * (RParam n / (2 : ℝ) ^ n) ≤
        -(1 - 3 * δ) * (RParam n / (2 : ℝ) ^ n) := by
      have : -((1 - 2 * δ) * (RParam n / (2 : ℝ) ^ n)) + (δ / 2) * (RParam n / (2 : ℝ) ^ n) =
          -(1 - 5 / 2 * δ) * (RParam n / (2 : ℝ) ^ n) := by ring
      rw [this]
      have : -(1 - 5 / 2 * δ) ≤ -(1 - 3 * δ) := by linarith only [hδ]
      exact mul_le_mul_of_nonneg_right this hRN_nn
    have hneg : -2 * sParam n / (n : ℝ) = -(2 * sParam n / (n : ℝ)) := by ring
    linarith only [herr1, hs_sq, hsub, hneg, hs_div, hErr_le, hcomb]
  have hA_pos : 0 < A_nd n d1 / (2 : ℝ) ^ n := by
    rw [A_nd_eq (by omega)]
    have : 0 < Nat.choose (n - 1) d1 := Nat.choose_pos (by omega)
    positivity
  have hexp_ub : A_nd n d1 / (2 : ℝ) ^ n ≤ Real.exp (-(1 - 3 * δ) * (RParam n / (2 : ℝ) ^ n)) := by
    calc A_nd n d1 / (2 : ℝ) ^ n
        = Real.exp (Real.log (A_nd n d1 / (2 : ℝ) ^ n)) := (Real.exp_log hA_pos).symm
      _ ≤ Real.exp (-(1 - 3 * δ) * (RParam n / (2 : ℝ) ^ n)) := Real.exp_le_exp.mpr hlog_ub
  set rn : ℝ := RParam n / (2 : ℝ) ^ n
  set x : ℝ := (1 - 3 * δ) * rn
  have hδ_le14 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_leε4 : δ ≤ ε / 4 := min_le_left _ _
  have hrn_nn : 0 ≤ rn := by rw [hR_div_N]; positivity
  have hx_nn : 0 ≤ x := mul_nonneg (by linarith only [hδ_le14]) hrn_nn
  have hx_le_rn : x ≤ rn := by
    have : 1 - 3 * δ ≤ 1 := by linarith only [hδ]
    calc x = (1 - 3 * δ) * rn := rfl
      _ ≤ 1 * rn := mul_le_mul_of_nonneg_right this hrn_nn
      _ = rn := one_mul _
  have hx_le_δ : x ≤ δ := le_trans hx_le_rn hR_le_δ
  have hexp_1mx : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    have h1 : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
    have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith only [hx_nn]) h1
    have h3 : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hx_nn])]
      have hid : (1 - x + x ^ 2) * (1 + x) = 1 + x ^ 3 := by ring
      rw [hid]
      have : 0 ≤ x ^ 3 := pow_nonneg hx_nn 3
      linarith only [this]
    linarith only [h2, h3]
  have hx2 : x ^ 2 ≤ δ * rn := by
    rw [sq]; exact mul_le_mul hx_le_δ hx_le_rn hx_nn (le_of_lt hδ)
  have hsub : 1 - x + x ^ 2 ≤ 1 - (1 - ε) * rn := by
    have h1 : (1 - ε) * rn ≤ (1 - 4 * δ) * rn :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ_leε4]) hrn_nn
    have h2 : (1 - 4 * δ) * rn = x - δ * rn := by simp only [x]; ring
    linarith only [h1, h2, hx2]
  have hfinal_div : A_nd n d1 / (2 : ℝ) ^ n ≤ 1 - (1 - ε) * rn := by
    have hexp_ub' : A_nd n d1 / (2 : ℝ) ^ n ≤ Real.exp (-x) := by
      simpa only [x, rn, neg_mul] using hexp_ub
    linarith only [hexp_ub', hexp_1mx, hsub]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_right hfinal_div (le_of_lt h2n_pos)
  have h1 : A_nd n d1 / (2 : ℝ) ^ n * (2 : ℝ) ^ n = A_nd n d1 := div_mul_cancel₀ _ (ne_of_gt h2n_pos)
  have h2 : (1 - (1 - ε) * rn) * (2 : ℝ) ^ n = (2 : ℝ) ^ n - (1 - ε) * RParam n := by
    simp only [rn]
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt h2n_pos)]
  linarith only [hmul, h1, h2]

/-- Lower rounding bound: `2^n + (1 - ε) * R_n ≤ A_{n, ℓ_n + 1}` eventually. -/
lemma rounding_bound_add_one (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ n + (1 - ε) * RParam n ≤ A_nd n (lowerDeg n + 1) := by
  obtain ⟨K, hK, N₀, hloc⟩ := local_asymptotic 2 (by norm_num)
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop,
      1 / 2 - δ < sParam n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ∧
      sParam n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < 1 / 2 + δ := by
    have ht := tendsto_sParam_div
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht δ hδ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ δ / (2 * K) := by
    have ht := tendsto_log_sq_div_sqrt_mul_log
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (δ / (2 * K)) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith
  have h3 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) ≤ min (δ ^ 2) (1 / 16) := by
    have ht := tendsto_log_div_nat
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (min (δ ^ 2) (1 / 16)) (lt_min (by positivity) (by norm_num))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith
  have h4 : ∀ᶠ n : ℕ in Filter.atTop, (1 / δ) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hN : ∃ N : ℕ, ∀ n ≥ N, (1 / δ) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      refine ⟨max 4 (Nat.ceil ((1 / δ) ^ 2)), fun n hn => ?_⟩
      have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have he : Real.exp 1 ≤ (n : ℝ) := by
          have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
      have hle : (1 / δ) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      nlinarith
    rw [Filter.eventually_atTop]
    exact hN
  filter_upwards [h1, h2, h3, h4, Filter.eventually_ge_atTop (max N₀ 40)] with n hs hKerr hdiv hSbig hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn40 : 40 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hS_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos)
  have h8pi_lt : 8 * Real.pi < (n : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    linarith
  have hs_lo : (1 / 2 - δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < sParam n :=
    (lt_div_iff₀ hS_pos).mp hs.1
  have hs_hi : sParam n < (1 / 2 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    (div_lt_iff₀ hS_pos).mp hs.2
  have hS_le_n4 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 4 := by
    have hdiv16 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 16 := le_trans hdiv (min_le_right _ _)
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) / 4) ^ 2 := by
      have := (div_le_iff₀ hn_pos).mp hdiv16
      nlinarith
    calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
        ≤ Real.sqrt (((n : ℝ) / 4) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = (n : ℝ) / 4 := Real.sqrt_sq (by positivity)
  have hs_le_n4 : sParam n ≤ (n : ℝ) / 4 := by
    have : δ ≤ 1 / 4 := min_le_right _ _
    nlinarith
  have hℓ_lt : lowerDeg n + 1 < n := by
    have hle : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := Nat.floor_le (by linarith)
    have hs_nn : 0 ≤ sParam n := by unfold sParam; positivity
    have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    have : (lowerDeg n : ℝ) + 1 < (n : ℝ) := by linarith
    exact_mod_cast this
  have hs_sq : 2 * (sParam n) ^ 2 / (n : ℝ) = (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) := by
    unfold sParam
    have harg_nn : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (by positivity)).mpr (le_of_lt h8pi_lt)))
    rw [mul_pow, Real.sq_sqrt harg_nn]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
  have hfl_le : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := Nat.floor_le (by linarith)
  have hfl_lt : (n : ℝ) / 2 - sParam n < (lowerDeg n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hR_div_N : RParam n / (2 : ℝ) ^ n = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold RParam
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hR_div_N_eq : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by
    rw [show Real.log (n : ℝ) / (n : ℝ) = ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2 by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos; field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hn_pos)]
  have hErr_le : K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (δ / 2) * (RParam n / (2 : ℝ) ^ n) := by
    rw [hR_div_N, hR_div_N_eq]
    have hmul := (div_le_iff₀ hS_pos).mp hKerr
    have h1 : K * (Real.log (n : ℝ)) ^ 2 ≤ (δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have hKmul := mul_le_mul_of_nonneg_left hmul (le_of_lt hK)
      have hKeq : K * (δ / (2 * K) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          (δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have hKne : K ≠ 0 := ne_of_gt hK; field_simp
      linarith
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    linarith [h2, mul_div_assoc (δ / 2) (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) (n : ℝ)]
  set d2 := lowerDeg n + 1
  have hd2_cast : (d2 : ℝ) = (lowerDeg n : ℝ) + 1 := by simp only [d2, Nat.cast_add, Nat.cast_one]
  set t2 : ℝ := ((n : ℝ) - 1) / 2 - (d2 : ℝ)
  have ht2_le : t2 ≤ sParam n - 1 / 2 := by simp only [t2, hd2_cast]; linarith only [hfl_lt]
  have ht2_ge : sParam n - 3 / 2 ≤ t2 := by simp only [t2, hd2_cast]; linarith only [hfl_le]
  have ht2_pos : 0 ≤ t2 := by
    have h1 : 1 / 2 - δ ≥ 1 / 4 := by linarith only [min_le_right (ε / 4) (1 / 4)]
    have hS_ge6 : 6 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [show (6 : ℝ) = Real.sqrt (6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have he : Real.exp 1 ≤ (n : ℝ) := by
          have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h2 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
      have h2 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
      nlinarith
    have hs_ge : (3 : ℝ) / 2 ≤ sParam n := by nlinarith only [h1, hS_ge6, hs_lo]
    linarith only [hs_ge, ht2_ge]
  have ht2_abs : |t2| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [abs_of_nonneg ht2_pos]
    have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
    nlinarith only [ht2_le, hs_hi, hδ14, hS_pos]
  have hloc2 := hloc n hnN0 d2 hℓ_lt ht2_abs
  have herr2 := (abs_le.mp hloc2).1
  have hlog_lb : (1 - ε) * (RParam n / (2 : ℝ) ^ n) ≤ Real.log (A_nd n d2 / (2 : ℝ) ^ n) := by
    have hsub : 2 * sParam n / (n : ℝ) - 1 / (2 * (n : ℝ)) ≤
        2 * (sParam n) ^ 2 / (n : ℝ) - 2 * t2 ^ 2 / (n : ℝ) := by
      have hsq : t2 ^ 2 ≤ (sParam n - 1 / 2) ^ 2 := by nlinarith only [ht2_pos, ht2_le]
      have hnum : 2 * sParam n - 1 / 2 ≤ 2 * (sParam n) ^ 2 - 2 * t2 ^ 2 := by nlinarith only [hsq]
      have hdiv_le := div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)
      rw [sub_div, sub_div] at hdiv_le
      have hhalf : (1 / 2 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by ring
      rw [hhalf] at hdiv_le
      linarith only [hdiv_le]
    have hs_div : (1 - 2 * δ) * (RParam n / (2 : ℝ) ^ n) ≤ 2 * sParam n / (n : ℝ) := by
      rw [hR_div_N, hR_div_N_eq]
      have h1 := div_le_div_of_nonneg_right (by linarith only [hs_lo] : (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * sParam n) (le_of_lt hn_pos)
      rwa [mul_div_assoc] at h1
    have h12n : 1 / (2 * (n : ℝ)) ≤ (δ / 2) * (RParam n / (2 : ℝ) ^ n) := by
      rw [hR_div_N, hR_div_N_eq]
      have hS_ge_inv : 1 / δ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        calc 1 / δ = Real.sqrt ((1 / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hSbig
      have hmul : 1 ≤ δ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have := (div_le_iff₀ hδ).mp hS_ge_inv; linarith only [this]
      have hdiv_le := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have hrew : δ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (2 * (n : ℝ)) =
          (δ / 2) * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) := by ring
      linarith only [hdiv_le, hrew]
    dsimp only [localErr] at herr2
    change -(K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ≤
        Real.log (A_nd n d2 / (2 : ℝ) ^ n) - (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) +
        2 * t2 ^ 2 / (n : ℝ) at herr2
    have hδ1 : δ ≤ ε / 4 := min_le_left _ _
    have hRN_nn : 0 ≤ RParam n / (2 : ℝ) ^ n := by rw [hR_div_N]; positivity
    have hcomb : (1 - ε) * (RParam n / (2 : ℝ) ^ n) ≤
        (1 - 2 * δ) * (RParam n / (2 : ℝ) ^ n) - (δ / 2) * (RParam n / (2 : ℝ) ^ n) -
          (δ / 2) * (RParam n / (2 : ℝ) ^ n) := by
      have : (1 - 2 * δ) * (RParam n / (2 : ℝ) ^ n) - (δ / 2) * (RParam n / (2 : ℝ) ^ n) -
          (δ / 2) * (RParam n / (2 : ℝ) ^ n) = (1 - 3 * δ) * (RParam n / (2 : ℝ) ^ n) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith only [hδ1, hδ]) hRN_nn
    linarith only [herr2, hs_sq, hsub, hs_div, h12n, hErr_le, hcomb]
  have hA_pos : 0 < A_nd n d2 / (2 : ℝ) ^ n := by
    rw [A_nd_eq (by omega)]
    have : 0 < Nat.choose (n - 1) d2 := Nat.choose_pos (by omega)
    positivity
  have hexp_lb : 1 + (1 - ε) * (RParam n / (2 : ℝ) ^ n) ≤ A_nd n d2 / (2 : ℝ) ^ n := by
    calc 1 + (1 - ε) * (RParam n / (2 : ℝ) ^ n)
        ≤ Real.exp ((1 - ε) * (RParam n / (2 : ℝ) ^ n)) := by
          linarith [Real.add_one_le_exp ((1 - ε) * (RParam n / (2 : ℝ) ^ n))]
      _ ≤ Real.exp (Real.log (A_nd n d2 / (2 : ℝ) ^ n)) := Real.exp_le_exp.mpr hlog_lb
      _ = A_nd n d2 / (2 : ℝ) ^ n := Real.exp_log hA_pos
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_right hexp_lb (le_of_lt h2n_pos)
  have h1 : A_nd n d2 / (2 : ℝ) ^ n * (2 : ℝ) ^ n = A_nd n d2 := div_mul_cancel₀ _ (ne_of_gt h2n_pos)
  have h2 : (1 + (1 - ε) * (RParam n / (2 : ℝ) ^ n)) * (2 : ℝ) ^ n = (2 : ℝ) ^ n + (1 - ε) * RParam n := by
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt h2n_pos)]
  linarith only [hmul, h1, h2]

/-- **Rounding bounds (2.4)** (`eq:round`): for every `ε > 0`, eventually as `n → ∞`,
`A_{n, ℓ_n - 1} ≤ 2^n - (1 - ε) R_n` and `A_{n, ℓ_n + 1} ≥ 2^n + (1 - ε) R_n`. -/
theorem rounding_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      A_nd n (lowerDeg n - 1) ≤ (2 : ℝ) ^ n - (1 - ε) * RParam n ∧
      (2 : ℝ) ^ n + (1 - ε) * RParam n ≤ A_nd n (lowerDeg n + 1) :=
  (rounding_bound_sub_one ε hε).and (rounding_bound_add_one ε hε)

/-- Elementary comparison `sParam n * m_{n, ℓ_n - 1} ≤ A_{n, ℓ_n - 1}` whenever `1 ≤ ℓ_n`. -/
lemma sParam_mul_m_nd_le_A_nd {n : ℕ} (hℓ : 1 ≤ lowerDeg n) (hsnn : 0 ≤ (n : ℝ) / 2 - sParam n) :
    sParam n * (m_nd n (lowerDeg n - 1) : ℝ) ≤ A_nd n (lowerDeg n - 1) := by
  unfold m_nd A_nd
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_range] at hj
  have hfl : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := Nat.floor_le hsnn
  have hjle : (j : ℝ) ≤ (lowerDeg n : ℝ) - 1 := by
    have : j + 1 ≤ lowerDeg n := by omega
    have hcast : (j : ℝ) + 1 ≤ (lowerDeg n : ℝ) := by exact_mod_cast this
    linarith
  have hdiff : sParam n ≤ (n : ℝ) / 2 - (j : ℝ) := by linarith
  have hch : (0 : ℝ) ≤ (Nat.choose n j : ℝ) := by positivity
  nlinarith

/-- `m_{n, ℓ_n - 1} / R_n → 0` as `n → ∞`. -/
lemma tendsto_m_nd_div_RParam :
    Filter.Tendsto (fun n : ℕ => (m_nd n (lowerDeg n - 1) : ℝ) / RParam n)
      Filter.atTop (nhds 0) := by
  have hinv_log : Filter.Tendsto (fun n : ℕ => 4 / Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop ht
  refine squeeze_zero' ?_ ?_ hinv_log
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hR : 0 ≤ RParam n := by
      unfold RParam
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    positivity
  · have hs_ev : ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 4 : ℝ) < sParam n / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have ht := tendsto_sParam_div
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨N, hN⟩ := ht (1 / 4) (by norm_num)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [Real.dist_eq, abs_lt] at this
      linarith
    filter_upwards [hs_ev, rounding_bound_sub_one (1 / 2) (by norm_num),
      Filter.eventually_ge_atTop 40] with n hs hA hn40
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hS_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos)
    have hR_pos : 0 < RParam n := by unfold RParam; positivity
    have hs_pos : (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < sParam n :=
      (lt_div_iff₀ hS_pos).mp hs
    have hA_le : A_nd n (lowerDeg n - 1) ≤ (2 : ℝ) ^ n := by linarith
    have hsnn : 0 ≤ (n : ℝ) / 2 - sParam n := by
      have h8pi : 1 ≤ 8 * Real.pi := by have := Real.pi_gt_three; linarith
      have hlog_le : Real.log ((n : ℝ) / (8 * Real.pi)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (div_le_self (by positivity) h8pi)
      have hlog_lt_n : Real.log (n : ℝ) ≤ (n : ℝ) := le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith)
      have harg : (n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hs_le : sParam n ≤ (n : ℝ) / 2 := by
        unfold sParam
        have hsq : Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi))) ≤ (n : ℝ) := by
          calc Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)))
              ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt harg
            _ = (n : ℝ) := Real.sqrt_sq (by positivity)
        linarith
      linarith
    have hℓ : 1 ≤ lowerDeg n := by
      unfold lowerDeg
      apply Nat.le_floor
      have hlog_le : Real.log ((n : ℝ) / (8 * Real.pi)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (div_le_self (by positivity) (by have := Real.pi_gt_three; linarith))
      have hlog_lt : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
        have h8 : Real.log ((n : ℝ) / 8) ≤ (n : ℝ) / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h8e : Real.log (n : ℝ) = Real.log ((n : ℝ) / 8) + Real.log 8 := by
          rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
        have hlog8 : Real.log 8 < 3 := by
          have : (8 : ℝ) < Real.exp 3 := by
            have he : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
            have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
            nlinarith
          calc Real.log 8 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) this
            _ = 3 := Real.log_exp 3
        have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
        linarith
      have harg_le : (n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)) ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
      have hs_le : sParam n ≤ (n : ℝ) / 4 := by
        unfold sParam
        have hsq : Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi))) ≤ (n : ℝ) / 2 := by
          calc Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)))
              ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt harg_le
            _ = (n : ℝ) / 2 := Real.sqrt_sq (by positivity)
        linarith
      have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
      linarith
    have hsR : (1 / 4 : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ n ≤ sParam n * RParam n := by
      have hprod : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
          Real.log (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hid : (n : ℝ) * Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by
          have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos; field_simp
        rw [hid, Real.sqrt_sq (le_of_lt hlog_pos)]
      unfold RParam
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hs_pos) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
      calc (1 / 4 : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ n
          = (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) *
              ((2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
            calc (1 / 4 : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ n
                = (1 / 4 : ℝ) * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) *
                    Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) * (2 : ℝ) ^ n := by rw [hprod]
              _ = (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) *
                    ((2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by ring
        _ ≤ sParam n * ((2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := hmul
    rw [div_le_div_iff₀ hR_pos hlog_pos]
    have hsm : sParam n * (m_nd n (lowerDeg n - 1) : ℝ) ≤ (2 : ℝ) ^ n :=
      le_trans (sParam_mul_m_nd_le_A_nd hℓ hsnn) hA_le
    have h1 : (m_nd n (lowerDeg n - 1) : ℝ) * (sParam n * Real.log (n : ℝ)) ≤
        (2 : ℝ) ^ n * Real.log (n : ℝ) := by nlinarith
    have h2 : (2 : ℝ) ^ n * Real.log (n : ℝ) ≤ 4 * (sParam n * RParam n) := by linarith
    have hs_pos' : 0 < sParam n := by linarith
    nlinarith

/-- **Proposition 2.1 (Section 2.3)**:
for every fixed `0 < γ < 1` and `ε > 0`, eventually as `n → ∞`,
`Pr(|[f]_r| ≥ 2^{γ R_n} for all 0 ≤ r < ℓ_n) ≥ 1 - 2^{-(1 - γ - ε) R_n}`. -/
theorem proposition_many (γ : ℝ) (hγ0 : 0 < γ) (_hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - (2 : ℝ) ^ (-((1 - γ - ε) * RParam n)) ≤
        ((Finset.univ.filter (fun f : BoolFun n =>
          ∀ r < lowerDeg n, (2 : ℝ) ^ (γ * RParam n) ≤ ((chowClass r f).card : ℝ))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) := by
  have hm_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (m_nd n (lowerDeg n - 1) : ℝ) / RParam n ≤ min (ε / 16) ((ε / 16) ^ 2) := by
    have ht := tendsto_m_nd_div_RParam
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (min (ε / 16) ((ε / 16) ^ 2)) (lt_min (by positivity) (by positivity))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    linarith
  have hR_big : ∀ᶠ n : ℕ in Filter.atTop, 4 / ε ≤ RParam n := by
    rw [Filter.eventually_atTop]
    refine ⟨max 4 (Nat.ceil (4 / ε)), fun n hn => ?_⟩
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have h2n_ge : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
      have hnat : n ^ 2 ≤ 2 ^ n := by
        clear hlog1 hn
        induction n, hn4 using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
          have h1 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          linarith
      exact_mod_cast hnat
    have hsqrt_ge : 1 / (n : ℝ) ≤ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 : (1 / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / (n : ℝ) := by
        rw [div_pow, one_pow]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        nlinarith
      calc 1 / (n : ℝ) = Real.sqrt ((1 / (n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := Real.sqrt_le_sqrt h1
    have hR_ge_n : (n : ℝ) ≤ RParam n := by
      unfold RParam
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (n : ℝ) = (n : ℝ) ^ 2 * (1 / (n : ℝ)) := by field_simp
        _ ≤ (2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul h2n_ge hsqrt_ge (by positivity) (by positivity)
    exact le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast le_trans (le_max_right _ _) hn) hR_ge_n)
  filter_upwards [rounding_bound_sub_one (ε / 4) (by positivity), hm_ev, hR_big,
    Filter.eventually_ge_atTop 40] with n hA hm hR hn40
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hR_pos : 0 < RParam n := by unfold RParam; positivity
  set R := RParam n
  set d := lowerDeg n - 1
  set m := m_nd n d
  have hℓ_le : (lowerDeg n : ℝ) ≤ (n : ℝ) / 2 - sParam n := by
    apply Nat.floor_le
    have hlog_lt : Real.log ((n : ℝ) / (8 * Real.pi)) ≤ (n : ℝ) :=
      le_trans (Real.log_le_log (by positivity) (div_le_self (by positivity) (by have := Real.pi_gt_three; linarith)))
        (le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith))
    have hs_le : sParam n ≤ (n : ℝ) / 2 := by
      unfold sParam
      have hsq : Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi))) ≤ (n : ℝ) := by
        calc Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)))
            ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq (by positivity)
      linarith
    linarith
  have hd_lt : 2 * d < n := by
    have hs_pos : 0 < sParam n := by
      unfold sParam
      apply mul_pos (by norm_num)
      apply Real.sqrt_pos.mpr
      apply mul_pos (by positivity)
      apply Real.log_pos
      rw [one_lt_div (by positivity)]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
      linarith
    have h2l : (2 : ℝ) * (lowerDeg n : ℝ) < (n : ℝ) := by linarith
    have h2l_nat : 2 * lowerDeg n < n := by exact_mod_cast h2l
    omega
  have hcompl : 1 - ((Finset.univ.filter (fun f : BoolFun n =>
      ((chowClass d f).card : ℝ) < (2 : ℝ) ^ (γ * R))).card : ℝ) / (Fintype.card (BoolFun n) : ℝ) ≤
      ((Finset.univ.filter (fun f : BoolFun n =>
        ∀ r < lowerDeg n, (2 : ℝ) ^ (γ * R) ≤ ((chowClass r f).card : ℝ))).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) := by
    have hsub : Finset.univ.filter (fun f : BoolFun n =>
        (2 : ℝ) ^ (γ * R) ≤ ((chowClass d f).card : ℝ)) ⊆
        Finset.univ.filter (fun f : BoolFun n =>
          ∀ r < lowerDeg n, (2 : ℝ) ^ (γ * R) ≤ ((chowClass r f).card : ℝ)) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro r hr
      have hrd : r ≤ d := by omega
      have hcl : chowClass d f ⊆ chowClass r f := by
        intro g hg
        simp only [chowClass, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        intro S hS
        exact hg S (le_trans hS hrd)
      exact le_trans hf (Nat.cast_le.mpr (Finset.card_le_card hcl))
    have hpart : (Finset.univ.filter (fun f : BoolFun n =>
        ((chowClass d f).card : ℝ) < (2 : ℝ) ^ (γ * R))).card +
        (Finset.univ.filter (fun f : BoolFun n =>
        (2 : ℝ) ^ (γ * R) ≤ ((chowClass d f).card : ℝ))).card = Fintype.card (BoolFun n) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun f : BoolFun n => ((chowClass d f).card : ℝ) < (2 : ℝ) ^ (γ * R)))
          (Finset.univ.filter (fun f : BoolFun n => (2 : ℝ) ^ (γ * R) ≤ ((chowClass d f).card : ℝ))) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
        linarith
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : Finset.univ.filter (fun f : BoolFun n => ((chowClass d f).card : ℝ) < (2 : ℝ) ^ (γ * R)) ∪
          Finset.univ.filter (fun f : BoolFun n => (2 : ℝ) ^ (γ * R) ≤ ((chowClass d f).card : ℝ)) = Finset.univ := by
        ext f
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge _ _
      rw [hunion, Finset.card_univ]
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := card_boolFun_pos n
    have hle_cast : ((Finset.univ.filter (fun f : BoolFun n =>
        (2 : ℝ) ^ (γ * R) ≤ ((chowClass d f).card : ℝ))).card : ℝ) ≤
        ((Finset.univ.filter (fun f : BoolFun n =>
          ∀ r < lowerDeg n, (2 : ℝ) ^ (γ * R) ≤ ((chowClass r f).card : ℝ))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hpart_r : ((Finset.univ.filter (fun f : BoolFun n =>
        ((chowClass d f).card : ℝ) < (2 : ℝ) ^ (γ * R))).card : ℝ) +
        ((Finset.univ.filter (fun f : BoolFun n =>
        (2 : ℝ) ^ (γ * R) ≤ ((chowClass d f).card : ℝ))).card : ℝ) = (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast hpart
    rw [sub_le_iff_le_add, ← add_div, one_le_div hcard_pos]
    linarith
  have hprob := prob_small_chowClass_le hd_lt R ((2 : ℝ) ^ (γ * R)) hR_pos (by positivity)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hm_le1 : (m : ℝ) ≤ (ε / 16) * R := (div_le_iff₀ hR_pos).mp (le_trans hm (min_le_left _ _))
  have hsqrt_m : Real.sqrt (R * (m : ℝ)) ≤ (ε / 16) * R := by
    have h1 : (m : ℝ) ≤ (ε / 16) ^ 2 * R := (div_le_iff₀ hR_pos).mp (le_trans hm (min_le_right _ _))
    have h2 : R * (m : ℝ) ≤ ((ε / 16) * R) ^ 2 := by nlinarith
    calc Real.sqrt (R * (m : ℝ)) ≤ Real.sqrt (((ε / 16) * R) ^ 2) := Real.sqrt_le_sqrt h2
      _ = (ε / 16) * R := Real.sqrt_sq (by positivity)
  have hterm1 : ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) *
      (2 : ℝ) ^ (γ * R)) / (2 : ℝ) ^ (2 ^ n) ≤ (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) := by
    have h3_le : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * (m : ℝ)) := by
      rw [← Real.rpow_natCast (3 : ℝ) m, show (2 : ℝ) ^ (2 * (m : ℝ)) = ((2 : ℝ) ^ (2 : ℝ)) ^ (m : ℝ) by
        rw [← Real.rpow_mul (by norm_num)]]
      apply Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    have hexp_le : Real.exp (2 * Real.sqrt (R * (m : ℝ))) ≤ (2 : ℝ) ^ (4 * Real.sqrt (R * (m : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ Real.sqrt (R * (m : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have hpow2n : ((2 : ℝ) ^ (2 ^ n)) = (2 : ℝ) ^ ((2 : ℝ) ^ n) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n)]; push_cast; rfl
    calc ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) *
            (2 : ℝ) ^ (γ * R)) / (2 : ℝ) ^ (2 ^ n)
        ≤ ((2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ (A_nd n d) * (2 : ℝ) ^ (4 * Real.sqrt (R * (m : ℝ))) *
            (2 : ℝ) ^ (γ * R)) / (2 : ℝ) ^ ((2 : ℝ) ^ n) := by
          rw [hpow2n]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hmul1 := mul_le_mul_of_nonneg_right h3_le (by positivity : 0 ≤ (2 : ℝ) ^ (A_nd n d))
          have hmul2 := mul_le_mul hmul1 hexp_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hmul2 (by positivity)
      _ = (2 : ℝ) ^ (2 * (m : ℝ) + A_nd n d + 4 * Real.sqrt (R * (m : ℝ)) + γ * R - (2 : ℝ) ^ n) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith [hA, hm_le1, hsqrt_m]
  have hterm2 : (2 : ℝ) ^ m * Real.exp (-2 * R) ≤ (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) := by
    have hexp : Real.exp (-2 * R) ≤ (2 : ℝ) ^ (-2 * R) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc (2 : ℝ) ^ m * Real.exp (-2 * R)
        ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-2 * R) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 : ℝ) ^ ((m : ℝ) + (-2 * R)) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith [hm_le1, hγ0, hε, hR_pos]
  have hsum_le : (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) + (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) ≤
      (2 : ℝ) ^ (-((1 - γ - ε) * R)) := by
    have h2eq : (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) + (2 : ℝ) ^ (-((1 - γ - 3 * ε / 4) * R)) =
        (2 : ℝ) ^ ((1 : ℝ) + -((1 - γ - 3 * ε / 4) * R)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    rw [h2eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : (1 : ℝ) ≤ (ε / 4) * R := by
      have := (div_le_iff₀ hε).mp hR
      linarith
    linarith
  linarith [hcompl, hprob, hterm1, hterm2, hsum_le]

/-- **Lower bound of Theorem 1 (Section 2.3)**:
for uniformly random `f ∈ BoolFun n`, `Pr(D_B(f) ≥ ℓ_n) → 1` as `n → ∞`. -/
theorem tendsto_prob_detDeg_ge_lowerDeg :
    Filter.Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      Filter.atTop (nhds 1) := by
  have hpm := proposition_many (1 / 2) (by norm_num) (by norm_num) (1 / 4) (by norm_num)
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      1 - (2 : ℝ) ^ (-((1 / 4 : ℝ) * RParam n)) ≤
        ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) /
          (Fintype.card (BoolFun n) : ℝ) := by
    filter_upwards [hpm, Filter.eventually_ge_atTop 4] with n hn hn4
    have hR_pos : 0 < RParam n := by
      unfold RParam
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    have hsub : Finset.univ.filter (fun f : BoolFun n =>
        ∀ r < lowerDeg n, (2 : ℝ) ^ ((1 / 2 : ℝ) * RParam n) ≤ ((chowClass r f).card : ℝ)) ⊆
        Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      by_contra hlt
      push Not at hlt
      have hcard_ge := hf (detDeg f) hlt
      have hdet : IsDeterminedAt (detDeg f) f := detDeg_spec f
      have hcard1 : (chowClass (detDeg f) f).card = 1 :=
        card_chowClass_eq_one_iff.mpr hdet
      rw [hcard1, Nat.cast_one] at hcard_ge
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) * RParam n) :=
        Real.one_lt_rpow (by norm_num) (by positivity)
      linarith
    have hle_prob : ((Finset.univ.filter (fun f : BoolFun n =>
        ∀ r < lowerDeg n, (2 : ℝ) ^ ((1 / 2 : ℝ) * RParam n) ≤ ((chowClass r f).card : ℝ))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) ≤
        ((Finset.univ.filter (fun f : BoolFun n => lowerDeg n ≤ detDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (le_of_lt (card_boolFun_pos n))
    have hconst : (1 - (1 / 2 : ℝ) - 1 / 4) = 1 / 4 := by norm_num
    rw [hconst] at hn
    linarith
  have ht_exp : Filter.Tendsto (fun n : ℕ => 1 - (2 : ℝ) ^ (-((1 / 4 : ℝ) * RParam n)))
      Filter.atTop (nhds 1) := by
    have hR_top : Filter.Tendsto RParam Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨max 4 (Nat.ceil b), fun n hn => ?_⟩
      have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have he : Real.exp 1 ≤ (n : ℝ) := by
          have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
      have h2n_ge : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
        have hnat : n ^ 2 ≤ 2 ^ n := by
          clear hlog1 hn
          induction n, hn4 using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
            have h1 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
            have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            linarith
        exact_mod_cast hnat
      have hsqrt_ge : 1 / (n : ℝ) ≤ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 : (1 / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / (n : ℝ) := by
          rw [div_pow, one_pow]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          nlinarith
        calc 1 / (n : ℝ) = Real.sqrt ((1 / (n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := Real.sqrt_le_sqrt h1
      have hR_ge_n : (n : ℝ) ≤ RParam n := by
        unfold RParam
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        calc (n : ℝ) = (n : ℝ) ^ 2 * (1 / (n : ℝ)) := by field_simp
          _ ≤ (2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
              mul_le_mul h2n_ge hsqrt_ge (by positivity) (by positivity)
      exact le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast le_trans (le_max_right _ _) hn) hR_ge_n)
    have hpow0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((1 / 4 : ℝ) * RParam n)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log 2 * (-((1 / 4 : ℝ) * x))))
          Filter.atTop (nhds 0) := by
        apply Real.tendsto_exp_atBot.comp
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hneg : Filter.Tendsto (fun x : ℝ => -(Real.log 2 * (1 / 4 : ℝ)) * x)
            Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
        refine hneg.congr (fun x => by ring)
      have h2 := h1.comp hR_top
      refine h2.congr (fun n => ?_)
      simp only [Function.comp_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa using tendsto_const_nhds.sub hpow0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_exp tendsto_const_nhds hbound ?_
  filter_upwards with n
  rw [div_le_one (card_boolFun_pos n)]
  exact_mod_cast Finset.card_filter_le _ _

end Anthony2026
