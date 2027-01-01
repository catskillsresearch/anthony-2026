module

public import Anthony2026.SymmetryAmplification

/-!
# Unconditional Proof of `LowDegreeShellDecayHypothesis` and `WreathBourgainKalaiHypothesis`

This module proves `LowDegreeShellDecayHypothesis` unconditionally for `c = 1 / 40`,
closing the Bourgain–Kalai (1997) symmetry-amplification leaf and completing the
unconditional formalization of Anthony's threshold-degree theorem (`arXiv:2610.15057v2`)
and Corollary 1.1 (`arXiv:2612.47375v1`).
-/

@[expose] public section

open Filter Topology BigOperators

namespace Anthony2026

/-! ## Section 1: Degree-`D` Hypercontractivity and Exchanging Max & Expectation -/

lemma biasedWeight_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] (u : ℝ) :
    ∑ U : Finset α, biasedWeight u U = 1 := by
  have h : (∑ U : Finset α, biasedWeight u U) = biasedExpect α u (fun _ => 1) := by
    unfold biasedExpect; simp
  rw [h]
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  rw [biasedExpect_congr_equiv e u (fun _ => 1)]
  clear h e
  induction Fintype.card α with
  | zero => rw [biasedExpect_zero]
  | succ m ih =>
    rw [biasedExpect_succ]
    simp only [ih, mul_one]
    ring

lemma biasedExpect_nonneg {α : Type*} [Fintype α] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {f : Finset α → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ biasedExpect α u f :=
  Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0 hu1 U) (hf U)

lemma biasedExpect_mono {α : Type*} [Fintype α] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {f g : Finset α → ℝ} (hfg : ∀ U, f U ≤ g U) :
    biasedExpect α u f ≤ biasedExpect α u g :=
  Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hfg U) (biasedWeight_nonneg hu0 hu1 U)

lemma biasedExpect_sq_le_of_cauchy {α : Type*} [Fintype α] [DecidableEq α] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (f : Finset α → ℝ) :
    (biasedExpect α u f) ^ 2 ≤ biasedExpect α u (fun U => (f U) ^ 2) := by
  have hones : biasedExpect α u (fun _ => (1 : ℝ) ^ 2) = 1 := by
    simp only [one_pow]
    have : biasedExpect α u (fun _ => (1 : ℝ)) = ∑ U : Finset α, biasedWeight u U := by
      unfold biasedExpect; simp
    rw [this, biasedWeight_sum_eq_one]
  have hnn : 0 ≤ biasedExpect α u (fun U => (f U) ^ 2) :=
    biasedExpect_nonneg hu0 hu1 fun _ => sq_nonneg _
  have hsq := sq_le_sq.mpr (show |biasedExpect α u f| ≤ |Real.sqrt (biasedExpect α u (fun U => (f U) ^ 2))| by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 := biasedExpect_mul_le_sqrt hu0 hu1 (fun U => |f U|) (fun _ => 1)
    simp only [mul_one, sq_abs] at h2
    rw [hones, Real.sqrt_one, mul_one] at h2
    have habs : |biasedExpect α u f| ≤ biasedExpect α u (fun U => |f U|) := by
      unfold biasedExpect
      calc |∑ U : Finset α, biasedWeight u U * f U|
          ≤ ∑ U : Finset α, |biasedWeight u U * f U| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ U : Finset α, biasedWeight u U * |f U| := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [abs_mul, abs_of_nonneg (biasedWeight_nonneg hu0 hu1 U)]
    exact habs.trans h2)
  rwa [Real.sq_sqrt hnn] at hsq

lemma biasedFourier_linear_comb {α : Type*} [Fintype α] [DecidableEq α]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (c : Finset α → ℝ) (S : Finset α) :
    biasedFourier α u (fun U => ∑ T : Finset α, c T * biasedChar u T U) S = c S := by
  unfold biasedFourier biasedExpect
  have h : ∑ U : Finset α, biasedWeight u U *
      ((∑ T : Finset α, c T * biasedChar u T U) * biasedChar u S U) =
      ∑ T : Finset α, c T * biasedExpect α u (fun U => biasedChar u T U * biasedChar u S U) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold biasedExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [h]
  have h1 : ∀ T : Finset α, c T * biasedExpect α u (fun U => biasedChar u T U * biasedChar u S U) =
      if T = S then c S else 0 := by
    intro T
    rw [biasedExpect_char_mul_char hu0 hu1 T S]
    split_ifs with hTS
    · subst hTS; ring
    · ring
  simp_rw [h1]
  simp

/-- **Degree-`D` `(2, 4)` hypercontractivity**: for `u ∈ [1/4, 3/4]`, if `h` has Fourier
    support on sets of cardinality `≤ D`, then `E_u[h^4] ≤ 16^D · (E_u[h^2])^2`. -/
lemma biased_hypercontractive_deg_le {α : Type*} [Fintype α] [DecidableEq α]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (D : ℕ) (h : Finset α → ℝ)
    (hdeg : ∀ R : Finset α, D < R.card → biasedFourier α u h R = 0) :
    biasedExpect α u (fun z => (h z) ^ 4) ≤
      (16 : ℝ) ^ D * (biasedExpect α u (fun z => (h z) ^ 2)) ^ 2 := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  let htil : Finset α → ℝ := fun z =>
    ∑ R : Finset α, (2 : ℝ) ^ R.card * biasedFourier α u h R * biasedChar u R z
  have hnoise : ∀ z, biasedNoiseOp α u (1 / 2) htil z = h z := by
    intro z
    rw [biasedFourier_expansion hu0 hu1 h z]
    unfold biasedNoiseOp
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [biasedFourier_linear_comb hu0 hu1]
    have hpow : (1 / 2 : ℝ) ^ R.card * (2 : ℝ) ^ R.card = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ R.card * ((2 : ℝ) ^ R.card * biasedFourier α u h R) * biasedChar u R z
        = ((1 / 2 : ℝ) ^ R.card * (2 : ℝ) ^ R.card) * biasedFourier α u h R * biasedChar u R z := by ring
      _ = biasedFourier α u h R * biasedChar u R z := by rw [hpow, one_mul]
  have hhyp := biased_hypercontractive_two_four hu htil
  simp_rw [hnoise] at hhyp
  have hL2 : biasedExpect α u (fun z => (htil z) ^ 2) ≤
      (4 : ℝ) ^ D * biasedExpect α u (fun z => (h z) ^ 2) := by
    rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1, biasedExpect_sq_eq_sum_fourier_sq hu0 hu1,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [biasedFourier_linear_comb hu0 hu1]
    by_cases hR : R.card ≤ D
    · have h4 : ((2 : ℝ) ^ R.card) ^ 2 ≤ (4 : ℝ) ^ D := by
        calc ((2 : ℝ) ^ R.card) ^ 2 = (4 : ℝ) ^ R.card := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ (4 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hR
      calc ((2 : ℝ) ^ R.card * biasedFourier α u h R) ^ 2
          = ((2 : ℝ) ^ R.card) ^ 2 * (biasedFourier α u h R) ^ 2 := by ring
        _ ≤ (4 : ℝ) ^ D * (biasedFourier α u h R) ^ 2 :=
            mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    · rw [hdeg R (Nat.lt_of_not_ge hR)]; simp
  have hnn : 0 ≤ biasedExpect α u (fun z => (htil z) ^ 2) :=
    biasedExpect_nonneg hu0.le hu1.le fun _ => sq_nonneg _
  calc biasedExpect α u (fun z => (h z) ^ 4)
      ≤ (biasedExpect α u (fun z => (htil z) ^ 2)) ^ 2 := hhyp
    _ ≤ ((4 : ℝ) ^ D * biasedExpect α u (fun z => (h z) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hnn hL2 2
    _ = (16 : ℝ) ^ D * (biasedExpect α u (fun z => (h z) ^ 2)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm D 2, pow_mul]; norm_num

/-- **Exchanging maximum and expectation (KKLMS Lemma 3.5)**:
    for any nonempty finite family `{h_S}_{S ∈ F}` of degree-`≤ D` functions on `α`
    and `u ∈ [1/4, 3/4]`:
    `(E_z[max_{S ∈ F} |h_S(z)|])^4 ≤ 16^D · (max_{S ∈ F} E_z[h_S^2]) · (∑_{S ∈ F} E_z[h_S^2])`. -/
lemma biased_expect_max_abs_pow_four_le {α ι : Type*} [Fintype α] [DecidableEq α]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (D : ℕ)
    (F : Finset ι) (hne : F.Nonempty) (h : ι → Finset α → ℝ)
    (hdeg : ∀ S ∈ F, ∀ R : Finset α, D < R.card → biasedFourier α u (h S) R = 0) :
    (biasedExpect α u (fun z => F.sup' hne (fun S => |h S z|))) ^ 4 ≤
      (16 : ℝ) ^ D *
        (F.sup' hne (fun S => biasedExpect α u (fun z => (h S z) ^ 2))) *
        (∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 2)) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u ≤ 1 := by linarith [hu.2]
  let M : Finset α → ℝ := fun z => F.sup' hne (fun S => |h S z|)
  have hstep1 : (biasedExpect α u M) ^ 4 ≤ biasedExpect α u (fun z => (M z) ^ 4) := by
    have h1 := biasedExpect_sq_le_of_cauchy hu0 hu1 M
    have h2 := biasedExpect_sq_le_of_cauchy hu0 hu1 (fun z => (M z) ^ 2)
    have h1_nn : 0 ≤ (biasedExpect α u M) ^ 2 := sq_nonneg _
    calc (biasedExpect α u M) ^ 4
        = ((biasedExpect α u M) ^ 2) ^ 2 := by ring
      _ ≤ (biasedExpect α u (fun z => (M z) ^ 2)) ^ 2 := pow_le_pow_left₀ h1_nn h1 2
      _ ≤ biasedExpect α u (fun z => ((M z) ^ 2) ^ 2) := h2
      _ = biasedExpect α u (fun z => (M z) ^ 4) := by
          refine Finset.sum_congr rfl fun z _ => by ring
  have hstep2 : biasedExpect α u (fun z => (M z) ^ 4) ≤
      ∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 4) := by
    have hpt : ∀ z, (M z) ^ 4 ≤ ∑ S ∈ F, (h S z) ^ 4 := by
      intro z
      have hM_nn : 0 ≤ M z := by
        obtain ⟨S₀, hS₀⟩ := hne
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun S => |h S z|) hS₀)
      have hle4 : M z ≤ (∑ S ∈ F, (h S z) ^ 4) ^ ((1 : ℝ) / 4) := by
        refine Finset.sup'_le hne _ fun S hS => ?_
        have h1 : |h S z| ^ 4 ≤ ∑ S' ∈ F, (h S' z) ^ 4 := by
          have hpow : |h S z| ^ 4 = (h S z) ^ 4 := by
            calc |h S z| ^ 4 = (|h S z| ^ 2) ^ 2 := by ring
              _ = ((h S z) ^ 2) ^ 2 := by rw [sq_abs]
              _ = (h S z) ^ 4 := by ring
          rw [hpow]
          exact Finset.single_le_sum (f := fun S' => (h S' z) ^ 4) (fun S' _ => by positivity) hS
        calc |h S z| = (|h S z| ^ 4) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast |h S z| 4, ← Real.rpow_mul (abs_nonneg _)]; norm_num
          _ ≤ (∑ S' ∈ F, (h S' z) ^ 4) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hsum_nn : 0 ≤ ∑ S ∈ F, (h S z) ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
      calc (M z) ^ 4 ≤ ((∑ S ∈ F, (h S z) ^ 4) ^ ((1 : ℝ) / 4)) ^ 4 :=
            pow_le_pow_left₀ hM_nn hle4 4
        _ = ∑ S ∈ F, (h S z) ^ 4 := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hsum_nn]; norm_num
    calc biasedExpect α u (fun z => (M z) ^ 4)
        ≤ biasedExpect α u (fun z => ∑ S ∈ F, (h S z) ^ 4) := biasedExpect_mono hu0 hu1 hpt
      _ = ∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 4) := by
          unfold biasedExpect
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
  have hstep3 : ∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 4) ≤
      (16 : ℝ) ^ D *
        (F.sup' hne (fun S => biasedExpect α u (fun z => (h S z) ^ 2))) *
        (∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 2)) := by
    calc ∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 4)
        ≤ ∑ S ∈ F, (16 : ℝ) ^ D * (biasedExpect α u (fun z => (h S z) ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun S hS => biased_hypercontractive_deg_le hu D (h S) (hdeg S hS)
      _ = (16 : ℝ) ^ D * ∑ S ∈ F, (biasedExpect α u (fun z => (h S z) ^ 2)) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ (16 : ℝ) ^ D * ∑ S ∈ F,
            (F.sup' hne (fun S' => biasedExpect α u (fun z => (h S' z) ^ 2))) *
              biasedExpect α u (fun z => (h S z) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun S' => biasedExpect α u (fun z => (h S' z) ^ 2)) hS)
            (biasedExpect_nonneg hu0 hu1 fun _ => sq_nonneg _)
      _ = (16 : ℝ) ^ D *
            (F.sup' hne (fun S => biasedExpect α u (fun z => (h S z) ^ 2))) *
            (∑ S ∈ F, biasedExpect α u (fun z => (h S z) ^ 2)) := by
          rw [← Finset.mul_sum, mul_assoc]
  exact (hstep1.trans hstep2).trans hstep3

/-! ## Section 2: Pointwise Friedgut Heavy/Light Split -/

lemma card_filter_card_eq_powerset_le {β : Type*} [DecidableEq β] (H : Finset β) (s : ℕ) :
    ((H.powerset.filter (fun S => S.card = s)).card : ℝ) ≤ (H.card : ℝ) ^ s := by
  have h1 : (H.powerset.filter (fun S => S.card = s)).card = H.card.choose s := by
    rw [Finset.powersetCard_eq_filter.symm, Finset.card_powersetCard]
  rw [h1]
  have hnat : H.card.choose s ≤ H.card ^ s := by
    calc H.card.choose s ≤ H.card.descFactorial s := by
          rw [Nat.choose_eq_descFactorial_div_factorial]; exact Nat.div_le_self _ _
      _ ≤ H.card ^ s := Nat.descFactorial_le_pow H.card s
  exact_mod_cast hnat

/-- For a `{0, 1}`-valued function `f` and `u ∈ [1/4, 3/4]`:
    `(E_u[|∂_i f|^{4/3}])^{3/4} ≤ 2 · (I_i[f])^{3/4}`. -/
lemma biasedDeriv_L43_le {β : Type*} [Fintype β] [DecidableEq β]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (i : β)
    (f : Finset β → ℝ) (hf : ∀ y, f y = 0 ∨ f y = 1) :
    (biasedExpect β u (fun y => |biasedDeriv u i f y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) ≤
      2 * (biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)) ^ ((3 : ℝ) / 4) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u ≤ 1 := by linarith [hu.2]
  set σ := Real.sqrt (u * (1 - u))
  have hσ_ge : (1 / 4 : ℝ) ≤ σ := by
    have hprod : (1 / 16 : ℝ) ≤ u * (1 - u) := by nlinarith [hu.1, hu.2]
    calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ σ := Real.sqrt_le_sqrt hprod
  have hσ_pos : 0 < σ := by linarith
  have hpt : ∀ y, |biasedDeriv u i f y| ^ ((4 : ℝ) / 3) ≤
      (4 : ℝ) ^ ((2 : ℝ) / 3) * (biasedDeriv u i f y) ^ 2 := by
    intro y
    unfold biasedDeriv
    have hdiff : f (insert i y) - f (y.erase i) = 0 ∨
        f (insert i y) - f (y.erase i) = 1 ∨ f (insert i y) - f (y.erase i) = -1 := by
      rcases hf (insert i y) with h1 | h1 <;> rcases hf (y.erase i) with h2 | h2 <;> simp [h1, h2]
    rcases hdiff with hd | hd | hd
    · simp [hd]
    · rw [hd, mul_one, abs_of_pos hσ_pos]
      have h1 : σ ^ ((4 : ℝ) / 3) = σ ^ (-(2 : ℝ) / 3) * σ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hσ_pos]; norm_num
      rw [h1, Real.rpow_two]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hinv : σ⁻¹ ≤ 4 := (inv_le_comm₀ hσ_pos (by norm_num)).mpr (by linarith)
      calc σ ^ (-(2 : ℝ) / 3) = (σ⁻¹) ^ ((2 : ℝ) / 3) := by
            rw [Real.inv_rpow hσ_pos.le, ← Real.rpow_neg hσ_pos.le]; ring_nf
        _ ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (inv_nonneg.mpr hσ_pos.le) hinv (by norm_num)
    · rw [hd, mul_neg_one, abs_neg, abs_of_pos hσ_pos, neg_sq]
      have h1 : σ ^ ((4 : ℝ) / 3) = σ ^ (-(2 : ℝ) / 3) * σ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hσ_pos]; norm_num
      rw [h1, Real.rpow_two]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hinv : σ⁻¹ ≤ 4 := (inv_le_comm₀ hσ_pos (by norm_num)).mpr (by linarith)
      calc σ ^ (-(2 : ℝ) / 3) = (σ⁻¹) ^ ((2 : ℝ) / 3) := by
            rw [Real.inv_rpow hσ_pos.le, ← Real.rpow_neg hσ_pos.le]; ring_nf
        _ ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (inv_nonneg.mpr hσ_pos.le) hinv (by norm_num)
  have hE_le : biasedExpect β u (fun y => |biasedDeriv u i f y| ^ ((4 : ℝ) / 3)) ≤
      (4 : ℝ) ^ ((2 : ℝ) / 3) * biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2) := by
    calc biasedExpect β u (fun y => |biasedDeriv u i f y| ^ ((4 : ℝ) / 3))
        ≤ biasedExpect β u (fun y => (4 : ℝ) ^ ((2 : ℝ) / 3) * (biasedDeriv u i f y) ^ 2) :=
          biasedExpect_mono hu0 hu1 hpt
      _ = (4 : ℝ) ^ ((2 : ℝ) / 3) * biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2) := by
          unfold biasedExpect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
  have hnn1 : 0 ≤ biasedExpect β u (fun y => |biasedDeriv u i f y| ^ ((4 : ℝ) / 3)) :=
    biasedExpect_nonneg hu0 hu1 fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hnn2 : 0 ≤ biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2) :=
    biasedExpect_nonneg hu0 hu1 fun _ => sq_nonneg _
  calc (biasedExpect β u (fun y => |biasedDeriv u i f y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4)
      ≤ ((4 : ℝ) ^ ((2 : ℝ) / 3) * biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow hnn1 hE_le (by norm_num)
    _ = ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
          (biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)) ^ ((3 : ℝ) / 4) :=
        Real.mul_rpow (by positivity) hnn2
    _ = 2 * (biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num

/-- **Hölder `(4/3, 4)` + degree-`s` hypercontractivity**: for any `g` and any `q`
    of degree `≤ s`, `E_u[g · q] ≤ (E_u[|g|^{4/3}])^{3/4} · 2^s · √(E_u[q^2])`. -/
lemma biasedExpect_mul_le_L43_deg {β : Type*} [Fintype β] [DecidableEq β]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (s : ℕ)
    (g q : Finset β → ℝ) (hq : ∀ R : Finset β, s < R.card → biasedFourier β u q R = 0) :
    biasedExpect β u (fun y => g y * q y) ≤
      (biasedExpect β u (fun y => |g y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
        (2 : ℝ) ^ s * Real.sqrt (biasedExpect β u (fun y => (q y) ^ 2)) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u ≤ 1 := by linarith [hu.2]
  have hconj : (4 / 3 : ℝ).HolderConjugate 4 := by constructor <;> norm_num
  have hH := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Finset β))
    (fun y => (biasedWeight u y) ^ ((3 : ℝ) / 4) * |g y|)
    (fun y => (biasedWeight u y) ^ ((1 : ℝ) / 4) * |q y|) hconj
  have hL : biasedExpect β u (fun y => g y * q y) ≤
      ∑ y : Finset β, ((biasedWeight u y) ^ ((3 : ℝ) / 4) * |g y|) *
        ((biasedWeight u y) ^ ((1 : ℝ) / 4) * |q y|) := by
    unfold biasedExpect
    refine Finset.sum_le_sum fun y _ => ?_
    have hw : 0 ≤ biasedWeight u y := biasedWeight_nonneg hu0 hu1 y
    have hpow : (biasedWeight u y) ^ ((3 : ℝ) / 4) * (biasedWeight u y) ^ ((1 : ℝ) / 4) =
        biasedWeight u y := by
      by_cases h0 : biasedWeight u y = 0
      · simp [h0]
      · rw [← Real.rpow_add (lt_of_le_of_ne hw (Ne.symm h0))]; norm_num
    calc biasedWeight u y * (g y * q y)
        ≤ biasedWeight u y * (|g y| * |q y|) :=
          mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) hw
      _ = ((biasedWeight u y) ^ ((3 : ℝ) / 4) * |g y|) *
          ((biasedWeight u y) ^ ((1 : ℝ) / 4) * |q y|) := by
          conv_lhs => rw [← hpow]
          ring
  have hR1 : (∑ y : Finset β, abs ((biasedWeight u y) ^ ((3 : ℝ) / 4) * |g y|) ^ ((4 : ℝ) / 3)) ^ (1 / ((4 : ℝ) / 3)) =
      (biasedExpect β u (fun y => |g y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) := by
    rw [show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num]
    congr 1; unfold biasedExpect
    refine Finset.sum_congr rfl fun y _ => ?_
    have hw : 0 ≤ biasedWeight u y := biasedWeight_nonneg hu0 hu1 y
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg hw _) (abs_nonneg _), ← Real.rpow_mul hw]
    norm_num
  have hR2 : (∑ y : Finset β, abs ((biasedWeight u y) ^ ((1 : ℝ) / 4) * |q y|) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) =
      (biasedExpect β u (fun y => (q y) ^ 4)) ^ ((1 : ℝ) / 4) := by
    congr 1; unfold biasedExpect
    refine Finset.sum_congr rfl fun y _ => ?_
    have hw : 0 ≤ biasedWeight u y := biasedWeight_nonneg hu0 hu1 y
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg hw _) (abs_nonneg _), ← Real.rpow_mul hw]
    norm_num
    left
    calc |q y| ^ 4 = (|q y| ^ 2) ^ 2 := by ring
      _ = ((q y) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (q y) ^ 4 := by ring
  have hhyp : (biasedExpect β u (fun y => (q y) ^ 4)) ^ ((1 : ℝ) / 4) ≤
      (2 : ℝ) ^ s * Real.sqrt (biasedExpect β u (fun y => (q y) ^ 2)) := by
    have h4 := biased_hypercontractive_deg_le hu s q hq
    have hnn4 : 0 ≤ biasedExpect β u (fun y => (q y) ^ 4) :=
      biasedExpect_nonneg hu0 hu1 fun _ => by positivity
    have hnn2 : 0 ≤ biasedExpect β u (fun y => (q y) ^ 2) :=
      biasedExpect_nonneg hu0 hu1 fun _ => sq_nonneg _
    calc (biasedExpect β u (fun y => (q y) ^ 4)) ^ ((1 : ℝ) / 4)
        ≤ ((16 : ℝ) ^ s * (biasedExpect β u (fun y => (q y) ^ 2)) ^ 2) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hnn4 h4 (by norm_num)
      _ = ((16 : ℝ) ^ s) ^ ((1 : ℝ) / 4) *
            ((biasedExpect β u (fun y => (q y) ^ 2)) ^ 2) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by positivity) (sq_nonneg _)
      _ = (2 : ℝ) ^ s * Real.sqrt (biasedExpect β u (fun y => (q y) ^ 2)) := by
          have h16 : ((16 : ℝ) ^ s) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ s := by
            rw [← Real.rpow_natCast (16 : ℝ) s, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
            rw [show (s : ℝ) * ((1 : ℝ) / 4) = ((1 : ℝ) / 4) * (s : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast]
            have : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            rw [this]
          have hsq : ((biasedExpect β u (fun y => (q y) ^ 2)) ^ 2) ^ ((1 : ℝ) / 4) =
              Real.sqrt (biasedExpect β u (fun y => (q y) ^ 2)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn2, Real.sqrt_eq_rpow]
            norm_num
          rw [h16, hsq]
  have hL43_nn : 0 ≤ (biasedExpect β u (fun y => |g y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) :=
    Real.rpow_nonneg (biasedExpect_nonneg hu0 hu1 fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  rw [hR1, hR2] at hH
  calc biasedExpect β u (fun y => g y * q y)
      ≤ (biasedExpect β u (fun y => |g y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
          (biasedExpect β u (fun y => (q y) ^ 4)) ^ ((1 : ℝ) / 4) := hL.trans hH
    _ ≤ (biasedExpect β u (fun y => |g y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
          ((2 : ℝ) ^ s * Real.sqrt (biasedExpect β u (fun y => (q y) ^ 2))) :=
        mul_le_mul_of_nonneg_left hhyp hL43_nn
    _ = _ := by ring

/-- **Pointwise Friedgut heavy/light split on `β`**: for any `{0, 1}`-valued `f` on `β`,
    any `h : Finset β → ℝ`, `δ > 0`, `K > 0`, if `I_u[f] ≤ K`, then
    `∑_{|S|=s} f̂(S) h(S) ≤ (K / δ)^(s/2) · max_{|S|=s} |h(S)| + 2 · 2^s · δ^(1/4) · √(I_u[f] · s · ∑_{|S|=s} h(S)^2)`. -/
lemma friedgut_deg_split {β : Type*} [Fintype β] [DecidableEq β]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) {s : ℕ}
    (f : Finset β → ℝ) (hf : ∀ y, f y = 0 ∨ f y = 1)
    (h : Finset β → ℝ) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (F : Finset (Finset β)) (hF : F = Finset.univ.filter (fun S : Finset β => S.card = s))
    (hne : F.Nonempty)
    (hI_le : (∑ i : β, biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)) ≤ K) :
    ∑ S ∈ F, biasedFourier β u f S * h S ≤
      (K / δ) ^ ((s : ℝ) / 2) * (F.sup' hne (fun S => |h S|)) +
      2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
        Real.sqrt ((∑ i : β, biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)) *
          (s : ℝ) * (∑ S ∈ F, (h S) ^ 2)) := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  let Inf : β → ℝ := fun i => biasedExpect β u (fun y => (biasedDeriv u i f y) ^ 2)
  have hInf_nn : ∀ i, 0 ≤ Inf i := fun i => biasedExpect_nonneg hu0.le hu1.le fun _ => sq_nonneg _
  let H : Finset β := Finset.univ.filter (fun i : β => δ ≤ Inf i)
  have hH_card : (H.card : ℝ) ≤ K / δ := by
    rw [le_div_iff₀ hδ]
    calc (H.card : ℝ) * δ = ∑ _i ∈ H, δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ H, Inf i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : β, Inf i := Finset.sum_le_univ_sum_of_nonneg hInf_nn
      _ ≤ K := hI_le
  have hsplit : ∑ S ∈ F, biasedFourier β u f S * h S =
      (∑ S ∈ F.filter (fun S => S ⊆ H), biasedFourier β u f S * h S) +
      (∑ S ∈ F.filter (fun S => ¬ S ⊆ H), biasedFourier β u f S * h S) :=
    (Finset.sum_filter_add_sum_filter_not F (fun S => S ⊆ H) _).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · set Fh := F.filter (fun S => S ⊆ H)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Fh (fun S => biasedFourier β u f S) h
    have hf2 : ∑ S ∈ Fh, (biasedFourier β u f S) ^ 2 ≤ 1 := by
      calc ∑ S ∈ Fh, (biasedFourier β u f S) ^ 2
          ≤ ∑ S : Finset β, (biasedFourier β u f S) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = biasedExpect β u (fun y => (f y) ^ 2) := (biasedExpect_sq_eq_sum_fourier_sq hu0 hu1 f).symm
        _ ≤ biasedExpect β u (fun _ => 1) := biasedExpect_mono hu0.le hu1.le fun y => by
            rcases hf y with hy | hy <;> simp [hy]
        _ = 1 := by
            have : biasedExpect β u (fun _ => (1 : ℝ)) = ∑ y : Finset β, biasedWeight u y := by
              unfold biasedExpect; simp
            rw [this, biasedWeight_sum_eq_one]
    have hFh_sub : Fh ⊆ H.powerset.filter (fun S => S.card = s) := by
      intro S hS
      rw [Finset.mem_filter] at hS ⊢
      rw [Finset.mem_powerset]
      have hS1 : S ∈ F := hS.1
      rw [hF] at hS1
      exact ⟨hS.2, (Finset.mem_filter.mp hS1).2⟩
    have hFh_card : (Fh.card : ℝ) ≤ (K / δ) ^ s := by
      calc (Fh.card : ℝ) ≤ ((H.powerset.filter (fun S => S.card = s)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hFh_sub
        _ ≤ (H.card : ℝ) ^ s := card_filter_card_eq_powerset_le H s
        _ ≤ (K / δ) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_card s
    set M := F.sup' hne (fun S => |h S|)
    have hM_nn : 0 ≤ M := by
      obtain ⟨S₀, hS₀⟩ := hne
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun S => |h S|) hS₀)
    have hh2 : ∑ S ∈ Fh, (h S) ^ 2 ≤ (K / δ) ^ s * M ^ 2 := by
      calc ∑ S ∈ Fh, (h S) ^ 2
          ≤ ∑ _S ∈ Fh, M ^ 2 := Finset.sum_le_sum fun S hS => by
            have hle : |h S| ≤ M := Finset.le_sup' (fun S => |h S|) (Finset.mem_filter.mp hS).1
            rw [← sq_abs (h S)]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (Fh.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K / δ) ^ s * M ^ 2 := mul_le_mul_of_nonneg_right hFh_card (sq_nonneg _)
    have hsq_le : (∑ S ∈ Fh, biasedFourier β u f S * h S) ^ 2 ≤
        ((K / δ) ^ ((s : ℝ) / 2) * M) ^ 2 := by
      calc (∑ S ∈ Fh, biasedFourier β u f S * h S) ^ 2
          ≤ (∑ S ∈ Fh, (biasedFourier β u f S) ^ 2) * (∑ S ∈ Fh, (h S) ^ 2) := hcs
        _ ≤ 1 * ((K / δ) ^ s * M ^ 2) :=
            mul_le_mul hf2 hh2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        _ = ((K / δ) ^ ((s : ℝ) / 2) * M) ^ 2 := by
            rw [one_mul, mul_pow, ← Real.rpow_natCast ((K / δ) ^ ((s : ℝ) / 2)) 2,
              ← Real.rpow_mul (by positivity)]
            simp [Real.rpow_natCast]
    have hR_nn : 0 ≤ (K / δ) ^ ((s : ℝ) / 2) * M := mul_nonneg (Real.rpow_nonneg (by positivity) _) hM_nn
    exact le_of_sq_le_sq hsq_le hR_nn
  · set Fl := F.filter (fun S => ¬ S ⊆ H)
    let q : β → Finset β → ℝ := fun i y =>
      ∑ S ∈ Fl.filter (fun S => i ∈ S),
        (1 / ((S \ H).card : ℝ)) * h S * biasedChar u (S.erase i) y
    have hq_fourier : ∀ i (R : Finset β),
        biasedFourier β u (q i) R =
          if i ∉ R ∧ insert i R ∈ Fl then
            (1 / (((insert i R) \ H).card : ℝ)) * h (insert i R)
          else 0 := by
      intro i R
      let c : Finset β → ℝ := fun T =>
        if i ∉ T ∧ insert i T ∈ Fl then (1 / (((insert i T) \ H).card : ℝ)) * h (insert i T) else 0
      have hq_eq : q i = fun y => ∑ T : Finset β, c T * biasedChar u T y := by
        ext y; simp only [q, c]
        symm
        have hite : ∀ T : Finset β,
            (if i ∉ T ∧ insert i T ∈ Fl then (1 / (((insert i T) \ H).card : ℝ)) * h (insert i T) else 0) *
              biasedChar u T y =
            if i ∉ T ∧ insert i T ∈ Fl then
              (1 / (((insert i T) \ H).card : ℝ)) * h (insert i T) * biasedChar u T y else 0 := by
          intro T; split_ifs <;> ring
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact ⟨hT.2, Finset.mem_insert_self i T⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 := (Finset.mem_filter.mp hT₁).2.1
          have h2 := (Finset.mem_filter.mp hT₂).2.1
          have := congr_arg (fun A => A.erase i) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro S hS
          simp only [Finset.mem_filter] at hS
          refine ⟨S.erase i, ?_, Finset.insert_erase hS.2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_erase,
            Finset.insert_erase hS.2, hS.1]
          exact ⟨not_false, trivial⟩
        · intro T hT
          have h1 := (Finset.mem_filter.mp hT).2.1
          simp [Finset.erase_insert h1]
      rw [hq_eq, biasedFourier_linear_comb hu0 hu1]
    have hq_deg : ∀ i (R : Finset β), s < R.card → biasedFourier β u (q i) R = 0 := by
      intro i R hR
      rw [hq_fourier]
      split_ifs with hcond
      · exfalso
        have hS1 : insert i R ∈ F := (Finset.mem_filter.mp hcond.2).1
        rw [hF] at hS1
        have hS : (insert i R).card = s := (Finset.mem_filter.mp hS1).2
        rw [Finset.card_insert_of_notMem hcond.1] at hS
        omega
      · rfl
    have hlight_eq : ∑ S ∈ Fl, biasedFourier β u f S * h S =
        ∑ i ∈ Finset.univ.filter (fun i : β => i ∉ H),
          biasedExpect β u (fun y => biasedDeriv u i f y * q i y) := by
      have hterm : ∀ i : β,
          biasedExpect β u (fun y => biasedDeriv u i f y * q i y) =
          ∑ S ∈ Fl.filter (fun S => i ∈ S),
            (1 / ((S \ H).card : ℝ)) * (biasedFourier β u f S * h S) := by
        intro i
        rw [biasedExpect_mul_eq_sum_fourier hu0 hu1]
        simp_rw [biasedFourier_deriv hu0 hu1, hq_fourier]
        have hsimp : ∀ R : Finset β,
            (if i ∈ R then 0 else biasedFourier β u f (insert i R)) *
              (if i ∉ R ∧ insert i R ∈ Fl then
                (1 / (((insert i R) \ H).card : ℝ)) * h (insert i R) else 0) =
            if i ∉ R ∧ insert i R ∈ Fl then
              (1 / (((insert i R) \ H).card : ℝ)) * (biasedFourier β u f (insert i R) * h (insert i R))
            else 0 := by
          intro R; split_ifs with h1 h2
          · exfalso; exact h2.1 h1
          · ring
          · ring
          · ring
        simp_rw [hsimp, ← Finset.sum_filter]
        refine Finset.sum_bij (fun R _ => insert i R) ?_ ?_ ?_ ?_
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
          exact ⟨hR.2, Finset.mem_insert_self i R⟩
        · intro R₁ hR₁ R₂ hR₂ heq
          have h1 := (Finset.mem_filter.mp hR₁).2.1
          have h2 := (Finset.mem_filter.mp hR₂).2.1
          have := congr_arg (fun A => A.erase i) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro S hS
          simp only [Finset.mem_filter] at hS
          refine ⟨S.erase i, ?_, Finset.insert_erase hS.2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_erase,
            Finset.insert_erase hS.2, hS.1]
          exact ⟨not_false, trivial⟩
        · intro _ _; rfl
      simp_rw [hterm]
      trans ∑ i ∈ Finset.univ.filter (fun i : β => i ∉ H),
          ∑ S ∈ Fl, if i ∈ S then (1 / ((S \ H).card : ℝ)) * (biasedFourier β u f S * h S) else 0
      · symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hnotH : ¬ S ⊆ H := (Finset.mem_filter.mp hS).2
        have hdiff_ne : (S \ H).Nonempty := Finset.sdiff_nonempty.mpr hnotH
        have hpos : (0 : ℝ) < ((S \ H).card : ℝ) := by exact_mod_cast hdiff_ne.card_pos
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun i : β => i ∉ H)).filter (fun i => i ∈ S) = S \ H := by
          ext i; simp [and_comm]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
      · refine Finset.sum_congr rfl fun i _ => (Finset.sum_filter ..).symm
    rw [hlight_eq]
    have hq_L2 : ∀ i : β, biasedExpect β u (fun y => (q i y) ^ 2) ≤
        ∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2 := by
      intro i
      rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
      simp_rw [hq_fourier]
      have hsq : ∀ R : Finset β,
          (if i ∉ R ∧ insert i R ∈ Fl then
            (1 / (((insert i R) \ H).card : ℝ)) * h (insert i R) else 0) ^ 2 ≤
          if i ∉ R ∧ insert i R ∈ F then (h (insert i R)) ^ 2 else 0 := by
        intro R
        split_ifs with h1 h2
        · have hdiff_pos : 1 ≤ ((insert i R) \ H).card :=
            (Finset.sdiff_nonempty.mpr (Finset.mem_filter.mp h1.2).2).card_pos
          have h1le : (1 / (((insert i R) \ H).card : ℝ)) ^ 2 ≤ 1 := by
            have hge1 : (1 : ℝ) ≤ ((insert i R) \ H).card := by exact_mod_cast hdiff_pos
            have : (1 : ℝ) / ((insert i R) \ H).card ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
            nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ ((insert i R) \ H).card)]
          calc ((1 / (((insert i R) \ H).card : ℝ)) * h (insert i R)) ^ 2
              = (1 / (((insert i R) \ H).card : ℝ)) ^ 2 * (h (insert i R)) ^ 2 := by ring
            _ ≤ 1 * (h (insert i R)) ^ 2 := mul_le_mul_of_nonneg_right h1le (sq_nonneg _)
            _ = (h (insert i R)) ^ 2 := one_mul _
        · exfalso; exact h2 ⟨h1.1, (Finset.mem_filter.mp h1.2).1⟩
        · simp [sq_nonneg]
        · simp
      calc ∑ R : Finset β, (if i ∉ R ∧ insert i R ∈ Fl then
              (1 / (((insert i R) \ H).card : ℝ)) * h (insert i R) else 0) ^ 2
          ≤ ∑ R : Finset β, if i ∉ R ∧ insert i R ∈ F then (h (insert i R)) ^ 2 else 0 :=
            Finset.sum_le_sum fun R _ => hsq R
        _ = ∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun R _ => insert i R) ?_ ?_ ?_ ?_
            · intro R hR
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
              exact ⟨hR.2, Finset.mem_insert_self i R⟩
            · intro R₁ hR₁ R₂ hR₂ heq
              have h1 := (Finset.mem_filter.mp hR₁).2.1
              have h2 := (Finset.mem_filter.mp hR₂).2.1
              have := congr_arg (fun A => A.erase i) heq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
            · intro S hS
              simp only [Finset.mem_filter] at hS
              refine ⟨S.erase i, ?_, Finset.insert_erase hS.2⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_erase,
                Finset.insert_erase hS.2, hS.1]
              exact ⟨not_false, trivial⟩
            · intro _ _; rfl
    have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : β => i ∉ H),
        biasedExpect β u (fun y => biasedDeriv u i f y * q i y) ≤
        2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
          (Real.sqrt (Inf i) * Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2)) := by
      intro i hi
      have hnotH : i ∉ H := (Finset.mem_filter.mp hi).2
      have hInf_lt : Inf i < δ := by
        by_contra hge
        exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
      have h1 := biasedExpect_mul_le_L43_deg hu s (biasedDeriv u i f) (q i) (hq_deg i)
      have h2 := biasedDeriv_L43_le hu i f hf
      have h3 : Real.sqrt (biasedExpect β u (fun y => (q i y) ^ 2)) ≤
          Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2) :=
        Real.sqrt_le_sqrt (hq_L2 i)
      have h4 : (Inf i) ^ ((3 : ℝ) / 4) ≤ δ ^ ((1 : ℝ) / 4) * Real.sqrt (Inf i) := by
        rw [Real.sqrt_eq_rpow]
        have hsplit : (Inf i) ^ ((3 : ℝ) / 4) = (Inf i) ^ ((1 : ℝ) / 4) * (Inf i) ^ ((1 : ℝ) / 2) := by
          by_cases h0 : Inf i = 0
          · simp [h0]
          · rw [← Real.rpow_add (lt_of_le_of_ne (hInf_nn i) (Ne.symm h0))]; norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hInf_nn i) hInf_lt.le (by norm_num))
          (Real.rpow_nonneg (hInf_nn i) _)
      have hnn_lhs : 0 ≤ (2 * (Inf i) ^ ((3 : ℝ) / 4)) * (2 : ℝ) ^ s :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hInf_nn i) _)) (by positivity)
      calc biasedExpect β u (fun y => biasedDeriv u i f y * q i y)
          ≤ (biasedExpect β u (fun y => |biasedDeriv u i f y| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
              (2 : ℝ) ^ s * Real.sqrt (biasedExpect β u (fun y => (q i y) ^ 2)) := h1
        _ ≤ (2 * (Inf i) ^ ((3 : ℝ) / 4)) * (2 : ℝ) ^ s *
              Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) h3
              (Real.sqrt_nonneg _) hnn_lhs
        _ ≤ (2 * (δ ^ ((1 : ℝ) / 4) * Real.sqrt (Inf i))) * (2 : ℝ) ^ s *
              Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity))
              (Real.sqrt_nonneg _)
        _ = 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
              (Real.sqrt (Inf i) * Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2)) := by ring
    have hsum_h : ∑ i : β, ∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2 =
        (s : ℝ) * ∑ S ∈ F, (h S) ^ 2 := by
      trans ∑ i : β, ∑ S ∈ F, if i ∈ S then (h S) ^ 2 else 0
      · refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hS1 : S ∈ F := hS
        rw [hF] at hS1
        have hSc : S.card = s := (Finset.mem_filter.mp hS1).2
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hSc]
    have hcs_sum : ∑ i : β, Real.sqrt (Inf i) * Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2) ≤
        Real.sqrt ((∑ i : β, Inf i) * ((s : ℝ) * ∑ S ∈ F, (h S) ^ 2)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
        (fun i => Real.sqrt (Inf i))
        (fun i => Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2))
      have h1 : ∑ i : β, (Real.sqrt (Inf i)) ^ 2 = ∑ i : β, Inf i :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hInf_nn i)
      have h2 : ∑ i : β, (Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2)) ^ 2 =
          (s : ℝ) * ∑ S ∈ F, (h S) ^ 2 := by
        rw [← hsum_h]
        exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [h1, h2] at hcs
      have hR_nn : 0 ≤ (∑ i : β, Inf i) * ((s : ℝ) * ∑ S ∈ F, (h S) ^ 2) :=
        mul_nonneg (Finset.sum_nonneg fun i _ => hInf_nn i)
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact le_of_sq_le_sq (hcs.trans_eq (Real.sq_sqrt hR_nn).symm) (Real.sqrt_nonneg _)
    calc ∑ i ∈ Finset.univ.filter (fun i : β => i ∉ H),
            biasedExpect β u (fun y => biasedDeriv u i f y * q i y)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : β => i ∉ H),
            2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
              (Real.sqrt (Inf i) * Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2)) :=
          Finset.sum_le_sum hterm_le
      _ = 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
            ∑ i ∈ Finset.univ.filter (fun i : β => i ∉ H),
              (Real.sqrt (Inf i) * Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2)) :=
          (Finset.mul_sum ..).symm
      _ ≤ 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
            ∑ i : β, (Real.sqrt (Inf i) * Real.sqrt (∑ S ∈ F.filter (fun S => i ∈ S), (h S) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
            Real.sqrt ((∑ i : β, Inf i) * ((s : ℝ) * ∑ S ∈ F, (h S) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_sum (by positivity)
      _ = 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) *
            Real.sqrt ((∑ i : β, Inf i) * (s : ℝ) * ∑ S ∈ F, (h S) ^ 2) := by
          rw [mul_assoc (∑ i : β, Inf i)]

/-! ## Section 3: Restriction Identities on a Partition `Λ = J ⊔ Jᶜ` -/

def combineFinset {Λ : Type*} [DecidableEq Λ] (J : Finset Λ)
    (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) : Finset Λ :=
  y.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ z.map ⟨Subtype.val, Subtype.val_injective⟩

def splitBySubset {Λ : Type*} [DecidableEq Λ] (J : Finset Λ) (U : Finset Λ) :
    Finset {x : Λ // x ∈ J} × Finset {x : Λ // x ∉ J} :=
  (U.subtype (· ∈ J), U.subtype (· ∉ J))

lemma mem_combineFinset {Λ : Type*} [DecidableEq Λ] (J : Finset Λ)
    (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) (x : Λ) :
    x ∈ combineFinset J y z ↔ (∃ hx : x ∈ J, ⟨x, hx⟩ ∈ y) ∨ (∃ hx : x ∉ J, ⟨x, hx⟩ ∈ z) := by
  simp [combineFinset]

lemma combineFinset_disjoint {Λ : Type*} [DecidableEq Λ] (J : Finset Λ)
    (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) :
    Disjoint (y.map ⟨Subtype.val, Subtype.val_injective⟩) (z.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hx1 hx2
  obtain ⟨a, ha, _, rfl⟩ := hx1
  obtain ⟨b, hb, _, hba⟩ := hx2
  exact hb (hba ▸ ha)

lemma card_combineFinset {Λ : Type*} [DecidableEq Λ] (J : Finset Λ)
    (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) :
    (combineFinset J y z).card = y.card + z.card := by
  unfold combineFinset
  rw [Finset.card_union_of_disjoint (combineFinset_disjoint J y z), Finset.card_map, Finset.card_map]

lemma combineFinset_inter_eq {Λ : Type*} [DecidableEq Λ] (J : Finset Λ)
    (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) :
    combineFinset J y z ∩ J = y.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x
  simp only [Finset.mem_inter, mem_combineFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro ⟨(⟨hx, hy⟩ | ⟨hx, _⟩), hxJ⟩
    · exact ⟨x, hx, hy, rfl⟩
    · exact absurd hxJ hx
  · rintro ⟨a, ha, hy, rfl⟩
    exact ⟨Or.inl ⟨ha, hy⟩, ha⟩

lemma card_combineFinset_inter {Λ : Type*} [DecidableEq Λ] (J : Finset Λ)
    (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) :
    (combineFinset J y z ∩ J).card = y.card := by
  rw [combineFinset_inter_eq, Finset.card_map]

def finsetSplitEquiv {Λ : Type*} [DecidableEq Λ] (J : Finset Λ) :
    Finset Λ ≃ Finset {x : Λ // x ∈ J} × Finset {x : Λ // x ∉ J} where
  toFun := splitBySubset J
  invFun p := combineFinset J p.1 p.2
  left_inv U := by
    ext x
    simp only [splitBySubset, mem_combineFinset, Finset.mem_subtype]
    by_cases hx : x ∈ J <;> simp [hx]
  right_inv p := by
    rcases p with ⟨y, z⟩
    ext ⟨x, hx⟩ <;> simp [splitBySubset, mem_combineFinset, hx]

lemma biasedWeight_combineFinset {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Finset Λ) (u : ℝ) (y : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) :
    biasedWeight u (combineFinset J y z) = biasedWeight u y * biasedWeight u z := by
  unfold biasedWeight
  rw [card_combineFinset]
  have hcard : Fintype.card Λ = Fintype.card {x : Λ // x ∈ J} + Fintype.card {x : Λ // x ∉ J} := by
    simp only [Fintype.card_coe]
    have h1 : Fintype.card {x : Λ // x ∉ J} = (Finset.univ \ J).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : J.card ≤ Fintype.card Λ := Finset.card_le_univ J
    omega
  have hy : y.card ≤ Fintype.card {x : Λ // x ∈ J} := Finset.card_le_univ y
  have hz : z.card ≤ Fintype.card {x : Λ // x ∉ J} := Finset.card_le_univ z
  have hsub : Fintype.card Λ - (y.card + z.card) =
      (Fintype.card {x : Λ // x ∈ J} - y.card) + (Fintype.card {x : Λ // x ∉ J} - z.card) := by omega
  rw [hsub, pow_add, pow_add]
  ring

lemma biasedExpect_split {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Finset Λ) (u : ℝ) (F : Finset Λ → ℝ) :
    biasedExpect Λ u F =
      biasedExpect {x : Λ // x ∉ J} u (fun z =>
        biasedExpect {x : Λ // x ∈ J} u (fun y => F (combineFinset J y z))) := by
  unfold biasedExpect
  rw [← (finsetSplitEquiv J).symm.sum_comp]
  simp only [finsetSplitEquiv, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [biasedWeight_combineFinset]
  ring

lemma biasedChar_combineFinset {Λ : Type*} [DecidableEq Λ]
    (J : Finset Λ) (u : ℝ)
    (S y : Finset {x : Λ // x ∈ J}) (R z : Finset {x : Λ // x ∉ J}) :
    biasedChar u (combineFinset J S R) (combineFinset J y z) =
      biasedChar u S y * biasedChar u R z := by
  unfold biasedChar combineFinset
  rw [Finset.prod_union (combineFinset_disjoint J S R), Finset.prod_map, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun ⟨x, hx⟩ _ => ?_
    have hmem : x ∈ y.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        z.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨x, hx⟩ : {a : Λ // a ∈ J}) ∈ y := by
      simp [hx]
    unfold biasedCoordChar; simp [hmem]
  · refine Finset.prod_congr rfl fun ⟨x, hx⟩ _ => ?_
    have hmem : x ∈ y.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        z.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨x, hx⟩ : {a : Λ // a ∉ J}) ∈ z := by
      simp [hx]
    unfold biasedCoordChar; simp [hmem]

lemma biasedFourier_restrict {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (J : Finset Λ) (f : Finset Λ → ℝ)
    (S : Finset {x : Λ // x ∈ J}) (z : Finset {x : Λ // x ∉ J}) :
    biasedFourier {x : Λ // x ∈ J} u (fun y => f (combineFinset J y z)) S =
      ∑ R : Finset {x : Λ // x ∉ J}, biasedFourier Λ u f (combineFinset J S R) * biasedChar u R z := by
  have hexp : ∀ y : Finset {x : Λ // x ∈ J}, f (combineFinset J y z) =
      ∑ S' : Finset {x : Λ // x ∈ J},
        (∑ R : Finset {x : Λ // x ∉ J}, biasedFourier Λ u f (combineFinset J S' R) * biasedChar u R z) *
          biasedChar u S' y := by
    intro y
    rw [biasedFourier_expansion hu0 hu1 f (combineFinset J y z)]
    rw [← (finsetSplitEquiv J).symm.sum_comp]
    simp only [finsetSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [biasedChar_combineFinset]
    ring
  have hfun : (fun y => f (combineFinset J y z)) =
      (fun y => ∑ S' : Finset {x : Λ // x ∈ J},
        (∑ R : Finset {x : Λ // x ∉ J}, biasedFourier Λ u f (combineFinset J S' R) * biasedChar u R z) *
          biasedChar u S' y) := funext hexp
  rw [hfun, biasedFourier_linear_comb hu0 hu1]

lemma biasedExpect_restrict_total_inf {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (J : Finset Λ) (f : Finset Λ → ℝ) :
    biasedExpect {x : Λ // x ∉ J} u (fun z =>
      ∑ i : {x : Λ // x ∈ J}, biasedExpect {x : Λ // x ∈ J} u (fun y =>
        (biasedDeriv u i (fun y' => f (combineFinset J y' z)) y) ^ 2)) =
      ∑ T : Finset Λ, ((T ∩ J).card : ℝ) * (biasedFourier Λ u f T) ^ 2 := by
  -- First evaluate each `z`-inner sum via Fourier coefficients of `f_z`
  have hinner : ∀ z : Finset {x : Λ // x ∉ J},
      ∑ i : {x : Λ // x ∈ J}, biasedExpect {x : Λ // x ∈ J} u (fun y =>
        (biasedDeriv u i (fun y' => f (combineFinset J y' z)) y) ^ 2) =
      ∑ S : Finset {x : Λ // x ∈ J}, (S.card : ℝ) *
        (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2 := by
    intro z
    have h1 : ∀ i : {x : Λ // x ∈ J},
        biasedExpect {x : Λ // x ∈ J} u (fun y =>
          (biasedDeriv u i (fun y' => f (combineFinset J y' z)) y) ^ 2) =
        ∑ S : Finset {x : Λ // x ∈ J}, if i ∈ S then
          (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2 else 0 := by
      intro i
      rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
      simp_rw [biasedFourier_deriv hu0 hu1]
      symm; rw [← Finset.sum_filter]
      have hbi : ∑ S ∈ Finset.univ.filter (fun S : Finset {x : Λ // x ∈ J} => i ∈ S),
            (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2 =
          ∑ S ∈ Finset.univ.filter (fun S : Finset {x : Λ // x ∈ J} => i ∉ S),
            (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) (insert i S)) ^ 2 := by
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩
        · intro S₁ hS₁ S₂ hS₂ h
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h]
        · intro T hT
          exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
            Finset.erase_insert (Finset.mem_filter.mp hT).2⟩
        · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
      rw [hbi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  -- Push `biasedExpect` inside `∑ S`
  have hswap : biasedExpect {x : Λ // x ∉ J} u (fun z =>
      ∑ S : Finset {x : Λ // x ∈ J}, (S.card : ℝ) *
        (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2) =
      ∑ S : Finset {x : Λ // x ∈ J}, (S.card : ℝ) *
        biasedExpect {x : Λ // x ∉ J} u (fun z =>
          (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2) := by
    unfold biasedExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hswap]
  -- Evaluate each `E_z[f̂_z(S)^2]` via Parseval on `Jᶜ`
  have hS_sq : ∀ S : Finset {x : Λ // x ∈ J},
      biasedExpect {x : Λ // x ∉ J} u (fun z =>
        (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2) =
      ∑ R : Finset {x : Λ // x ∉ J}, (biasedFourier Λ u f (combineFinset J S R)) ^ 2 := by
    intro S
    have hfun : (fun z => biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) =
        (fun z => ∑ R : Finset {x : Λ // x ∉ J}, biasedFourier Λ u f (combineFinset J S R) * biasedChar u R z) :=
      funext fun z => biasedFourier_restrict hu0 hu1 J f S z
    rw [show (fun z => (biasedFourier {x : Λ // x ∈ J} u (fun y' => f (combineFinset J y' z)) S) ^ 2) =
        (fun z => (∑ R : Finset {x : Λ // x ∉ J}, biasedFourier Λ u f (combineFinset J S R) * biasedChar u R z) ^ 2) by
        ext z; rw [congr_fun hfun z]]
    rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [biasedFourier_linear_comb hu0 hu1]
  simp_rw [hS_sq]
  symm
  calc ∑ T : Finset Λ, ((T ∩ J).card : ℝ) * (biasedFourier Λ u f T) ^ 2
      = ∑ p : Finset {x : Λ // x ∈ J} × Finset {x : Λ // x ∉ J},
          (p.1.card : ℝ) * (biasedFourier Λ u f (combineFinset J p.1 p.2)) ^ 2 := by
        refine Fintype.sum_equiv (finsetSplitEquiv J) _ _ fun T => ?_
        have hcomb : combineFinset J (finsetSplitEquiv J T).1 (finsetSplitEquiv J T).2 = T :=
          (finsetSplitEquiv J).left_inv T
        conv_lhs => rw [← hcomb]
        rw [card_combineFinset_inter]
    _ = ∑ S : Finset {x : Λ // x ∈ J}, ∑ R : Finset {x : Λ // x ∉ J},
          (S.card : ℝ) * (biasedFourier Λ u f (combineFinset J S R)) ^ 2 :=
        Fintype.sum_prod_type _
    _ = ∑ S : Finset {x : Λ // x ∈ J}, (S.card : ℝ) *
          ∑ R : Finset {x : Λ // x ∉ J}, (biasedFourier Λ u f (combineFinset J S R)) ^ 2 :=
        Finset.sum_congr rfl fun S _ => (Finset.mul_sum ..).symm

/-! ## Section 4: Random Subset Identities and Elementary Inequalities -/

lemma biasedExpect_inter_card_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (p : ℝ) (T : Finset Λ) (s : ℕ) :
    biasedExpect Λ p (fun J => if (T ∩ J).card = s then (1 : ℝ) else 0) =
      (T.card.choose s : ℝ) * p ^ s * (1 - p) ^ (T.card - s) := by
  rw [biasedExpect_split T p]
  have hinner : ∀ z : Finset {x : Λ // x ∉ T},
      biasedExpect {x : Λ // x ∈ T} p (fun y =>
        if (T ∩ combineFinset T y z).card = s then (1 : ℝ) else 0) =
      (T.card.choose s : ℝ) * p ^ s * (1 - p) ^ (T.card - s) := by
    intro z
    have hcard : ∀ y : Finset {x : Λ // x ∈ T}, (T ∩ combineFinset T y z).card = y.card := fun y => by
      rw [Finset.inter_comm, card_combineFinset_inter]
    simp_rw [hcard]
    unfold biasedExpect biasedWeight
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Fintype.card_coe]
    have hcongr : ∀ y ∈ Finset.univ.filter (fun y : Finset {x : Λ // x ∈ T} => y.card = s),
        p ^ y.card * (1 - p) ^ (T.card - y.card) = p ^ s * (1 - p) ^ (T.card - s) := by
      intro y hy; rw [(Finset.mem_filter.mp hy).2]
    have hcnt : (Finset.univ.filter (fun y : Finset {x : Λ // x ∈ T} => y.card = s)).card = T.card.choose s := by
      have h1 : Finset.univ.filter (fun y : Finset {x : Λ // x ∈ T} => y.card = s) =
          Finset.powersetCard s (Finset.univ : Finset {x : Λ // x ∈ T}) := by
        ext y; simp [Finset.mem_powersetCard]
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcnt]; ring
  simp_rw [hinner]
  unfold biasedExpect
  rw [← Finset.sum_mul, biasedWeight_sum_eq_one, one_mul]

lemma biasedExpect_inter_card {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (p : ℝ) (T : Finset Λ) :
    biasedExpect Λ p (fun J => ((T ∩ J).card : ℝ)) = p * (T.card : ℝ) := by
  have hcard : ∀ J : Finset Λ, ((T ∩ J).card : ℝ) = ∑ x ∈ T, if x ∈ J then (1 : ℝ) else 0 := by
    intro J
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : T.filter (fun x => x ∈ J) = T ∩ J := by ext x; simp
    rw [hfilt]
  simp_rw [hcard]
  unfold biasedExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ x ∈ T, ∑ J : Finset Λ, biasedWeight p J * (if x ∈ J then (1 : ℝ) else 0) = p := by
    intro x _
    have hEq : (∑ J : Finset Λ, biasedWeight p J * (if x ∈ J then (1 : ℝ) else 0)) =
        biasedExpect Λ p (fun J => if ({x} ∩ J).card = 1 then (1 : ℝ) else 0) := by
      unfold biasedExpect
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hx : x ∈ J
      · simp [hx]
      · simp [hx]
    rw [hEq, biasedExpect_inter_card_eq]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma exp_neg_two_mul_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-2 * p) ≤ 1 - p := by
  have hpos : 0 < Real.exp (2 * p) := Real.exp_pos _
  have h1 : 1 + 2 * p ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
  have hprod : 1 ≤ (1 - p) * Real.exp (2 * p) := by
    have h2 : (1 - p) * (1 + 2 * p) = 1 + p * (1 - 2 * p) := by ring
    have h3 : 1 ≤ (1 - p) * (1 + 2 * p) := by nlinarith
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * p = -(2 * p) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)

lemma choose_ge_pow_div : ∀ (s k : ℕ), 1 ≤ s → s ≤ k →
    ((k : ℝ) / (s : ℝ)) ^ s ≤ (k.choose s : ℝ) := by
  intro s
  induction s with
  | zero => intro _ h; omega
  | succ s ih =>
    intro k _ hsk
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have hk1 : 1 ≤ k := by omega
      have hrec : ((s + 1 : ℕ) : ℝ) * (k.choose (s + 1) : ℝ) = (k : ℝ) * ((k - 1).choose s : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (k - 1) s
        rw [Nat.sub_add_cancel hk1] at hnat
        have : (s + 1) * k.choose (s + 1) = k * (k - 1).choose s := by linarith
        exact_mod_cast this
      have hih := ih (k - 1) hs (by omega)
      have hratio : (k : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (s : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hk_cast]
        have hsk_r : ((s + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
        push_cast at hsk_r ⊢
        nlinarith
      have hpow_le : ((k : ℝ) / ((s + 1 : ℕ) : ℝ)) ^ s ≤ (((k - 1 : ℕ) : ℝ) / (s : ℝ)) ^ s :=
        pow_le_pow_left₀ (by positivity) hratio s
      have hmul : ((s + 1 : ℕ) : ℝ) * ((k : ℝ) / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) ≤
          ((s + 1 : ℕ) : ℝ) * (k.choose (s + 1) : ℝ) := by
        rw [hrec, pow_succ']
        have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
        calc ((s + 1 : ℕ) : ℝ) * ((k : ℝ) / ((s + 1 : ℕ) : ℝ) * ((k : ℝ) / ((s + 1 : ℕ) : ℝ)) ^ s)
            = (k : ℝ) * ((k : ℝ) / ((s + 1 : ℕ) : ℝ)) ^ s := by field_simp
          _ ≤ (k : ℝ) * (((k - 1 : ℕ) : ℝ) / (s : ℝ)) ^ s := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (k : ℝ) * ((k - 1).choose s : ℝ) := mul_le_mul_of_nonneg_left hih (by positivity)
      exact le_of_mul_le_mul_left hmul (by positivity)

/-! ## Section 5: Unconditional Proof of `LowDegreeShellDecayHypothesis` and Full Closure -/

lemma log_log_div_log_eventually_small :
    ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
    h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (1 : ℝ))] with n hlt hlog1
  have hpos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog1
  exact (div_le_iff₀ hpos).mp hlt.le

lemma lowDegreeShellDecay_asymptotic :
    ∀ᶠ n : ℕ in atTop,
      let s : ℕ := Nat.sqrt n
      let D : ℕ := Nat.floor ((1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
      let L : ℝ := Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)) + 2
      let E : ℝ := Real.exp (-(s : ℝ) * L)
      1 ≤ s ∧ s ≤ n / 16 ∧ n / 16 < D ∧ 2 * s ≤ D ∧ 0 < Real.log (n : ℝ) ∧ 0 ≤ L ∧
      (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ^ ((s : ℝ) / 2) *
        (2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
        (3 * (4 / E) ^ ((3 : ℝ) / 4)) < 1 / 2 := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, (4000 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4000)
  filter_upwards [eventually_ge_atTop 1000000, hlog_big, log_log_div_log_eventually_small] with n hn hlog hll
  dsimp only
  set s : ℕ := Nat.sqrt n
  set D : ℕ := Nat.floor ((1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
  set L : ℝ := Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)) + 2
  set E : ℝ := Real.exp (-(s : ℝ) * L)
  have hn_r : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_sq_le : (s : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hs_ge100 : 1000 ≤ s := by rw [Nat.le_sqrt]; omega
  have hs_r100 : (1000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge100
  have hs1 : 1 ≤ s := by omega
  have hs_le_n100 : (s : ℝ) ≤ (n : ℝ) / 1000 := by nlinarith
  have hs_1000 : s * 1000 ≤ n := by
    have h1 : (s : ℝ) * 1000 ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1
  have hs_le_n16 : s ≤ n / 16 := by omega
  have hD_ge : n / 16 < D := by
    have hdiv : ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) / 16 := by
      have : ((n / 16 : ℕ) : ℝ) * 16 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 16
      linarith
    have h1 : ((n / 16 + 1 : ℕ) : ℝ) ≤ (1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
      push_cast; nlinarith
    have h2 : n / 16 + 1 ≤ D := Nat.le_floor h1
    omega
  have h2s_le_D : 2 * s ≤ D := by
    have : 2 * s ≤ n / 16 := by omega
    omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hL_le : L ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) + 2 := by
    have hle : Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  refine ⟨hs1, hs_le_n16, hD_ge, h2s_le_D, hlog_pos, hL_nn, ?_⟩
  have hE_pos : 0 < E := Real.exp_pos _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hbase_pos : 0 < ((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3 := by positivity
  set P := (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ^ ((s : ℝ) / 2) *
    (2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
    (3 * (4 / E) ^ ((3 : ℝ) / 4))
  have hP_pos : 0 < P := by positivity
  suffices hlogP : Real.log P < Real.log (1 / 2) by
    exact (Real.log_lt_log_iff hP_pos (by norm_num)).mp hlogP
  have hlogP_eq : Real.log P =
      ((s : ℝ) / 2) * Real.log (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) +
      (D : ℝ) * Real.log 2 + (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) +
      (Real.log 3 + ((3 : ℝ) / 4) * Real.log (4 / E)) := by
    dsimp only [P]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hbase_pos, Real.log_pow, Real.log_exp, Real.log_rpow (by positivity)]
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_base : Real.log (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ≤
      25 + 5 * Real.log (n : ℝ) + (s : ℝ) * (3 + 6 * L) := by
    have h1 : Real.log (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) =
        16 * Real.log 2 + (s : ℝ) * Real.log 16 + 2 * Real.log (s : ℝ) +
        3 * (Real.log 32 + Real.log (s : ℝ) - 2 * Real.log E) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    rw [h1, Real.log_exp]
    have hlog16 : Real.log (16 : ℝ) < 2.8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    have hlog32 : Real.log (32 : ℝ) < 3.5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    have hlogs : Real.log (s : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hs_pos (by exact_mod_cast (by omega : s ≤ n))
    nlinarith
  have hlog4E : Real.log (4 / E) ≤ 2 + (s : ℝ) * L := by
    rw [Real.log_div (by norm_num) hE_pos.ne', Real.log_exp]
    have hlog4 : Real.log (4 : ℝ) < 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    linarith
  have hD_le : (D : ℝ) ≤ (1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hlog_half : (-1 : ℝ) < Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
  have hterm1 : ((s : ℝ) / 2) * Real.log (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ≤
      (0.007 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + (8 : ℝ) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_base (by positivity : (0 : ℝ) ≤ (s : ℝ) / 2)
    have h2 : ((s : ℝ) / 2) * (25 + 5 * Real.log (n : ℝ)) ≤ (0.004 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have h3 : ((s : ℝ) ^ 2 / 2) * (3 + 6 * L) ≤ (0.003 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + (8 : ℝ) * (n : ℝ) := by
      have hL3 : 3 + 6 * L ≤ (6 / 1000 : ℝ) * Real.log (n : ℝ) + 15 := by linarith
      nlinarith
    linarith
  have hterm2 : (D : ℝ) * Real.log 2 ≤ (0.0175 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    have := mul_le_mul hD_le hlog2_lt.le (Real.log_nonneg (by norm_num)) (by positivity)
    linarith
  have hlog3 : Real.log (3 : ℝ) < 2 := by
    have : Real.log (3 : ℝ) ≤ Real.log (4 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log (4 : ℝ) < 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    linarith
  have hn_log_big : (1000000 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hsL_le : (s : ℝ) * L ≤ (0.0001 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    have hL_bd : L ≤ (0.002 : ℝ) * Real.log (n : ℝ) := by linarith
    have hmul := mul_le_mul hs_le_n100 hL_bd hL_nn (by positivity)
    linarith
  have hterm4 : Real.log 3 + ((3 : ℝ) / 4) * Real.log (4 / E) ≤ (0.0005 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    linarith
  have h8n : (8 : ℝ) * (n : ℝ) ≤ (0.002 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ))
    linarith
  rw [hlogP_eq]
  linarith

set_option maxHeartbeats 1200000 in
/-- **Unconditional proof of `LowDegreeShellDecayHypothesis`** (for `c = 1 / 40`):
    combines random subset restriction (`p = s₀ / D`), pointwise Friedgut heavy/light
    decomposition, and KKLMS Lemma 3.5 (`biased_expect_max_abs_pow_four_le`). -/
theorem lowDegreeShellDecay_unconditional : LowDegreeShellDecayHypothesis := by
  classical
  refine ⟨1 / 40, by norm_num, ?_⟩
  filter_upwards [lowDegreeShellDecay_asymptotic] with n ⟨hs1, hs_le_n16, hD_ge, h2s_le_D, hlog_pos, hL_nn, hasymp⟩
  intro Λ _ _ u hu P
  dsimp only
  set s : ℕ := Nat.sqrt n
  set D : ℕ := Nat.floor ((1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
  set L : ℝ := Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)) + 2
  set E : ℝ := Real.exp (-(s : ℝ) * L)
  set μ := finErasureProb Λ P u
  set ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
  intro hμ hI_le hgen
  by_contra hnot_lt
  push Not at hnot_lt
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  set V : ℝ := μ * (1 - μ)
  have hV_pos : 0 < V := by nlinarith [hμ.1, hμ.2]
  have hE_pos : 0 < E := Real.exp_pos _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  -- Step 1: Find a good restriction `J : Finset Λ` via `p = s / D`
  set p : ℝ := (s : ℝ) / (D : ℝ)
  have hp0 : 0 < p := by positivity
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ hD_pos]
    have : (2 : ℝ) * (s : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2s_le_D
    linarith
  have hp1 : p ≤ 1 := by linarith
  let W : Finset Λ → ℝ := fun J =>
    ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D ∧ (T ∩ J).card = s),
      (biasedFourier Λ u ind T) ^ 2
  let Lfun : Finset Λ → ℝ := fun J =>
    ∑ T : Finset Λ, ((T ∩ J).card : ℝ) * (biasedFourier Λ u ind T) ^ 2
  have hL_nn : ∀ J, 0 ≤ Lfun J := fun J => Finset.sum_nonneg fun _ _ => by positivity
  have hvar : V = ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (biasedFourier Λ u ind T) ^ 2 := by
    have hE1 : biasedExpect Λ u ind = μ := by
      simp only [μ, finErasureProb]; unfold biasedExpect biasedWeight ind
      simp only [mul_ite, mul_one, mul_zero]; convert (Finset.sum_filter ..).symm
    have hE2 : biasedExpect Λ u (fun U => (ind U) ^ 2) = μ := by
      rw [← hE1]; unfold biasedExpect
      refine Finset.sum_congr rfl fun U _ => by simp only [ind]; split_ifs <;> ring
    have hf_empty : biasedFourier Λ u ind ∅ = μ := by unfold biasedFourier biasedChar; simpa using hE1
    have hP := biasedExpect_sq_eq_sum_fourier_sq hu0 hu1 ind
    rw [hE2, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hf_empty] at hP; linarith
  have hW_le_V : ∀ J, W J ≤ V := by
    intro J; rw [hvar]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro T hT
    have hT' := (Finset.mem_filter.mp hT).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; subst h0; simp at hT'
  have hEW_ge : (1 / 2 : ℝ) * V * E ≤ biasedExpect Λ p W := by
    have hEW_eq : biasedExpect Λ p W =
        ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
          ((T.card.choose s : ℝ) * p ^ s * (1 - p) ^ (T.card - s)) * (biasedFourier Λ u ind T) ^ 2 := by
      dsimp only [W]
      have hrew : ∀ J : Finset Λ,
          ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D ∧ (T ∩ J).card = s),
            (biasedFourier Λ u ind T) ^ 2 =
          ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
            (if (T ∩ J).card = s then (1 : ℝ) else 0) * (biasedFourier Λ u ind T) ^ 2 := by
        intro J
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        congr 1; ext T; simp [and_assoc]
      simp_rw [hrew]; unfold biasedExpect
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← biasedExpect_inter_card_eq p T s]; unfold biasedExpect
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => by ring
    rw [hEW_eq]
    have hprob_ge : ∀ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
        E ≤ (T.card.choose s : ℝ) * p ^ s * (1 - p) ^ (T.card - s) := by
      intro T hT
      have hT' := (Finset.mem_filter.mp hT).2
      have hsk : s ≤ T.card := by omega
      have hch := choose_ge_pow_div s T.card hs1 hsk
      have hmul1 : ((T.card : ℝ) / (D : ℝ)) ^ s ≤ (T.card.choose s : ℝ) * p ^ s := by
        calc ((T.card : ℝ) / (D : ℝ)) ^ s
            = ((T.card : ℝ) / (s : ℝ) * p) ^ s := by congr 1; dsimp only [p]; field_simp
          _ = ((T.card : ℝ) / (s : ℝ)) ^ s * p ^ s := mul_pow _ _ _
          _ ≤ (T.card.choose s : ℝ) * p ^ s := mul_le_mul_of_nonneg_right hch (by positivity)
      have hTD_ge : 1 / ((2 / 5 : ℝ) * Real.log (n : ℝ)) ≤ (T.card : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hD_pos, one_mul]
        have hD_le : (D : ℝ) ≤ (1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
        have hT_ge : (n : ℝ) / 16 ≤ (T.card : ℝ) := by
          have h3 : n ≤ T.card * 16 := by omega
          have h4 : (n : ℝ) ≤ (T.card : ℝ) * 16 := by exact_mod_cast h3
          linarith
        have hprod : (n : ℝ) / 16 * ((2 / 5 : ℝ) * Real.log (n : ℝ)) = (1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring
        have hmul : (n : ℝ) / 16 * ((2 / 5 : ℝ) * Real.log (n : ℝ)) ≤ (T.card : ℝ) * ((2 / 5 : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hT_ge (by positivity)
        linarith
      have h1mp : Real.exp (-2 * (s : ℝ)) ≤ (1 - p) ^ (T.card - s) := by
        have hleD : T.card - s ≤ D := by omega
        calc Real.exp (-2 * (s : ℝ))
            = Real.exp ((D : ℝ) * (-2 * p)) := by congr 1; dsimp only [p]; field_simp
          _ = (Real.exp (-2 * p)) ^ D := by rw [Real.exp_natCast_mul]
          _ ≤ (1 - p) ^ D := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hp0.le hp_half) D
          _ ≤ (1 - p) ^ (T.card - s) := pow_le_pow_of_le_one (by linarith) (by linarith) hleD
      have hpow_exp : Real.exp (-(s : ℝ) * Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ))) ≤ ((T.card : ℝ) / (D : ℝ)) ^ s := by
        calc Real.exp (-(s : ℝ) * Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)))
            = (Real.exp (-Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ)))) ^ s := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ = (1 / ((2 / 5 : ℝ) * Real.log (n : ℝ))) ^ s := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
          _ ≤ ((T.card : ℝ) / (D : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hTD_ge s
      calc E = Real.exp (-(s : ℝ) * Real.log ((2 / 5 : ℝ) * Real.log (n : ℝ))) * Real.exp (-2 * (s : ℝ)) := by
            dsimp only [E, L]; rw [← Real.exp_add]; congr 1; ring
        _ ≤ ((T.card : ℝ) / (D : ℝ)) ^ s * (1 - p) ^ (T.card - s) :=
            mul_le_mul hpow_exp h1mp (Real.exp_pos _).le (by positivity)
        _ ≤ ((T.card.choose s : ℝ) * p ^ s) * (1 - p) ^ (T.card - s) :=
            mul_le_mul_of_nonneg_right hmul1 (by positivity)
    calc (1 / 2 : ℝ) * V * E
        = E * ((1 / 2 : ℝ) * V) := by ring
      _ ≤ E * ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
            (biasedFourier Λ u ind T) ^ 2 := mul_le_mul_of_nonneg_left hnot_lt hE_pos.le
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
            E * (biasedFourier Λ u ind T) ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
            ((T.card.choose s : ℝ) * p ^ s * (1 - p) ^ (T.card - s)) * (biasedFourier Λ u ind T) ^ 2 :=
          Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_right (hprob_ge T hT) (sq_nonneg _)
  have hEL_le : biasedExpect Λ p Lfun ≤ (s : ℝ) * V := by
    have hEL_eq : biasedExpect Λ p Lfun = p * ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 := by
      dsimp only [Lfun]; unfold biasedExpect
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← mul_assoc, ← biasedExpect_inter_card p T]; unfold biasedExpect
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => by ring
    rw [hEL_eq]
    have hcn_le : ((1 / 40 : ℝ) / 4) * (n : ℝ) * Real.log (n : ℝ) ≤ (D : ℝ) := by
      have hlt : (1 / 40 : ℝ) * (n : ℝ) * Real.log (n : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
      have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
      linarith
    calc p * ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2
        ≤ p * (((1 / 40 : ℝ) / 4) * (n : ℝ) * Real.log (n : ℝ) * V) := mul_le_mul_of_nonneg_left hI_le hp0.le
      _ ≤ p * ((D : ℝ) * V) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcn_le hV_pos.le) hp0.le
      _ = (s : ℝ) * V := by dsimp only [p]; field_simp
  set W₀ : ℝ := (1 / 2 : ℝ) * V * E
  have hW₀_pos : 0 < W₀ := by positivity
  have hexists_J : ∃ J : Finset Λ, W₀ / 2 ≤ W J ∧ Lfun J ≤ 4 * (s : ℝ) * V ^ 2 / W₀ := by
    by_contra hnone; push Not at hnone
    have hpt : ∀ J : Finset Λ, W J - (W₀ / 2) ≤ (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * Lfun J := by
      intro J
      by_cases hWJ : W₀ / 2 ≤ W J
      · have hLJ : 4 * (s : ℝ) * V ^ 2 / W₀ < Lfun J := hnone J hWJ
        have h1 : V ≤ (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * Lfun J := by
          have hfac : 0 < V * W₀ / (4 * (s : ℝ) * V ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hLJ.le hfac.le
          have heq : (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * (4 * (s : ℝ) * V ^ 2 / W₀) = V := by field_simp
          linarith
        linarith [hW_le_V J]
      · push Not at hWJ
        have hrhs : 0 ≤ (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * Lfun J := mul_nonneg (by positivity) (hL_nn J)
        linarith
    have hE_ineq : biasedExpect Λ p W - W₀ / 2 ≤ (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * biasedExpect Λ p Lfun := by
      have h1 := biasedExpect_mono hp0.le hp1 hpt
      have hL : biasedExpect Λ p (fun J => W J - W₀ / 2) = biasedExpect Λ p W - W₀ / 2 := by
        unfold biasedExpect; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          biasedWeight_sum_eq_one, one_mul]
      have hR : biasedExpect Λ p (fun J => (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * Lfun J) =
          (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * biasedExpect Λ p Lfun := by
        unfold biasedExpect; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => by ring
      linarith
    have hR_le : (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * biasedExpect Λ p Lfun ≤ W₀ / 4 := by
      calc (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * biasedExpect Λ p Lfun
          ≤ (V * W₀ / (4 * (s : ℝ) * V ^ 2)) * ((s : ℝ) * V) := mul_le_mul_of_nonneg_left hEL_le (by positivity)
        _ = W₀ / 4 := by field_simp
    linarith
  obtain ⟨J, hWJ_ge, hLJ_le⟩ := hexists_J
  have hWJ_pos : 0 < W J := by linarith
  -- Step 2: Restrict to `β = {x // x ∈ J}` and `α = {x // x ∉ J}`
  let β := {x : Λ // x ∈ J}
  let α := {x : Λ // x ∉ J}
  let f_z : Finset α → Finset β → ℝ := fun z y => ind (combineFinset J y z)
  let h_S : Finset β → Finset α → ℝ := fun S z =>
    ∑ R : Finset α,
      (if n / 16 < S.card + R.card ∧ S.card + R.card ≤ D then biasedFourier Λ u ind (combineFinset J S R) else 0) *
        biasedChar u R z
  set F : Finset (Finset β) := Finset.univ.filter (fun S : Finset β => S.card = s)
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hW0 : W J = 0 := by
      dsimp only [W]; refine Finset.sum_eq_zero fun T hT => ?_
      exfalso
      have hcard : (T ∩ J).card = s := (Finset.mem_filter.mp hT).2.2.2
      have hmem : (finsetSplitEquiv J T).1 ∈ F := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hcomb : combineFinset J (finsetSplitEquiv J T).1 (finsetSplitEquiv J T).2 = T :=
          (finsetSplitEquiv J).left_inv T
        have hci := card_combineFinset_inter J (finsetSplitEquiv J T).1 (finsetSplitEquiv J T).2
        rw [hcomb] at hci
        exact hci.symm.trans hcard
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    linarith
  have hh_fourier : ∀ S R, biasedFourier α u (h_S S) R =
      if n / 16 < S.card + R.card ∧ S.card + R.card ≤ D then biasedFourier Λ u ind (combineFinset J S R) else 0 :=
    fun S R => biasedFourier_linear_comb hu0 hu1 _ R
  have hh_deg : ∀ S ∈ F, ∀ R : Finset α, D < R.card → biasedFourier α u (h_S S) R = 0 := by
    intro S _ R hR; rw [hh_fourier, ite_eq_right_iff]; intro h; omega
  have hh_L2 : ∀ S ∈ F, biasedExpect α u (fun z => (h_S S z) ^ 2) ≤
      Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * V := by
    intro S hS
    have hSc : S.card = s := (Finset.mem_filter.mp hS).2
    rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
    simp_rw [hh_fourier]
    let S_Λ : Finset Λ := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSΛ_card : S_Λ.card = s := by rw [Finset.card_map, hSc]
    have hle_gen : ∑ R : Finset α,
          (if n / 16 < S.card + R.card ∧ S.card + R.card ≤ D then biasedFourier Λ u ind (combineFinset J S R) else 0) ^ 2 ≤
        ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S_Λ ⊆ T ∧ T.card ≤ D),
          (biasedFourier Λ u ind T) ^ 2 := by
      let A := Finset.univ.filter (fun R : Finset α => n / 16 < S.card + R.card ∧ S.card + R.card ≤ D)
      have h1 : ∑ R : Finset α,
            (if n / 16 < S.card + R.card ∧ S.card + R.card ≤ D then biasedFourier Λ u ind (combineFinset J S R) else 0) ^ 2 =
          ∑ R ∈ A, (biasedFourier Λ u ind (combineFinset J S R)) ^ 2 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
      rw [h1]
      have hinj : Set.InjOn (fun R : Finset α => combineFinset J S R) A := by
        intro R₁ _ R₂ _ heq
        have := congr_arg (fun T => (finsetSplitEquiv J T).2) heq
        have hr1 := congr_arg Prod.snd ((finsetSplitEquiv J).right_inv (S, R₁))
        have hr2 := congr_arg Prod.snd ((finsetSplitEquiv J).right_inv (S, R₂))
        exact hr1.symm.trans (this.trans hr2)
      rw [← Finset.sum_image (f := fun T => (biasedFourier Λ u ind T) ^ 2) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro T hT
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
      have hR' := (Finset.mem_filter.mp hR).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact Finset.subset_union_left
      · rw [card_combineFinset]; exact hR'.2
    exact hle_gen.trans (hgen S_Λ hSΛ_card)
  -- Exact expectations over `z ∈ Finset α`
  have hsum_h2 : ∑ S ∈ F, biasedExpect α u (fun z => (h_S S z) ^ 2) = W J := by
    have h1 : ∀ S ∈ F, biasedExpect α u (fun z => (h_S S z) ^ 2) =
        ∑ R : Finset α, if n / 16 < S.card + R.card ∧ S.card + R.card ≤ D then
          (biasedFourier Λ u ind (combineFinset J S R)) ^ 2 else 0 := by
      intro S _
      rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
      simp_rw [hh_fourier]
      refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]
    trans ∑ S : Finset β, ∑ R : Finset α,
        if n / 16 < S.card + R.card ∧ S.card + R.card ≤ D ∧ S.card = s then
          (biasedFourier Λ u ind (combineFinset J S R)) ^ 2 else 0
    · dsimp only [F]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S.card = s
      · simp [hS]
      · simp [hS]
    · rw [← Fintype.sum_prod_type (fun p : Finset β × Finset α =>
          if n / 16 < p.1.card + p.2.card ∧ p.1.card + p.2.card ≤ D ∧ p.1.card = s then
            (biasedFourier Λ u ind (combineFinset J p.1 p.2)) ^ 2 else 0)]
      dsimp only [W]; rw [Finset.sum_filter]
      refine Fintype.sum_equiv (finsetSplitEquiv J).symm _ _ fun p => ?_
      simp only [finsetSplitEquiv, Equiv.coe_fn_symm_mk, card_combineFinset, card_combineFinset_inter]
  have hEW_inner : biasedExpect α u (fun z => ∑ S ∈ F, biasedFourier β u (f_z z) S * h_S S z) = W J := by
    rw [← hsum_h2]
    have hswap : biasedExpect α u (fun z => ∑ S ∈ F, biasedFourier β u (f_z z) S * h_S S z) =
        ∑ S ∈ F, biasedExpect α u (fun z => biasedFourier β u (f_z z) S * h_S S z) := by
      unfold biasedExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [biasedExpect_mul_eq_sum_fourier hu0 hu1, biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
    refine Finset.sum_congr rfl fun R _ => ?_
    have hfS : biasedFourier α u (fun z => biasedFourier β u (f_z z) S) R =
        biasedFourier Λ u ind (combineFinset J S R) := by
      have hfun : (fun z => biasedFourier β u (f_z z) S) =
          (fun z => ∑ R' : Finset α, biasedFourier Λ u ind (combineFinset J S R') * biasedChar u R' z) :=
        funext fun z => biasedFourier_restrict hu0 hu1 J ind S z
      rw [hfun, biasedFourier_linear_comb hu0 hu1]
    rw [hfS, hh_fourier]; split_ifs <;> simp [sq]
  have hEL_z : biasedExpect α u (fun z =>
      ∑ i : β, biasedExpect β u (fun y => (biasedDeriv u i (f_z z) y) ^ 2)) = Lfun J :=
    biasedExpect_restrict_total_inf hu0 hu1 J ind
  -- Step 3: Set `K`, `δ` and apply pointwise Friedgut split + KKLMS Lemma 3.5
  let I_z : Finset α → ℝ := fun z => ∑ i : β, biasedExpect β u (fun y => (biasedDeriv u i (f_z z) y) ^ 2)
  let W_z : Finset α → ℝ := fun z => ∑ S ∈ F, (h_S S z) ^ 2
  let M_z : Finset α → ℝ := fun z => F.sup' hF_ne (fun S => |h_S S z|)
  have hIz_nn : ∀ z, 0 ≤ I_z z := fun z => Finset.sum_nonneg fun _ _ => biasedExpect_nonneg hu0.le hu1.le fun _ => sq_nonneg _
  have hWz_nn : ∀ z, 0 ≤ W_z z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMz_nn : ∀ z, 0 ≤ M_z z := fun z => by
    obtain ⟨S₀, hS₀⟩ := hF_ne; exact le_trans (abs_nonneg _) (Finset.le_sup' (fun S => |h_S S z|) hS₀)
  have hEWz : biasedExpect α u W_z = W J := by
    rw [← hsum_h2]; dsimp only [W_z]; unfold biasedExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  set L_plus : ℝ := max (Lfun J) (W J)
  have hLp_pos : 0 < L_plus := lt_of_lt_of_le hWJ_pos (le_max_right _ _)
  have hLJ_le_Lp : Lfun J ≤ L_plus := le_max_left _ _
  have hLp_le : L_plus ≤ 4 * (s : ℝ) * V ^ 2 / W₀ := by
    refine max_le hLJ_le ?_
    have h1 : W J ≤ V := hW_le_V J
    have h2 : W₀ ≤ V := by
      dsimp only [W₀]
      have hE_le1 : E ≤ 1 := by
        dsimp only [E]; rw [Real.exp_le_one_iff]
        nlinarith
      nlinarith
    have h3 : V ≤ 4 * (s : ℝ) * V ^ 2 / W₀ := by
      rw [le_div_iff₀ hW₀_pos]
      have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have h1 : V * W₀ ≤ V * V := mul_le_mul_of_nonneg_left h2 hV_pos.le
      have h2 : V * V ≤ 4 * (s : ℝ) * V ^ 2 := by nlinarith
      exact h1.trans h2
    exact h1.trans h3
  set K : ℝ := 16 * L_plus / W J
  set δ : ℝ := (1 / (4096 * (16 : ℝ) ^ s)) * (W J / (L_plus * (s : ℝ))) ^ 2
  have hK_pos : 0 < K := by positivity
  have hδ_pos : 0 < δ := by positivity
  -- Pointwise bound on `∑ S ∈ F, f̂_z(S) h_S(z)`
  have hpt_z : ∀ z : Finset α,
      (∑ S ∈ F, biasedFourier β u (f_z z) S * h_S S z) ≤
      (if K < I_z z then Real.sqrt (W_z z) else 0) +
      (K / δ) ^ ((s : ℝ) / 2) * M_z z +
      2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (I_z z * (s : ℝ) * W_z z) := by
    intro z
    have hfz_bool : ∀ y, f_z z y = 0 ∨ f_z z y = 1 := fun y => by
      dsimp only [f_z, ind]; split_ifs <;> simp
    by_cases hbig : K < I_z z
    · simp only [hbig, ↓reduceIte]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun S => biasedFourier β u (f_z z) S) (fun S => h_S S z)
      have hf2 : ∑ S ∈ F, (biasedFourier β u (f_z z) S) ^ 2 ≤ 1 := by
        calc ∑ S ∈ F, (biasedFourier β u (f_z z) S) ^ 2
            ≤ ∑ S : Finset β, (biasedFourier β u (f_z z) S) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ = biasedExpect β u (fun y => (f_z z y) ^ 2) := (biasedExpect_sq_eq_sum_fourier_sq hu0 hu1 _).symm
          _ ≤ biasedExpect β u (fun _ => 1) := biasedExpect_mono hu0.le hu1.le fun y => by
              rcases hfz_bool y with hy | hy <;> simp [hy]
          _ = 1 := by
              have : biasedExpect β u (fun _ => (1 : ℝ)) = ∑ y : Finset β, biasedWeight u y := by unfold biasedExpect; simp
              rw [this, biasedWeight_sum_eq_one]
      have hsq : (∑ S ∈ F, biasedFourier β u (f_z z) S * h_S S z) ^ 2 ≤ W_z z := by
        calc (∑ S ∈ F, biasedFourier β u (f_z z) S * h_S S z) ^ 2
            ≤ (∑ S ∈ F, (biasedFourier β u (f_z z) S) ^ 2) * W_z z := hcs
          _ ≤ 1 * W_z z := mul_le_mul_of_nonneg_right hf2 (hWz_nn z)
          _ = W_z z := one_mul _
      have hle_sqrt : ∑ S ∈ F, biasedFourier β u (f_z z) S * h_S S z ≤ Real.sqrt (W_z z) :=
        le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (hWz_nn z)).symm) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ (K / δ) ^ ((s : ℝ) / 2) * M_z z := mul_nonneg (Real.rpow_nonneg (by positivity) _) (hMz_nn z)
      have hnn3 : 0 ≤ 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (I_z z * (s : ℝ) * W_z z) := by positivity
      linarith
    · simp only [hbig, ↓reduceIte, zero_add]
      exact friedgut_deg_split hu (f_z z) hfz_bool (fun S => h_S S z) hδ_pos hK_pos F rfl hF_ne (not_lt.mp hbig)
  -- Bound each of the three expectations over `z`
  have hpart1 : biasedExpect α u (fun z => if K < I_z z then Real.sqrt (W_z z) else 0) ≤ (1 / 4 : ℝ) * W J := by
    have hcs := biasedExpect_mul_le_sqrt hu0.le hu1.le
      (fun z => if K < I_z z then (1 : ℝ) else 0) (fun z => Real.sqrt (W_z z))
    have hrew : (fun z => (if K < I_z z then (1 : ℝ) else 0) * Real.sqrt (W_z z)) =
        (fun z => if K < I_z z then Real.sqrt (W_z z) else 0) := by
      ext z; split_ifs <;> simp
    rw [hrew] at hcs
    have h1 : biasedExpect α u (fun z => (if K < I_z z then (1 : ℝ) else 0) ^ 2) ≤ L_plus / K := by
      have hpt : ∀ z, (if K < I_z z then (1 : ℝ) else 0) ^ 2 ≤ (1 / K) * I_z z := by
        intro z; split_ifs with h
        · rw [one_pow, one_div, inv_mul_eq_div, one_le_div hK_pos]; exact h.le
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact mul_nonneg (by positivity) (hIz_nn z)
      calc biasedExpect α u (fun z => (if K < I_z z then (1 : ℝ) else 0) ^ 2)
          ≤ biasedExpect α u (fun z => (1 / K) * I_z z) := biasedExpect_mono hu0.le hu1.le hpt
        _ = (1 / K) * Lfun J := by
            rw [← hEL_z]; dsimp only [I_z]; unfold biasedExpect; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
        _ ≤ (1 / K) * L_plus := mul_le_mul_of_nonneg_left hLJ_le_Lp (by positivity)
        _ = L_plus / K := by ring
    have h2 : biasedExpect α u (fun z => (Real.sqrt (W_z z)) ^ 2) = W J := by
      rw [← hEWz]; unfold biasedExpect; refine Finset.sum_congr rfl fun z _ => by dsimp only; rw [Real.sq_sqrt (hWz_nn z)]
    rw [h2] at hcs
    calc biasedExpect α u (fun z => if K < I_z z then Real.sqrt (W_z z) else 0)
        ≤ Real.sqrt (L_plus / K) * Real.sqrt (W J) :=
          hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _))
      _ = Real.sqrt ((W J) / 16) * Real.sqrt (W J) := by
          congr 2; dsimp only [K]; field_simp
      _ = (1 / 4 : ℝ) * W J := by
          rw [← Real.sqrt_mul (by positivity), show W J / 16 * W J = ((1 / 4 : ℝ) * W J) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hpart3 : biasedExpect α u (fun z => 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (I_z z * (s : ℝ) * W_z z)) ≤
      (1 / 4 : ℝ) * W J := by
    have hfac : biasedExpect α u (fun z => 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (I_z z * (s : ℝ) * W_z z)) =
        2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (s : ℝ) *
          biasedExpect α u (fun z => Real.sqrt (I_z z) * Real.sqrt (W_z z)) := by
      unfold biasedExpect; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsq : Real.sqrt (I_z z * (s : ℝ) * W_z z) = Real.sqrt (I_z z) * Real.sqrt (s : ℝ) * Real.sqrt (W_z z) := by
        rw [Real.sqrt_mul (mul_nonneg (hIz_nn z) (Nat.cast_nonneg _)), Real.sqrt_mul (hIz_nn z)]
      dsimp only; rw [hsq]; ring
    rw [hfac]
    have hcs := biasedExpect_mul_le_sqrt hu0.le hu1.le (fun z => Real.sqrt (I_z z)) (fun z => Real.sqrt (W_z z))
    have h1 : biasedExpect α u (fun z => (Real.sqrt (I_z z)) ^ 2) = Lfun J := by
      have hsq : biasedExpect α u (fun z => (Real.sqrt (I_z z)) ^ 2) = biasedExpect α u I_z := by
        unfold biasedExpect; refine Finset.sum_congr rfl fun z _ => by dsimp only; rw [Real.sq_sqrt (hIz_nn z)]
      exact hsq.trans hEL_z
    have h2 : biasedExpect α u (fun z => (Real.sqrt (W_z z)) ^ 2) = W J := by
      rw [← hEWz]; unfold biasedExpect; refine Finset.sum_congr rfl fun z _ => by dsimp only; rw [Real.sq_sqrt (hWz_nn z)]
    rw [h1, h2] at hcs
    have hδ4 : 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) = (1 / 4 : ℝ) * Real.sqrt (W J / (L_plus * (s : ℝ))) := by
      dsimp only [δ]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have hA : (1 / (4096 * (16 : ℝ) ^ s)) ^ ((1 : ℝ) / 4) = 1 / (8 * (2 : ℝ) ^ s) := by
        have h4 : (1 / (8 * (2 : ℝ) ^ s)) ^ (4 : ℕ) = 1 / (4096 * (16 : ℝ) ^ s) := by
          rw [div_pow, one_pow, mul_pow, ← pow_mul, mul_comm s 4, pow_mul]; norm_num
        rw [← h4, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
      have hB : ((W J / (L_plus * (s : ℝ))) ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt (W J / (L_plus * (s : ℝ))) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
      rw [hA, hB]; field_simp; ring
    calc 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (s : ℝ) *
          biasedExpect α u (fun z => Real.sqrt (I_z z) * Real.sqrt (W_z z))
        ≤ 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (s : ℝ) * (Real.sqrt L_plus * Real.sqrt (W J)) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hLJ_le_Lp) (Real.sqrt_nonneg _))) (by positivity)
      _ = (1 / 4 : ℝ) * Real.sqrt (W J / (L_plus * (s : ℝ))) * Real.sqrt (s : ℝ) * (Real.sqrt L_plus * Real.sqrt (W J)) := by
          rw [hδ4]
      _ = (1 / 4 : ℝ) * W J := by
          rw [Real.sqrt_div hWJ_pos.le, Real.sqrt_mul hLp_pos.le]
          have hsq1 : Real.sqrt (W J) * Real.sqrt (W J) = W J := Real.mul_self_sqrt hWJ_pos.le
          have hne1 : Real.sqrt L_plus ≠ 0 := (Real.sqrt_pos.mpr hLp_pos).ne'
          have hne2 : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          field_simp; linarith
  -- Part 2 (Heavy): apply KKLMS Lemma 3.5 (`biased_expect_max_abs_pow_four_le`) + `hasymp`
  have hpart2 : biasedExpect α u (fun z => (K / δ) ^ ((s : ℝ) / 2) * M_z z) < (1 / 2 : ℝ) * W J := by
    have hfac : biasedExpect α u (fun z => (K / δ) ^ ((s : ℝ) / 2) * M_z z) =
        (K / δ) ^ ((s : ℝ) / 2) * biasedExpect α u M_z := by
      unfold biasedExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hfac]
    have hEM4 := biased_expect_max_abs_pow_four_le hu D F hF_ne h_S hh_deg
    rw [hsum_h2] at hEM4
    have hsup_le : F.sup' hF_ne (fun S => biasedExpect α u (fun z => (h_S S z) ^ 2)) ≤
        Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * V :=
      Finset.sup'_le hF_ne _ hh_L2
    have hEM_nn : 0 ≤ biasedExpect α u M_z := biasedExpect_nonneg hu0.le hu1.le hMz_nn
    have hEM_le : biasedExpect α u M_z ≤
        (2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
          (V * W J) ^ ((1 : ℝ) / 4) := by
      have h4_le : (biasedExpect α u M_z) ^ 4 ≤
          ((2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
            (V * W J) ^ ((1 : ℝ) / 4)) ^ 4 := by
        calc (biasedExpect α u M_z) ^ 4
            ≤ (16 : ℝ) ^ D * (Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * V) * W J :=
              hEM4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le (by positivity)) hWJ_pos.le)
          _ = ((2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
                (V * W J) ^ ((1 : ℝ) / 4)) ^ 4 := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm D 4, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num,
                ← Real.exp_natCast_mul, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
              norm_num; ring_nf
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4_le
    have hVW_le : (V * W J) ^ ((1 : ℝ) / 4) ≤ 3 * (4 / E) ^ ((3 : ℝ) / 4) * W J := by
      have hV_ge : (3 / 16 : ℝ) ≤ V := by nlinarith [hμ.1, hμ.2]
      have hratio : V / W J ≤ 4 / E := by
        rw [div_le_div_iff₀ hWJ_pos hE_pos]
        have : W₀ / 2 = (1 / 4 : ℝ) * V * E := by dsimp only [W₀]; ring
        linarith
      have h4_le : ((V * W J) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (3 * (4 / E) ^ ((3 : ℝ) / 4) * W J) ^ 4 := by
        have hL4 : ((V * W J) ^ ((1 : ℝ) / 4)) ^ 4 = V * W J := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (mul_nonneg hV_pos.le hWJ_pos.le)]
          norm_num
        have hR4 : (3 * (4 / E) ^ ((3 : ℝ) / 4) * W J) ^ 4 = 81 * (4 / E) ^ 3 * (W J) ^ 4 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((4 / E) ^ ((3 : ℝ) / 4)) 4,
            ← Real.rpow_mul (div_nonneg (by norm_num) hE_pos.le)]
          rw [show ((3 : ℝ) / 4) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [hL4, hR4]
        have hcube : (V / W J) ^ 3 ≤ (4 / E) ^ 3 := pow_le_pow_left₀ (by positivity) hratio 3
        have hV3 : V ^ 3 * W J ≤ (4 / E) ^ 3 * (W J) ^ 4 := by
          have := mul_le_mul_of_nonneg_right hcube (pow_nonneg hWJ_pos.le 4)
          rw [div_pow] at this
          have hne : (W J) ^ 3 ≠ 0 := pow_ne_zero 3 hWJ_pos.ne'
          have hsimp : V ^ 3 / (W J) ^ 3 * (W J) ^ 4 = V ^ 3 * W J := by field_simp
          linarith
        have h81V : 1 ≤ 81 * V ^ 2 := by nlinarith
        have h1 : V * W J ≤ 81 * V ^ 3 * W J := by
          calc V * W J = 1 * (V * W J) := by ring
            _ ≤ (81 * V ^ 2) * (V * W J) := mul_le_mul_of_nonneg_right h81V (mul_nonneg hV_pos.le hWJ_pos.le)
            _ = 81 * V ^ 3 * W J := by ring
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4_le
    have hKd_le : K / δ ≤ ((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3 := by
      have hKd_eq : K / δ = ((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (L_plus / W J) ^ 3 := by
        dsimp only [K, δ]
        field_simp; ring
      rw [hKd_eq]
      have hLW_le : L_plus / W J ≤ 32 * (s : ℝ) / (E ^ 2) := by
        calc L_plus / W J ≤ (4 * (s : ℝ) * V ^ 2 / W₀) / (W₀ / 2) :=
              div_le_div₀ (by positivity) hLp_le (by positivity) hWJ_ge
          _ = 32 * (s : ℝ) / (E ^ 2) := by dsimp only [W₀]; field_simp; ring
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLW_le 3) (by positivity)
    have hKd_pow : (K / δ) ^ ((s : ℝ) / 2) ≤
        (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ^ ((s : ℝ) / 2) :=
      Real.rpow_le_rpow (div_nonneg hK_pos.le hδ_pos.le) hKd_le (div_nonneg (Nat.cast_nonneg s) (by norm_num))
    calc (K / δ) ^ ((s : ℝ) / 2) * biasedExpect α u M_z
        ≤ (((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ^ ((s : ℝ) / 2) *
            ((2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
              (3 * (4 / E) ^ ((3 : ℝ) / 4) * W J)) :=
          mul_le_mul hKd_pow (hEM_le.trans (mul_le_mul_of_nonneg_left hVW_le (by positivity))) hEM_nn (by positivity)
      _ = ((((2 : ℝ) ^ 16) * (16 : ℝ) ^ s * (s : ℝ) ^ 2 * (32 * (s : ℝ) / (E ^ 2)) ^ 3) ^ ((s : ℝ) / 2) *
            (2 : ℝ) ^ D * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
            (3 * (4 / E) ^ ((3 : ℝ) / 4))) * W J := by ring
      _ < (1 / 2 : ℝ) * W J := mul_lt_mul_of_pos_right hasymp hWJ_pos
  -- Combine all three parts for the contradiction `W J < W J`
  have htot := biasedExpect_mono hu0.le hu1.le hpt_z
  rw [hEW_inner] at htot
  have hadd : biasedExpect α u (fun z =>
        (if K < I_z z then Real.sqrt (W_z z) else 0) +
        (K / δ) ^ ((s : ℝ) / 2) * M_z z +
        2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (I_z z * (s : ℝ) * W_z z)) =
      biasedExpect α u (fun z => if K < I_z z then Real.sqrt (W_z z) else 0) +
      biasedExpect α u (fun z => (K / δ) ^ ((s : ℝ) / 2) * M_z z) +
      biasedExpect α u (fun z => 2 * (2 : ℝ) ^ s * δ ^ ((1 : ℝ) / 4) * Real.sqrt (I_z z * (s : ℝ) * W_z z)) := by
    unfold biasedExpect; simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hadd] at htot
  linarith

/-- **Unconditional `WreathBourgainKalaiHypothesis`**: Bourgain–Kalai (1997) Theorem 1
    amplification for the wreath-product symmetry group `copyGroup n r = GL(n, 𝔽₂) ≀ S_r`. -/
theorem wreathBourgainKalai_unconditional : WreathBourgainKalaiHypothesis :=
  wreathBourgainKalai_of_lowDegreeShellDecay lowDegreeShellDecay_unconditional

/-- **Unconditional `Lemma3BourgainKalaiHypothesis`**: Lemma 3 of Anthony (2026,
    `arXiv:2610.15057v2`) for the Reed–Muller EXIT function `h_{n, k}(t)`. -/
theorem lemma3BourgainKalai_unconditional : Lemma3BourgainKalaiHypothesis :=
  lemma3_of_wreathBourgainKalai wreathBourgainKalai_unconditional

/-- **Unconditional `ThresholdDegreeUpperHalfCeilHypothesis`**: Theorem 1 (upper half)
    of Anthony (2026, `arXiv:2610.15057v2`): `Pr(td(f) ≤ ⌈n/2⌉) → 1`. -/
theorem thresholdDegreeUpperHalfCeil_unconditional : ThresholdDegreeUpperHalfCeilHypothesis :=
  upperHalfCeil_of_lowDegreeShellDecay lowDegreeShellDecay_unconditional

/-- **Unconditional proof of `ThresholdDegreeCentralHypothesis`**. -/
theorem thresholdDegreeCentral_unconditional : ThresholdDegreeCentralHypothesis :=
  thresholdDegreeCentral_of_upperTail
    (upperTail_of_upperHalfCeil thresholdDegreeUpperHalfCeil_unconditional)

/-- **Fully unconditional proof of Anthony's Corollary 1.1 (`cor_gap`)** with zero remaining
    unproved hypotheses: for every `ε > 0`, as `n → ∞`, a `1 - o(1)` fraction of Boolean
    functions `f : {0,1}^n → {0,1}` satisfy
    `|((threshDeg f - detDeg f) / sqrt(n log n)) - 1/2| < ε`. -/
theorem cor_gap_fully_unconditional {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      Filter.atTop (nhds 1) :=
  cor_gap_of_lowDegreeShellDecay lowDegreeShellDecay_unconditional hε

end Anthony2026
