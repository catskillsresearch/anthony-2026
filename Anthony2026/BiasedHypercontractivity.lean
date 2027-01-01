module

public import Anthony2026.BourgainKalaiReduction

@[expose] public section

/-!
# Audit of Bourgain–Kalai, `p`-Biased Bonami–Beckner Hypercontractivity, and Friedgut–Kalai / KKL

This module has three parts:

1. **Audit and scoping of `BourgainKalaiBoundedVarianceHypothesis`**:
   - Proves non-vacuity and explicit bounds for `a1Param Γ`: for every finite `Λ` with
     `3 ≤ |Λ|` and every transitive `Γ ≤ Perm Λ`, `phiParam Γ 1 = Real.log |Λ|`, the
     defining set of `a1Param Γ` is nonempty and bounded above, and
     `Real.log |Λ| ≤ a1Param Γ ≤ |Λ| * Real.log 2`.
   - Isolates the weakest leaf hypothesis actually needed by Anthony's Lemma 3,
     `WreathBourgainKalaiHypothesis` (quantified only over the wreath-product groups
     `copyGroup n r = GL(n, 𝔽₂) ≀ S_r` on `Fin r × NonzeroCube n`), and proves
     `BourgainKalaiBoundedVarianceHypothesis → WreathBourgainKalaiHypothesis → Lemma3BourgainKalaiHypothesis`.

2. **`u`-Biased Fourier analysis and `(2, 4)` Bonami–Beckner hypercontractivity (`u ∈ [1/4, 3/4]`)**:
   - Orthonormal `u`-biased Walsh–Fourier basis `biasedChar`, Parseval identity, variance,
     discrete derivatives `biasedDeriv`, and `u`-biased Russo–Margulis differentiation.
   - Elementary two-point `(2, 4)` hypercontractivity at `ρ = 1 / 2` for all `u ∈ [1/4, 3/4]`,
     tensorized by induction on `|Λ|` to `biased_hypercontractive_two_four`.

3. **Unconditional `p`-biased Friedgut–Kalai / KKL sharp-threshold theorem**:
   - `friedgut_kalai_biased`: for every finite `Λ` with `2 ≤ |Λ|`, every transitive `Γ ≤ Perm Λ`,
     every monotone `Γ`-invariant `P`, and every `u ∈ [1/4, 3/4]`,
     `(1 / 64) * Real.log |Λ| * μ_u(P) * (1 - μ_u(P)) ≤ deriv (finErasureProb Λ P) u`.
   - `rmExitFunc_deriv_ge_linear`: unconditional linear-in-`n` sharp-threshold derivative bound
     for Reed–Muller EXIT functions `rmExitFunc n k`, isolating the exact remaining gap to
     Anthony's Lemma 3 as the `ln n` factor in `WreathBourgainKalaiHypothesis`.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Anthony2026

/-! ## Section 1: Audit of `a1Param` and Scoped `WreathBourgainKalaiHypothesis` -/

lemma orbitCard_singleton_eq_card {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (htrans : ∀ x y : Λ, ∃ g ∈ Γ, g x = y) (x : Λ) :
    orbitCard Γ ({x} : Finset Λ) = Fintype.card Λ := by
  classical
  unfold orbitCard
  have hEq : orbitFinset Γ ({x} : Finset Λ) = Finset.univ.image (fun y : Λ => ({y} : Finset Λ)) := by
    ext U
    rw [mem_orbitFinset, Finset.mem_image]
    constructor
    · rintro ⟨g, _, rfl⟩
      exact ⟨g x, Finset.mem_univ _, by simp⟩
    · rintro ⟨y, _, rfl⟩
      obtain ⟨g, hg, hgx⟩ := htrans x y
      exact ⟨g, hg, by simp [hgx]⟩
  rw [hEq, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h), Finset.card_univ]

lemma phiParam_one_eq_log_card {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (htrans : ∀ x y : Λ, ∃ g ∈ Γ, g x = y)
    (hne : 1 ≤ Fintype.card Λ) :
    phiParam Γ 1 = Real.log (Fintype.card Λ : ℝ) := by
  unfold phiParam
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Λ)
  have hset : { x : ℝ | ∃ T : Finset Λ, T.card = 1 ∧ x = Real.log (orbitCard Γ T : ℝ) } =
      { Real.log (Fintype.card Λ : ℝ) } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hT
      rw [orbitCard_singleton_eq_card Γ htrans y]
    · rintro rfl
      exact ⟨{x₀}, Finset.card_singleton x₀, by rw [orbitCard_singleton_eq_card Γ htrans x₀]⟩
  rw [hset, csInf_singleton]

lemma orbitCard_le_two_pow {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T : Finset Λ) :
    orbitCard Γ T ≤ 2 ^ Fintype.card Λ := by
  unfold orbitCard
  calc (orbitFinset Γ T).card ≤ (Finset.univ : Finset (Finset Λ)).card := Finset.card_le_univ _
    _ = Fintype.card (Finset Λ) := Finset.card_univ
    _ = 2 ^ Fintype.card Λ := Fintype.card_finset

/-- Non-vacuity and two-sided audit bounds for `a1Param Γ`: for any finite `Λ` with `3 ≤ |Λ|`
    and any transitive `Γ ≤ Perm Λ`, `Real.log |Λ| ≤ a1Param Γ ≤ |Λ| * Real.log 2`. -/
theorem a1Param_bounds_of_transitive {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (htrans : ∀ x y : Λ, ∃ g ∈ Γ, g x = y)
    (hcard : 3 ≤ Fintype.card Λ) :
    Real.log (Fintype.card Λ : ℝ) ≤ a1Param Γ ∧
      a1Param Γ ≤ (Fintype.card Λ : ℝ) * Real.log 2 := by
  have hlog_gt1 : (1 : ℝ) < Real.log (Fintype.card Λ : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : (3 : ℝ) ≤ (Fintype.card Λ : ℝ) := by exact_mod_cast hcard
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hphi1 : phiParam Γ 1 = Real.log (Fintype.card Λ : ℝ) :=
    phiParam_one_eq_log_card Γ htrans (by omega)
  have hmem1 : Real.log (Fintype.card Λ : ℝ) ∈
      { x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ Fintype.card Λ ∧ (s : ℝ) ^ 2 < phiParam Γ s ∧ x = phiParam Γ s } :=
    ⟨1, le_rfl, by omega, by simpa [hphi1] using hlog_gt1, hphi1.symm⟩
  have hupper : ∀ x ∈ { x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ Fintype.card Λ ∧
      (s : ℝ) ^ 2 < phiParam Γ s ∧ x = phiParam Γ s },
      x ≤ (Fintype.card Λ : ℝ) * Real.log 2 := by
    rintro x ⟨s, _, hs2, _, rfl⟩
    obtain ⟨T₀, _, hT₀⟩ := Finset.exists_subset_card_eq (by simpa using hs2 : s ≤ (Finset.univ : Finset Λ).card)
    have hbddB : BddBelow { y : ℝ | ∃ T : Finset Λ, T.card = s ∧ y = Real.log (orbitCard Γ T : ℝ) } := by
      refine ⟨0, ?_⟩
      rintro y ⟨T, _, rfl⟩
      exact Real.log_nonneg (by exact_mod_cast orbitCard_pos Γ T)
    have hle_T₀ : phiParam Γ s ≤ Real.log (orbitCard Γ T₀ : ℝ) :=
      csInf_le hbddB ⟨T₀, hT₀, rfl⟩
    have hle_pow : Real.log (orbitCard Γ T₀ : ℝ) ≤ (Fintype.card Λ : ℝ) * Real.log 2 := by
      have hpos : (0 : ℝ) < (orbitCard Γ T₀ : ℝ) := by exact_mod_cast orbitCard_pos Γ T₀
      have hle : (orbitCard Γ T₀ : ℝ) ≤ (2 : ℝ) ^ Fintype.card Λ := by
        exact_mod_cast orbitCard_le_two_pow Γ T₀
      calc Real.log (orbitCard Γ T₀ : ℝ)
          ≤ Real.log ((2 : ℝ) ^ Fintype.card Λ) := Real.log_le_log hpos hle
        _ = (Fintype.card Λ : ℝ) * Real.log 2 := Real.log_pow 2 (Fintype.card Λ)
    exact hle_T₀.trans hle_pow
  exact ⟨le_csSup ⟨(Fintype.card Λ : ℝ) * Real.log 2, hupper⟩ hmem1,
    csSup_le ⟨Real.log (Fintype.card Λ : ℝ), hmem1⟩ hupper⟩

/-- Weakest scoped Bourgain–Kalai leaf hypothesis actually required by Anthony's Lemma 3:
    quantified only over the wreath-product groups `copyGroup n r = GL(n, 𝔽₂) ≀ S_r` on
    `Fin r × NonzeroCube n` at bounded variance `u ∈ [1/4, 3/4]`, `μ_u(P) ∈ [1/4, 3/4]`. -/
def WreathBourgainKalaiHypothesis : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ (P : Finset (Fin r × NonzeroCube n) → Prop),
        (∀ U V, U ⊆ V → P U → P V) →
        (∀ g ∈ copyGroup n r, ∀ U, P (U.image g) ↔ P U) →
        ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
          finErasureProb (Fin r × NonzeroCube n) P u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
          c * (n : ℝ) * Real.log (n : ℝ) *
            finErasureProb (Fin r × NonzeroCube n) P u *
            (1 - finErasureProb (Fin r × NonzeroCube n) P u) ≤
            deriv (finErasureProb (Fin r × NonzeroCube n) P) u

theorem wreathBourgainKalai_of_bourgainKalai
    (hBK : BourgainKalaiBoundedVarianceHypothesis) :
    WreathBourgainKalaiHypothesis := by
  obtain ⟨c_BK, hc_BK, M₀, hBK_main⟩ := hBK
  refine ⟨c_BK / 4, by positivity, ?_⟩
  have hM₀ : ∀ᶠ n : ℕ in atTop, M₀ ≤ 2 ^ n - 1 ∧ 2 ≤ n := by
    refine (eventually_ge_atTop (max (M₀ + 1) 2)).mono fun n hn => ?_
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  filter_upwards [copyGroup_a1Param_ge, hM₀] with n ha1 ⟨hcard_ge, hn2⟩ r hr1 P hmono hinv u hu hPu
  have hcard_r : M₀ ≤ Fintype.card (Fin r × NonzeroCube n) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_nonzeroCube]
    calc M₀ ≤ 2 ^ n - 1 := hcard_ge
      _ = 1 * (2 ^ n - 1) := (one_mul _).symm
      _ ≤ r * (2 ^ n - 1) := Nat.mul_le_mul_right _ hr1
  have happ := hBK_main (Fin r × NonzeroCube n) hcard_r (copyGroup n r)
    (copyGroup_transitive n r) P hmono hinv u hu hPu
  have ha1_r := ha1 r hr1
  have hvar_nn : 0 ≤ finErasureProb (Fin r × NonzeroCube n) P u *
      (1 - finErasureProb (Fin r × NonzeroCube n) P u) := by
    nlinarith [hPu.1, hPu.2]
  have hstep : c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) *
      (finErasureProb (Fin r × NonzeroCube n) P u *
        (1 - finErasureProb (Fin r × NonzeroCube n) P u)) ≤
      c_BK * a1Param (copyGroup n r) *
      (finErasureProb (Fin r × NonzeroCube n) P u *
        (1 - finErasureProb (Fin r × NonzeroCube n) P u)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1_r hc_BK.le) hvar_nn
  have heq1 : c_BK / 4 * (n : ℝ) * Real.log (n : ℝ) *
      finErasureProb (Fin r × NonzeroCube n) P u *
      (1 - finErasureProb (Fin r × NonzeroCube n) P u) =
      c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) *
      (finErasureProb (Fin r × NonzeroCube n) P u *
        (1 - finErasureProb (Fin r × NonzeroCube n) P u)) := by ring
  have heq2 : c_BK * a1Param (copyGroup n r) *
      (finErasureProb (Fin r × NonzeroCube n) P u *
        (1 - finErasureProb (Fin r × NonzeroCube n) P u)) =
      c_BK * a1Param (copyGroup n r) * finErasureProb (Fin r × NonzeroCube n) P u *
      (1 - finErasureProb (Fin r × NonzeroCube n) P u) := by ring
  linarith

theorem lemma3_of_wreathBourgainKalai (hW : WreathBourgainKalaiHypothesis) :
    Lemma3BourgainKalaiHypothesis := by
  classical
  obtain ⟨c, hc, hev⟩ := hW
  refine ⟨3 * c / 16, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with n hWn hn2 k hk t₀ ht₀
  set α := rmExitFunc n k t₀
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨erasureEventProb_nonneg _ (by linarith [ht₀.1]) (by linarith [ht₀.2]),
     erasureEventProb_le_one _ (by linarith [ht₀.1]) (by linarith [ht₀.2])⟩
  have hderiv_nn : 0 ≤ deriv (rmExitFunc n k) t₀ :=
    deriv_rmExitFunc_nonneg n k (by linarith [ht₀.1]) (by linarith [ht₀.2])
  have hdiff_h : DifferentiableAt ℝ (rmExitFunc n k) t₀ := by
    unfold rmExitFunc exitFunc
    exact (differentiable_erasureEventProb _).differentiableAt
  by_cases hα0 : α = 0
  · simp [α, hα0, hderiv_nn]
  by_cases hα1 : α = 1
  · simp [α, hα1, hderiv_nn]
  have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 (Ne.symm hα0)
  have hα_lt1 : α < 1 := lt_of_le_of_ne hα_mem.2 hα1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hα_half : α ≤ 1 / 2
  · set r : ℕ := Nat.floor (1 / α)
    have hr1 : 1 ≤ r := Nat.le_floor (by push_cast; rw [le_div_iff₀ hα_pos]; linarith [hα_half])
    have hr_le_inv : (r : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
    set β : ℝ → ℝ := finErasureProb (Fin r × NonzeroCube n) (orEvent n k r)
    have hβ_eq : β = fun u => 1 - (1 - rmExitFunc n k u) ^ r := by
      ext u; exact finErasureProb_orEvent n k r u
    have hβ_mem : β t₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [hβ_eq]; exact one_sub_pow_mem_Icc hα_pos hα_half
    have hW_app := hWn r hr1 (orEvent n k r) (orEvent_mono n k r) (orEvent_invariant n k r) t₀ ht₀ hβ_mem
    have hβ_deriv : HasDerivAt β ((r : ℝ) * (1 - α) ^ (r - 1) * deriv (rmExitFunc n k) t₀) t₀ := by
      rw [hβ_eq]
      have h1 : HasDerivAt (fun u => 1 - rmExitFunc n k u) (-deriv (rmExitFunc n k) t₀) t₀ :=
        (hasDerivAt_const t₀ (1 : ℝ)).sub hdiff_h.hasDerivAt |>.congr_deriv (by ring)
      convert (hasDerivAt_const t₀ (1 : ℝ)).sub (h1.pow r) using 1
      ring
    have hβ'_le : deriv β t₀ ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      rw [hβ_deriv.deriv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg r) (pow_le_one₀ (by linarith) (by linarith))) hderiv_nn
    have hvar : (3 / 16 : ℝ) ≤ β t₀ * (1 - β t₀) := by nlinarith [hβ_mem.1, hβ_mem.2]
    have hprod_lb : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      have h1 : c * (n : ℝ) * Real.log (n : ℝ) * (3 / 16) ≤
          c * (n : ℝ) * Real.log (n : ℝ) * (β t₀ * (1 - β t₀)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      have heq1 : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) = c * (n : ℝ) * Real.log (n : ℝ) * (3 / 16) := by ring
      have heq2 : c * (n : ℝ) * Real.log (n : ℝ) * (β t₀ * (1 - β t₀)) =
          c * (n : ℝ) * Real.log (n : ℝ) * β t₀ * (1 - β t₀) := by ring
      linarith [h1, hW_app, hβ'_le]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hα_le_invr : α ≤ 1 / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_right hr_le_inv hα_pos.le
      rwa [div_mul_cancel₀ _ hα_pos.ne', mul_comm] at this
    have hstep2 : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * α ≤ deriv (rmExitFunc n k) t₀ := by
      have hdiv : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤ deriv (rmExitFunc n k) t₀ :=
        (div_le_iff₀ hr_pos).mpr (by linarith)
      calc 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * α
          ≤ 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * (1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hα_le_invr (by positivity)
        _ = 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) := by ring
        _ ≤ deriv (rmExitFunc n k) t₀ := hdiv
    have hnn2 : 0 ≤ 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * α := by positivity
    nlinarith
  · set α' := 1 - α
    have hα'_pos : 0 < α' := by linarith
    have hα'_half : α' ≤ 1 / 2 := by linarith
    set r : ℕ := Nat.floor (1 / α')
    have hr1 : 1 ≤ r := Nat.le_floor (by push_cast; rw [le_div_iff₀ hα'_pos]; linarith [hα'_half])
    have hr_le_inv : (r : ℝ) ≤ 1 / α' := Nat.floor_le (by positivity)
    set γ : ℝ → ℝ := finErasureProb (Fin r × NonzeroCube n) (andEvent n k r)
    have hγ_eq : γ = fun u => (rmExitFunc n k u) ^ r := by
      ext u; exact finErasureProb_andEvent n k r u
    have hγ_mem : γ t₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [hγ_eq]
      have h1 := one_sub_pow_mem_Icc hα'_pos hα'_half
      have heq : 1 - α' = α := by ring
      rw [heq] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hW_app := hWn r hr1 (andEvent n k r) (andEvent_mono n k r) (andEvent_invariant n k r) t₀ ht₀ hγ_mem
    have hγ_deriv : HasDerivAt γ ((r : ℝ) * α ^ (r - 1) * deriv (rmExitFunc n k) t₀) t₀ := by
      rw [hγ_eq]; exact hdiff_h.hasDerivAt.pow r
    have hγ'_le : deriv γ t₀ ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      rw [hγ_deriv.deriv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg r) (pow_le_one₀ hα_pos.le hα_lt1.le)) hderiv_nn
    have hvar : (3 / 16 : ℝ) ≤ γ t₀ * (1 - γ t₀) := by nlinarith [hγ_mem.1, hγ_mem.2]
    have hprod_lb : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      have h1 : c * (n : ℝ) * Real.log (n : ℝ) * (3 / 16) ≤
          c * (n : ℝ) * Real.log (n : ℝ) * (γ t₀ * (1 - γ t₀)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      have heq1 : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) = c * (n : ℝ) * Real.log (n : ℝ) * (3 / 16) := by ring
      have heq2 : c * (n : ℝ) * Real.log (n : ℝ) * (γ t₀ * (1 - γ t₀)) =
          c * (n : ℝ) * Real.log (n : ℝ) * γ t₀ * (1 - γ t₀) := by ring
      linarith [h1, hW_app, hγ'_le]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hα'_le_invr : α' ≤ 1 / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_right hr_le_inv hα'_pos.le
      rwa [div_mul_cancel₀ _ hα'_pos.ne', mul_comm] at this
    have hstep2 : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * α' ≤ deriv (rmExitFunc n k) t₀ := by
      have hdiv : 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤ deriv (rmExitFunc n k) t₀ :=
        (div_le_iff₀ hr_pos).mpr (by linarith)
      calc 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * α'
          ≤ 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * (1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hα'_le_invr (by positivity)
        _ = 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) := by ring
        _ ≤ deriv (rmExitFunc n k) t₀ := hdiv
    have hnn2 : 0 ≤ 3 * c / 16 * (n : ℝ) * Real.log (n : ℝ) * α' := by positivity
    nlinarith

theorem upperHalfCeil_of_wreathBourgainKalai (hW : WreathBourgainKalaiHypothesis) :
    ThresholdDegreeUpperHalfCeilHypothesis :=
  upperHalfCeil_of_lemma3 (lemma3_of_wreathBourgainKalai hW)

theorem cor_gap_of_wreathBourgainKalai (hW : WreathBourgainKalaiHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (𝓝 1) :=
  cor_gap_of_lemma3 (lemma3_of_wreathBourgainKalai hW) hε

/-! ## Section 2: `u`-Biased Fourier Analysis and `(2, 4)` Bonami–Beckner Hypercontractivity -/

/-- The `u`-biased product weight on `Finset Λ`. -/
def biasedWeight {Λ : Type*} [Fintype Λ] (u : ℝ) (U : Finset Λ) : ℝ :=
  u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card)

lemma biasedWeight_nonneg {Λ : Type*} [Fintype Λ] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (U : Finset Λ) : 0 ≤ biasedWeight u U := by
  unfold biasedWeight; exact mul_nonneg (pow_nonneg hu0 _) (pow_nonneg (by linarith) _)

/-- The `u`-biased expectation `E_u[f]` on `Finset Λ`. -/
def biasedExpect (Λ : Type*) [Fintype Λ] (u : ℝ) (f : Finset Λ → ℝ) : ℝ :=
  ∑ U : Finset Λ, biasedWeight u U * f U

/-- Single-coordinate `u`-biased orthonormal character `φ_u`:
    `√((1 - u) / u)` if `i ∈ U`, `-√(u / (1 - u))` if `i ∉ U`. -/
def biasedCoordChar (u : ℝ) (b : Bool) : ℝ :=
  if b then Real.sqrt ((1 - u) / u) else -Real.sqrt (u / (1 - u))

/-- `u`-biased Walsh character `χ_S^{(u)}(U) = ∏_{i ∈ S} φ_u(i ∈ U)`. -/
def biasedChar {Λ : Type*} [DecidableEq Λ] (u : ℝ) (S U : Finset Λ) : ℝ :=
  ∏ i ∈ S, biasedCoordChar u (decide (i ∈ U))

/-- `u`-biased Fourier coefficient `f̂^{(u)}(S) = E_u[f · χ_S^{(u)}]`. -/
def biasedFourier (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (u : ℝ) (f : Finset Λ → ℝ)
    (S : Finset Λ) : ℝ :=
  biasedExpect Λ u (fun U => f U * biasedChar u S U)

/-- `u`-biased noise operator `(T_ρ^{(u)} f)(U) = ∑_S ρ^{|S|} f̂^{(u)}(S) χ_S^{(u)}(U)`. -/
def biasedNoiseOp (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (u ρ : ℝ) (f : Finset Λ → ℝ)
    (U : Finset Λ) : ℝ :=
  ∑ S : Finset Λ, ρ ^ S.card * biasedFourier Λ u f S * biasedChar u S U

lemma mul_biasedCoordChar_true {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * biasedCoordChar u true = Real.sqrt (u * (1 - u)) := by
  unfold biasedCoordChar; simp only [↓reduceIte]
  have h1 : 0 < 1 - u := by linarith
  rw [Real.sqrt_div h1.le, Real.sqrt_mul hu0.le]
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
  field_simp; nlinarith [Real.sq_sqrt hu0.le]

lemma mul_biasedCoordChar_false {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - u) * biasedCoordChar u false = -Real.sqrt (u * (1 - u)) := by
  unfold biasedCoordChar; simp only [Bool.false_eq_true, ↓reduceIte, mul_neg]
  congr 1
  have h1 : 0 < 1 - u := by linarith
  rw [Real.sqrt_div hu0.le, Real.sqrt_mul hu0.le]
  have hs1 : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp; nlinarith [Real.sq_sqrt h1.le]

lemma biasedCoordChar_mean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * biasedCoordChar u true + (1 - u) * biasedCoordChar u false = 0 := by
  rw [mul_biasedCoordChar_true hu0 hu1, mul_biasedCoordChar_false hu0 hu1]; ring

lemma biasedCoordChar_sq_mean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * (biasedCoordChar u true) ^ 2 + (1 - u) * (biasedCoordChar u false) ^ 2 = 1 := by
  unfold biasedCoordChar
  simp only [↓reduceIte, Bool.false_eq_true, neg_sq]
  have h1 : 0 < 1 - u := by linarith
  rw [Real.sq_sqrt (div_nonneg h1.le hu0.le), Real.sq_sqrt (div_nonneg hu0.le h1.le)]
  field_simp; ring

lemma biasedCoordChar_cube_mean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * (biasedCoordChar u true) ^ 3 + (1 - u) * (biasedCoordChar u false) ^ 3 =
      (1 - 2 * u) / Real.sqrt (u * (1 - u)) := by
  unfold biasedCoordChar
  simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : 0 < 1 - u := by linarith
  have hA : Real.sqrt ((1 - u) / u) ^ 3 = ((1 - u) / u) * Real.sqrt ((1 - u) / u) := by
    rw [pow_succ, Real.sq_sqrt (div_nonneg h1.le hu0.le)]
  have hB : (-Real.sqrt (u / (1 - u))) ^ 3 = -(u / (1 - u)) * Real.sqrt (u / (1 - u)) := by
    have : (-Real.sqrt (u / (1 - u))) ^ 3 = -(Real.sqrt (u / (1 - u)) ^ 2 * Real.sqrt (u / (1 - u))) := by ring
    rw [this, Real.sq_sqrt (div_nonneg hu0.le h1.le)]; ring
  rw [hA, hB]
  have hs1 : Real.sqrt ((1 - u) / u) = (1 - u) / Real.sqrt (u * (1 - u)) := by
    rw [Real.sqrt_div h1.le, Real.sqrt_mul hu0.le]
    have hsp : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    field_simp
    exact Real.sq_sqrt h1.le
  have hs2 : Real.sqrt (u / (1 - u)) = u / Real.sqrt (u * (1 - u)) := by
    rw [Real.sqrt_div hu0.le, Real.sqrt_mul hu0.le]
    have hsp : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    field_simp
    exact Real.sq_sqrt hu0.le
  rw [hs1, hs2]
  have hprod : Real.sqrt (u * (1 - u)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hu0 h1)).ne'
  field_simp; ring

lemma biasedCoordChar_fourth_mean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * (biasedCoordChar u true) ^ 4 + (1 - u) * (biasedCoordChar u false) ^ 4 =
      (1 - 3 * u * (1 - u)) / (u * (1 - u)) := by
  unfold biasedCoordChar
  simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : 0 < 1 - u := by linarith
  have h4a : Real.sqrt ((1 - u) / u) ^ 4 = ((1 - u) / u) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_nonneg h1.le hu0.le)]
  have h4b : (-Real.sqrt (u / (1 - u))) ^ 4 = (u / (1 - u)) ^ 2 := by
    rw [show (-Real.sqrt (u / (1 - u))) ^ 4 = (Real.sqrt (u / (1 - u)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (div_nonneg hu0.le h1.le)]
  rw [h4a, h4b]
  field_simp; ring

/-- **Two-point `u`-biased `(2, 4)` Bonami–Beckner hypercontractivity at `ρ = 1 / 2`**:
    for all `u ∈ [1/4, 3/4]` and `a, b ∈ ℝ`,
    `E_u[(a + (1/2) b φ_u)^4] ≤ (a^2 + b^2)^2`. -/
theorem twoPoint_biased_hypercontractive {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (a b : ℝ) :
    u * (a + (1 / 2) * b * biasedCoordChar u true) ^ 4 +
      (1 - u) * (a + (1 / 2) * b * biasedCoordChar u false) ^ 4 ≤
      (a ^ 2 + b ^ 2) ^ 2 := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  set X1 := biasedCoordChar u true
  set X0 := biasedCoordChar u false
  have h1 : u * X1 + (1 - u) * X0 = 0 := biasedCoordChar_mean hu0 hu1
  have h2 : u * X1 ^ 2 + (1 - u) * X0 ^ 2 = 1 := biasedCoordChar_sq_mean hu0 hu1
  have h3 : u * X1 ^ 3 + (1 - u) * X0 ^ 3 = (1 - 2 * u) / Real.sqrt (u * (1 - u)) :=
    biasedCoordChar_cube_mean hu0 hu1
  have h4 : u * X1 ^ 4 + (1 - u) * X0 ^ 4 = (1 - 3 * u * (1 - u)) / (u * (1 - u)) :=
    biasedCoordChar_fourth_mean hu0 hu1
  -- Expand LHS in powers of `a, b`
  have hexp : u * (a + (1 / 2) * b * X1) ^ 4 + (1 - u) * (a + (1 / 2) * b * X0) ^ 4 =
      a ^ 4 + (3 / 2) * a ^ 2 * b ^ 2 + (1 / 2) * a * b ^ 3 * ((1 - 2 * u) / Real.sqrt (u * (1 - u))) +
        (1 / 16) * b ^ 4 * ((1 - 3 * u * (1 - u)) / (u * (1 - u))) := by
    linear_combination 2 * a ^ 3 * b * h1 + (3 / 2) * a ^ 2 * b ^ 2 * h2 +
      (1 / 2) * a * b ^ 3 * h3 + (1 / 16) * b ^ 4 * h4
  rw [hexp]
  -- Bounds on `u(1 - u) ≥ 3/16`, `|(1 - 2u) / √(u(1-u))| ≤ 2`, `(1 - 3u(1-u)) / (u(1-u)) ≤ 3`
  have hprod_ge : (3 / 16 : ℝ) ≤ u * (1 - u) := by nlinarith [hu.1, hu.2]
  have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt (u * (1 - u)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hc3 : |(1 - 2 * u) / Real.sqrt (u * (1 - u))| ≤ 2 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith)), div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have habs : |1 - 2 * u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    linarith
  have hc4 : (1 - 3 * u * (1 - u)) / (u * (1 - u)) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  -- `(1/2) a b^3 c3 ≤ |a b| b^2 ≤ (1/2) (a^2 b^2 + b^4)`
  have hcross : (1 / 2) * a * b ^ 3 * ((1 - 2 * u) / Real.sqrt (u * (1 - u))) ≤
      (1 / 2) * (a ^ 2 * b ^ 2 + b ^ 4) := by
    have hle1 : (1 / 2) * a * b ^ 3 * ((1 - 2 * u) / Real.sqrt (u * (1 - u))) ≤
        |(1 / 2) * a * b ^ 3 * ((1 - 2 * u) / Real.sqrt (u * (1 - u)))| := le_abs_self _
    have hle2 : |(1 / 2) * a * b ^ 3 * ((1 - 2 * u) / Real.sqrt (u * (1 - u)))| ≤ |a| * |b| * b ^ 2 := by
      have heq : |(1 / 2) * a * b ^ 3 * ((1 - 2 * u) / Real.sqrt (u * (1 - u)))| =
          (1 / 2) * |a| * |b| * b ^ 2 * |(1 - 2 * u) / Real.sqrt (u * (1 - u))| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
        have : |b| ^ 3 = |b| * b ^ 2 := by rw [pow_succ, sq_abs]; ring
        rw [this]; ring
      rw [heq]
      have hnn : 0 ≤ (1 / 2) * |a| * |b| * b ^ 2 := by positivity
      nlinarith
    have hamgm : |a| * |b| ≤ (1 / 2) * (a ^ 2 + b ^ 2) := by
      have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs a, sq_abs b]
    have hmul : |a| * |b| * b ^ 2 ≤ (1 / 2) * (a ^ 2 + b ^ 2) * b ^ 2 :=
      mul_le_mul_of_nonneg_right hamgm (sq_nonneg b)
    linarith
  have hb4 : (1 / 16) * b ^ 4 * ((1 - 3 * u * (1 - u)) / (u * (1 - u))) ≤ (3 / 16) * b ^ 4 := by
    have : 0 ≤ (1 / 16) * b ^ 4 := by positivity
    nlinarith
  nlinarith [sq_nonneg (b ^ 2)]


/-! ## Section 3: Tensorized `u`-Biased `(2, 4)` Hypercontractivity and Fourier Identities -/

/-- Equivalence `Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m)` splitting off coordinate `0`. -/
def splitFinset (m : ℕ) : Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m) where
  toFun U := (decide ((0 : Fin (m + 1)) ∈ U), U.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h))
  invFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb m)) else p.2.map (Fin.succEmb m)
  left_inv U := by
    ext i
    refine Fin.cases ?_ ?_ i
    · by_cases h0 : (0 : Fin (m + 1)) ∈ U <;> simp [h0]
    · intro j; by_cases h0 : (0 : Fin (m + 1)) ∈ U <;> (simp [h0, Fin.succ_ne_zero, Fin.succEmb]; exact Finset.mem_preimage)
  right_inv p := by
    rcases p with ⟨b, V⟩
    cases b <;> ext <;> simp [Fin.succ_ne_zero]

lemma card_splitFinset_symm (m : ℕ) (b : Bool) (V : Finset (Fin m)) :
    ((splitFinset m).symm (b, V)).card = (if b then 1 else 0) + V.card := by
  cases b
  · simp [splitFinset]
  · have h0 : (0 : Fin (m + 1)) ∉ V.map (Fin.succEmb m) := by simp
    simp [splitFinset, Finset.card_insert_of_notMem h0, add_comm]

lemma biasedExpect_succ (m : ℕ) (u : ℝ) (f : Finset (Fin (m + 1)) → ℝ) :
    biasedExpect (Fin (m + 1)) u f =
      u * biasedExpect (Fin m) u (fun V => f ((splitFinset m).symm (true, V))) +
        (1 - u) * biasedExpect (Fin m) u (fun V => f ((splitFinset m).symm (false, V))) := by
  unfold biasedExpect biasedWeight
  rw [← (splitFinset m).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun V _ => ?_
    rw [card_splitFinset_symm]; simp only [↓reduceIte, Fintype.card_fin]
    have hsub : m + 1 - (1 + V.card) = m - V.card := by omega
    rw [hsub, pow_add, pow_one]; ring
  · refine Finset.sum_congr rfl fun V _ => ?_
    rw [card_splitFinset_symm]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Fintype.card_fin]
    have hle : V.card ≤ m := by simpa using Finset.card_le_univ V
    have hsub : m + 1 - V.card = (m - V.card) + 1 := by omega
    rw [hsub, pow_succ]; ring

lemma biasedExpect_zero (u : ℝ) (f : Finset (Fin 0) → ℝ) :
    biasedExpect (Fin 0) u f = f ∅ := by
  unfold biasedExpect biasedWeight
  simp [Finset.eq_empty_of_isEmpty]

lemma biasedExpect_congr_equiv {Λ₁ Λ₂ : Type*} [Fintype Λ₁] [Fintype Λ₂]
    [DecidableEq Λ₁] [DecidableEq Λ₂] (e : Λ₁ ≃ Λ₂) (u : ℝ) (f : Finset Λ₂ → ℝ) :
    biasedExpect Λ₂ u f = biasedExpect Λ₁ u (fun U => f (U.map e.toEmbedding)) := by
  unfold biasedExpect biasedWeight
  let eF : Finset Λ₁ ≃ Finset Λ₂ := Equiv.finsetCongr e
  rw [← eF.sum_comp]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h1 : eF U = U.map e.toEmbedding := rfl
  rw [h1, Finset.card_map, Fintype.card_congr e]

lemma biasedChar_splitFinset (m : ℕ) (u : ℝ) (bS bU : Bool) (S V : Finset (Fin m)) :
    biasedChar u ((splitFinset m).symm (bS, S)) ((splitFinset m).symm (bU, V)) =
      (if bS then biasedCoordChar u bU else 1) * biasedChar u S V := by
  unfold biasedChar
  have hsub : ∀ j ∈ S, decide (Fin.succ j ∈ (splitFinset m).symm (bU, V)) = decide (j ∈ V) := by
    intro j _; cases bU <;> simp [splitFinset]
  cases bS
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    change (∏ i ∈ S.map (Fin.succEmb m), biasedCoordChar u (decide (i ∈ (splitFinset m).symm (bU, V)))) = _
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j hj => by simp only [Fin.succEmb]; exact congrArg (biasedCoordChar u) (hsub j hj)
  · simp only [↓reduceIte]
    change (∏ i ∈ insert 0 (S.map (Fin.succEmb m)), biasedCoordChar u (decide (i ∈ (splitFinset m).symm (bU, V)))) = _
    have h0 : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := by simp
    rw [Finset.prod_insert h0, Finset.prod_map]
    congr 1
    · cases bU <;> simp [splitFinset]
    · refine Finset.prod_congr rfl fun j hj => by simp only [Fin.succEmb]; exact congrArg (biasedCoordChar u) (hsub j hj)

/-- Orthonormality of `biasedChar u` on `Fin m`. -/
lemma biasedExpect_char_mul_char_fin (m : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (S T : Finset (Fin m)) :
    biasedExpect (Fin m) u (fun U => biasedChar u S U * biasedChar u T U) =
      if S = T then 1 else 0 := by
  induction m with
  | zero =>
    rw [biasedExpect_zero, Subsingleton.elim S ∅, Subsingleton.elim T ∅]
    simp [biasedChar]
  | succ m ih =>
    rw [biasedExpect_succ]
    set bS := (splitFinset m S).1; set S' := (splitFinset m S).2
    set bT := (splitFinset m T).1; set T' := (splitFinset m T).2
    have hS : S = (splitFinset m).symm (bS, S') := ((splitFinset m).symm_apply_apply S).symm
    have hT : T = (splitFinset m).symm (bT, T') := ((splitFinset m).symm_apply_apply T).symm
    have hEq : (S = T) ↔ (bS = bT ∧ S' = T') := by
      rw [← (splitFinset m).injective.eq_iff, Prod.ext_iff]
    rw [hS, hT]
    simp_rw [biasedChar_splitFinset]
    have hpull : ∀ b : Bool,
        biasedExpect (Fin m) u (fun V =>
          ((if bS then biasedCoordChar u b else 1) * biasedChar u S' V) *
          ((if bT then biasedCoordChar u b else 1) * biasedChar u T' V)) =
        (if bS then biasedCoordChar u b else 1) * (if bT then biasedCoordChar u b else 1) *
          (if S' = T' then 1 else 0) := by
      intro b
      rw [← ih S' T']
      unfold biasedExpect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => by ring
    rw [hpull true, hpull false]
    have hbit : u * ((if bS then biasedCoordChar u true else 1) * (if bT then biasedCoordChar u true else 1)) +
        (1 - u) * ((if bS then biasedCoordChar u false else 1) * (if bT then biasedCoordChar u false else 1)) =
        if bS = bT then 1 else 0 := by
      cases bS <;> cases bT <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, one_mul, Bool.true_eq_false]
      · ring
      · exact biasedCoordChar_mean hu0 hu1
      · exact biasedCoordChar_mean hu0 hu1
      · have hsq := biasedCoordChar_sq_mean hu0 hu1
        linarith [show biasedCoordChar u true * biasedCoordChar u true = (biasedCoordChar u true) ^ 2 by ring,
          show biasedCoordChar u false * biasedCoordChar u false = (biasedCoordChar u false) ^ 2 by ring]
    have hlhs : u * ((if bS then biasedCoordChar u true else 1) * (if bT then biasedCoordChar u true else 1) *
          (if S' = T' then 1 else 0)) +
        (1 - u) * ((if bS then biasedCoordChar u false else 1) * (if bT then biasedCoordChar u false else 1) *
          (if S' = T' then 1 else 0)) =
        (if bS = bT then 1 else 0) * (if S' = T' then 1 else 0) := by
      rw [← hbit]; ring
    rw [hlhs, ← hS, ← hT]
    by_cases h1 : bS = bT <;> by_cases h2 : S' = T' <;> simp [hEq, h1, h2]

lemma biasedExpect_char_mul_char {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (S T : Finset Λ) :
    biasedExpect Λ u (fun U => biasedChar u S U * biasedChar u T U) =
      if S = T then 1 else 0 := by
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  rw [biasedExpect_congr_equiv e]
  let S' := S.preimage e (e.injective.injOn)
  let T' := T.preimage e (e.injective.injOn)
  have hchar : ∀ (A : Finset Λ) (V : Finset (Fin (Fintype.card Λ))),
      biasedChar u A (V.map e.toEmbedding) = biasedChar u (A.preimage e e.injective.injOn) V := by
    intro A V
    unfold biasedChar
    refine Finset.prod_bij (fun i _ => e.symm i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_preimage.mpr (by simpa using hi)
    · intro i₁ _ i₂ _ h; exact e.symm.injective h
    · intro j hj; exact ⟨e j, Finset.mem_preimage.mp hj, e.symm_apply_apply j⟩
    · intro i _
      have : (i ∈ V.map e.toEmbedding) ↔ (e.symm i ∈ V) := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨j, hj, rfl⟩; simpa using hj
        · intro h; exact ⟨e.symm i, h, e.apply_symm_apply i⟩
      simp only [this]
  simp_rw [hchar]
  rw [biasedExpect_char_mul_char_fin (Fintype.card Λ) hu0 hu1]
  have hEq : (S.preimage e e.injective.injOn = T.preimage e e.injective.injOn) ↔ (S = T) := by
    constructor
    · intro h; ext x; have := Finset.ext_iff.mp h (e.symm x); simpa using this
    · intro h; subst h; rfl
  simp [hEq]

/-- Fourier expansion: `f U = ∑ S, biasedFourier Λ u f S * biasedChar u S U`. -/
lemma biasedFourier_expansion {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (f : Finset Λ → ℝ) (U : Finset Λ) :
    f U = ∑ S : Finset Λ, biasedFourier Λ u f S * biasedChar u S U := by
  -- Both sides agree in inner product with every `biasedChar u T`, and `biasedChar u` spans `Finset Λ → ℝ`.
  -- Direct check: `∑_S χ_S(U) χ_S(V) = (biasedWeight u U)⁻¹ · δ_{U, V}`!
  -- Actually even simpler: linear independence of `2^{|Λ|}` orthonormal vectors in a `2^{|Λ|}`-dim space!
  let b : Finset Λ → (Finset Λ → ℝ) := fun S U => biasedChar u S U
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc T
    have h0 : biasedExpect Λ u (fun U => (∑ S : Finset Λ, c S • b S) U * b T U) = 0 := by
      rw [hc]; simp [biasedExpect]
    have hexp : biasedExpect Λ u (fun U => (∑ S : Finset Λ, c S • b S) U * b T U) = c T := by
      unfold biasedExpect
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ S : Finset Λ,
          ∑ U : Finset Λ, biasedWeight u U * (c S * b S U * b T U) =
            c S * biasedExpect Λ u (fun U => biasedChar u S U * biasedChar u T U) := fun S => by
        unfold biasedExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by ring
      simp_rw [hterm, biasedExpect_char_mul_char hu0 hu1]
      simp
    linarith
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))
  have hf_mem : f ∈ Submodule.span ℝ (Set.range b) := hspan ▸ Submodule.mem_top
  let bas := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hf_eq : f = ∑ S : Finset Λ, bas.repr f S • b S := by
    simpa [bas] using (bas.sum_repr f).symm
  have hcoeff : ∀ T : Finset Λ, biasedFourier Λ u f T = bas.repr f T := by
    intro T
    conv_lhs => rw [hf_eq]
    unfold biasedFourier biasedExpect
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ S : Finset Λ,
        ∑ U : Finset Λ, biasedWeight u U * (bas.repr f S * b S U * biasedChar u T U) =
          bas.repr f S * biasedExpect Λ u (fun U => biasedChar u S U * biasedChar u T U) := fun S => by
      unfold biasedExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by ring
    simp_rw [hterm, biasedExpect_char_mul_char hu0 hu1]
    simp
  conv_lhs => rw [hf_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ => by rw [hcoeff S]

/-- Parseval identity for `u`-biased expectation. -/
lemma biasedExpect_mul_eq_sum_fourier {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (f g : Finset Λ → ℝ) :
    biasedExpect Λ u (fun U => f U * g U) =
      ∑ S : Finset Λ, biasedFourier Λ u f S * biasedFourier Λ u g S := by
  conv_lhs =>
    arg 3; ext U
    rw [biasedFourier_expansion hu0 hu1 f U]
  unfold biasedExpect
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold biasedFourier biasedExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => by ring

lemma biasedExpect_sq_eq_sum_fourier_sq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (f : Finset Λ → ℝ) :
    biasedExpect Λ u (fun U => (f U) ^ 2) =
      ∑ S : Finset Λ, (biasedFourier Λ u f S) ^ 2 := by
  simpa [sq] using biasedExpect_mul_eq_sum_fourier hu0 hu1 f f

lemma biasedFourier_noiseOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (ρ : ℝ) (f : Finset Λ → ℝ) (T : Finset Λ) :
    biasedFourier Λ u (biasedNoiseOp Λ u ρ f) T = ρ ^ T.card * biasedFourier Λ u f T := by
  unfold biasedFourier biasedNoiseOp biasedExpect
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S : Finset Λ,
      ∑ U : Finset Λ, biasedWeight u U * (ρ ^ S.card * biasedFourier Λ u f S * biasedChar u S U * biasedChar u T U) =
        ρ ^ S.card * biasedFourier Λ u f S * biasedExpect Λ u (fun U => biasedChar u S U * biasedChar u T U) := fun S => by
    unfold biasedExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by ring
  have hrew : ∀ S : Finset Λ,
      ∑ U : Finset Λ, biasedWeight u U * (ρ ^ S.card * biasedFourier Λ u f S * biasedChar u S U * biasedChar u T U) =
        ρ ^ S.card * biasedFourier Λ u f S * (if S = T then 1 else 0) := fun S => by
    rw [hterm S, biasedExpect_char_mul_char hu0 hu1]
  trans ∑ S : Finset Λ, ρ ^ S.card * biasedFourier Λ u f S * (if S = T then 1 else 0)
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← hrew S]
  · simp [mul_ite, biasedFourier, biasedExpect, Finset.mul_sum]

lemma biasedNoiseOp_comp {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (ρ₁ ρ₂ : ℝ) (f : Finset Λ → ℝ) (U : Finset Λ) :
    biasedNoiseOp Λ u ρ₁ (biasedNoiseOp Λ u ρ₂ f) U = biasedNoiseOp Λ u (ρ₁ * ρ₂) f U := by
  conv_lhs => unfold biasedNoiseOp
  unfold biasedNoiseOp
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show (fun U => ∑ S, ρ₂ ^ S.card * biasedFourier Λ u f S * biasedChar u S U) = biasedNoiseOp Λ u ρ₂ f from rfl,
    biasedFourier_noiseOp hu0 hu1, mul_pow]; ring

/-- Cauchy–Schwarz for `biasedExpect`. -/
lemma biasedExpect_mul_le_sqrt {Λ : Type*} [Fintype Λ] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (A B : Finset Λ → ℝ) :
    biasedExpect Λ u (fun U => A U * B U) ≤
      Real.sqrt (biasedExpect Λ u (fun U => (A U) ^ 2)) *
        Real.sqrt (biasedExpect Λ u (fun U => (B U) ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset Λ))
    (fun U => Real.sqrt (biasedWeight u U) * A U)
    (fun U => Real.sqrt (biasedWeight u U) * B U)
  have h1 : ∑ U : Finset Λ, (Real.sqrt (biasedWeight u U) * A U) * (Real.sqrt (biasedWeight u U) * B U) =
      biasedExpect Λ u (fun U => A U * B U) := by
    unfold biasedExpect
    refine Finset.sum_congr rfl fun U _ => ?_
    have hw := biasedWeight_nonneg hu0 hu1 U
    calc Real.sqrt (biasedWeight u U) * A U * (Real.sqrt (biasedWeight u U) * B U)
        = (Real.sqrt (biasedWeight u U) * Real.sqrt (biasedWeight u U)) * (A U * B U) := by ring
      _ = biasedWeight u U * (A U * B U) := by rw [Real.mul_self_sqrt hw]
  have h2 : ∑ U : Finset Λ, (Real.sqrt (biasedWeight u U) * A U) ^ 2 =
      biasedExpect Λ u (fun U => (A U) ^ 2) := by
    unfold biasedExpect
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [mul_pow, Real.sq_sqrt (biasedWeight_nonneg hu0 hu1 U)]
  have h3 : ∑ U : Finset Λ, (Real.sqrt (biasedWeight u U) * B U) ^ 2 =
      biasedExpect Λ u (fun U => (B U) ^ 2) := by
    unfold biasedExpect
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [mul_pow, Real.sq_sqrt (biasedWeight_nonneg hu0 hu1 U)]
  rw [h1, h2, h3] at hcs
  have hA : 0 ≤ biasedExpect Λ u (fun U => (A U) ^ 2) :=
    Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0 hu1 U) (sq_nonneg _)
  have hB : 0 ≤ biasedExpect Λ u (fun U => (B U) ^ 2) :=
    Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0 hu1 U) (sq_nonneg _)
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hcs

/-- Minkowski's inequality in `L^2(biasedExpect)`:
    `√E[(A + B)^2] ≤ √E[A^2] + √E[B^2]`. -/
lemma sqrt_biasedExpect_add_sq_le {Λ : Type*} [Fintype Λ] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (A B : Finset Λ → ℝ) :
    Real.sqrt (biasedExpect Λ u (fun U => (A U + B U) ^ 2)) ≤
      Real.sqrt (biasedExpect Λ u (fun U => (A U) ^ 2)) +
        Real.sqrt (biasedExpect Λ u (fun U => (B U) ^ 2)) := by
  have hA : 0 ≤ biasedExpect Λ u (fun U => (A U) ^ 2) :=
    Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0 hu1 U) (sq_nonneg _)
  have hB : 0 ≤ biasedExpect Λ u (fun U => (B U) ^ 2) :=
    Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0 hu1 U) (sq_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  have hexp : biasedExpect Λ u (fun U => (A U + B U) ^ 2) =
      biasedExpect Λ u (fun U => (A U) ^ 2) +
        2 * biasedExpect Λ u (fun U => A U * B U) +
        biasedExpect Λ u (fun U => (B U) ^ 2) := by
    unfold biasedExpect
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [hexp]
  have hcs := biasedExpect_mul_le_sqrt hu0 hu1 A B
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- **Tensorized `u`-biased `(2, 4)` Bonami–Beckner hypercontractivity on `Fin m`**:
    for all `u ∈ [1/4, 3/4]` and `f : Finset (Fin m) → ℝ`,
    `E_u[(T_{1/2}^{(u)} f)^4] ≤ (E_u[f^2])^2`. -/
theorem biased_hypercontractive_two_four_fin (m : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (f : Finset (Fin m) → ℝ) :
    biasedExpect (Fin m) u (fun U => (biasedNoiseOp (Fin m) u (1 / 2) f U) ^ 4) ≤
      (biasedExpect (Fin m) u (fun U => (f U) ^ 2)) ^ 2 := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  induction m with
  | zero =>
    rw [biasedExpect_zero, biasedExpect_zero]
    have hT : biasedNoiseOp (Fin 0) u (1 / 2) f ∅ = f ∅ := by
      unfold biasedNoiseOp biasedFourier
      rw [Finset.sum_eq_single ∅]
      · rw [biasedExpect_zero]; simp [biasedChar]
      · intro S _ hne; exact absurd (Subsingleton.elim S ∅) hne
      · intro h; exact absurd (Finset.mem_univ ∅) h
    rw [hT]; ring_nf; exact le_rfl
  | succ m ih =>
    -- Decompose `f` along bit 0 as `f(b, V) = g(V) + h(V) * φ_u(b)`
    let f1 : Finset (Fin m) → ℝ := fun V => f ((splitFinset m).symm (true, V))
    let f0 : Finset (Fin m) → ℝ := fun V => f ((splitFinset m).symm (false, V))
    let g : Finset (Fin m) → ℝ := fun V => u * f1 V + (1 - u) * f0 V
    let h : Finset (Fin m) → ℝ := fun V => Real.sqrt (u * (1 - u)) * (f1 V - f0 V)
    have hdecomp : ∀ (b : Bool) (V : Finset (Fin m)),
        f ((splitFinset m).symm (b, V)) = g V + h V * biasedCoordChar u b := by
      intro b V
      cases b
      · change f0 V = g V + h V * biasedCoordChar u false
        simp only [g, h, biasedCoordChar, Bool.false_eq_true, ↓reduceIte]
        have hs : Real.sqrt (u * (1 - u)) * Real.sqrt (u / (1 - u)) = u := by
          rw [← Real.sqrt_mul (mul_nonneg hu0.le (by linarith))]
          have h1 : 1 - u ≠ 0 := by linarith
          have : u * (1 - u) * (u / (1 - u)) = u ^ 2 := by field_simp
          rw [this, Real.sqrt_sq hu0.le]
        linear_combination (f1 V - f0 V) * hs
      · change f1 V = g V + h V * biasedCoordChar u true
        simp only [g, h, biasedCoordChar, ↓reduceIte]
        have hs : Real.sqrt (u * (1 - u)) * Real.sqrt ((1 - u) / u) = 1 - u := by
          rw [← Real.sqrt_mul (mul_nonneg hu0.le (by linarith))]
          have h0 : u ≠ 0 := hu0.ne'
          have : u * (1 - u) * ((1 - u) / u) = (1 - u) ^ 2 := by field_simp
          rw [this, Real.sqrt_sq (by linarith)]
        linear_combination -(f1 V - f0 V) * hs
    -- Fourier coefficients of `f` in terms of `g` and `h`
    have hfour_false : ∀ S : Finset (Fin m),
        biasedFourier (Fin (m + 1)) u f ((splitFinset m).symm (false, S)) =
          biasedFourier (Fin m) u g S := by
      intro S
      unfold biasedFourier
      rw [biasedExpect_succ]
      simp only [biasedChar_splitFinset, Bool.false_eq_true, ↓reduceIte, one_mul]
      unfold biasedExpect
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ => by simp only [g, f1, f0]; ring
    have hfour_true : ∀ S : Finset (Fin m),
        biasedFourier (Fin (m + 1)) u f ((splitFinset m).symm (true, S)) =
          biasedFourier (Fin m) u h S := by
      intro S
      unfold biasedFourier
      rw [biasedExpect_succ]
      simp only [biasedChar_splitFinset, ↓reduceIte]
      unfold biasedExpect
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hA := mul_biasedCoordChar_true hu0 hu1
      have hB := mul_biasedCoordChar_false hu0 hu1
      simp only [h, f1, f0]
      linear_combination (biasedWeight u V * f1 V * biasedChar u S V) * hA +
        (biasedWeight u V * f0 V * biasedChar u S V) * hB
    -- Noise operator splits as `(T_{1/2} f)(b, V) = (T_{1/2} g)(V) + (1/2) (T_{1/2} h)(V) φ_u(b)`
    have hnoise : ∀ (b : Bool) (V : Finset (Fin m)),
        biasedNoiseOp (Fin (m + 1)) u (1 / 2) f ((splitFinset m).symm (b, V)) =
          biasedNoiseOp (Fin m) u (1 / 2) g V +
            (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u b := by
      intro b V
      unfold biasedNoiseOp
      rw [← (splitFinset m).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [card_splitFinset_symm, hfour_false, biasedChar_splitFinset]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [card_splitFinset_symm, hfour_true, biasedChar_splitFinset]
        simp only [↓reduceIte, pow_add, pow_one]; ring
    -- `E_u[f^2] = E_u[g^2] + E_u[h^2]`
    have hL2 : biasedExpect (Fin (m + 1)) u (fun U => (f U) ^ 2) =
        biasedExpect (Fin m) u (fun V => (g V) ^ 2) +
          biasedExpect (Fin m) u (fun V => (h V) ^ 2) := by
      rw [biasedExpect_succ]
      simp_rw [hdecomp]
      unfold biasedExpect
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hm1 := biasedCoordChar_mean hu0 hu1
      have hm2 := biasedCoordChar_sq_mean hu0 hu1
      linear_combination (2 * biasedWeight u V * g V * h V) * hm1 +
        (biasedWeight u V * (h V) ^ 2) * hm2
    -- Apply two-point hypercontractivity on bit 0, then Minkowski in `L^2`, then IH
    rw [biasedExpect_succ]
    simp_rw [hnoise]
    have hstep1 : u * biasedExpect (Fin m) u (fun V =>
          (biasedNoiseOp (Fin m) u (1 / 2) g V + (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u true) ^ 4) +
        (1 - u) * biasedExpect (Fin m) u (fun V =>
          (biasedNoiseOp (Fin m) u (1 / 2) g V + (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u false) ^ 4) ≤
        biasedExpect (Fin m) u (fun V =>
          ((biasedNoiseOp (Fin m) u (1 / 2) g V) ^ 2 + (biasedNoiseOp (Fin m) u (1 / 2) h V) ^ 2) ^ 2) := by
      unfold biasedExpect
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun V _ => ?_
      have h2pt := twoPoint_biased_hypercontractive hu
        (biasedNoiseOp (Fin m) u (1 / 2) g V) (biasedNoiseOp (Fin m) u (1 / 2) h V)
      have hw := biasedWeight_nonneg hu0.le hu1.le V
      have heq : u * (biasedWeight u V * (biasedNoiseOp (Fin m) u (1 / 2) g V + (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u true) ^ 4) +
          (1 - u) * (biasedWeight u V * (biasedNoiseOp (Fin m) u (1 / 2) g V + (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u false) ^ 4) =
          biasedWeight u V * (u * (biasedNoiseOp (Fin m) u (1 / 2) g V + (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u true) ^ 4 +
            (1 - u) * (biasedNoiseOp (Fin m) u (1 / 2) g V + (1 / 2) * biasedNoiseOp (Fin m) u (1 / 2) h V * biasedCoordChar u false) ^ 4) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h2pt hw
    have hmink := sqrt_biasedExpect_add_sq_le hu0.le hu1.le
      (fun V => (biasedNoiseOp (Fin m) u (1 / 2) g V) ^ 2)
      (fun V => (biasedNoiseOp (Fin m) u (1 / 2) h V) ^ 2)
    have hih_g : Real.sqrt (biasedExpect (Fin m) u (fun V => ((biasedNoiseOp (Fin m) u (1 / 2) g V) ^ 2) ^ 2)) ≤
        biasedExpect (Fin m) u (fun V => (g V) ^ 2) := by
      have hg0 : 0 ≤ biasedExpect (Fin m) u (fun V => (g V) ^ 2) :=
        Finset.sum_nonneg fun V _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le V) (sq_nonneg _)
      rw [Real.sqrt_le_left hg0]
      simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using ih g
    have hih_h : Real.sqrt (biasedExpect (Fin m) u (fun V => ((biasedNoiseOp (Fin m) u (1 / 2) h V) ^ 2) ^ 2)) ≤
        biasedExpect (Fin m) u (fun V => (h V) ^ 2) := by
      have hh0 : 0 ≤ biasedExpect (Fin m) u (fun V => (h V) ^ 2) :=
        Finset.sum_nonneg fun V _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le V) (sq_nonneg _)
      rw [Real.sqrt_le_left hh0]
      simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using ih h
    have hstep2 : biasedExpect (Fin m) u (fun V =>
          ((biasedNoiseOp (Fin m) u (1 / 2) g V) ^ 2 + (biasedNoiseOp (Fin m) u (1 / 2) h V) ^ 2) ^ 2) ≤
        (biasedExpect (Fin m) u (fun V => (g V) ^ 2) + biasedExpect (Fin m) u (fun V => (h V) ^ 2)) ^ 2 := by
      have hnn : 0 ≤ biasedExpect (Fin m) u (fun V =>
          ((biasedNoiseOp (Fin m) u (1 / 2) g V) ^ 2 + (biasedNoiseOp (Fin m) u (1 / 2) h V) ^ 2) ^ 2) :=
        Finset.sum_nonneg fun V _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le V) (sq_nonneg _)
      have hsum_le : Real.sqrt (biasedExpect (Fin m) u (fun V =>
          ((biasedNoiseOp (Fin m) u (1 / 2) g V) ^ 2 + (biasedNoiseOp (Fin m) u (1 / 2) h V) ^ 2) ^ 2)) ≤
          biasedExpect (Fin m) u (fun V => (g V) ^ 2) + biasedExpect (Fin m) u (fun V => (h V) ^ 2) :=
        hmink.trans (add_le_add hih_g hih_h)
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_le 2
    rw [hL2]
    exact hstep1.trans hstep2

/-- **Tensorized `u`-biased `(2, 4)` Bonami–Beckner hypercontractivity on any finite `Λ`**:
    for all `u ∈ [1/4, 3/4]` and `f : Finset Λ → ℝ`,
    `E_u[(T_{1/2}^{(u)} f)^4] ≤ (E_u[f^2])^2`. -/
theorem biased_hypercontractive_two_four {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (f : Finset Λ → ℝ) :
    biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) f U) ^ 4) ≤
      (biasedExpect Λ u (fun U => (f U) ^ 2)) ^ 2 := by
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  let f' : Finset (Fin (Fintype.card Λ)) → ℝ := fun V => f (V.map e.toEmbedding)
  rw [biasedExpect_congr_equiv e u (fun U => (f U) ^ 2),
      biasedExpect_congr_equiv e u (fun U => (biasedNoiseOp Λ u (1 / 2) f U) ^ 4)]
  have hchar : ∀ (A : Finset Λ) (V : Finset (Fin (Fintype.card Λ))),
      biasedChar u A (V.map e.toEmbedding) = biasedChar u (A.preimage e e.injective.injOn) V := by
    intro A V
    unfold biasedChar
    refine Finset.prod_bij (fun i _ => e.symm i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_preimage.mpr (by simpa using hi)
    · intro i₁ _ i₂ _ h; exact e.symm.injective h
    · intro j hj; exact ⟨e j, Finset.mem_preimage.mp hj, e.symm_apply_apply j⟩
    · intro i _
      have : (i ∈ V.map e.toEmbedding) ↔ (e.symm i ∈ V) := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨j, hj, rfl⟩; simpa using hj
        · intro h; exact ⟨e.symm i, h, e.apply_symm_apply i⟩
      simp only [this]
  have hnoise_eq : ∀ V : Finset (Fin (Fintype.card Λ)),
      biasedNoiseOp Λ u (1 / 2) f (V.map e.toEmbedding) =
        biasedNoiseOp (Fin (Fintype.card Λ)) u (1 / 2) f' V := by
    intro V
    unfold biasedNoiseOp
    let eF : Finset (Fin (Fintype.card Λ)) ≃ Finset Λ := Equiv.finsetCongr e
    rw [← eF.sum_comp]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : eF S = S.map e.toEmbedding := rfl
    have hpre : (S.map e.toEmbedding).preimage e e.injective.injOn = S := by
      ext j; simp
    have hfour : biasedFourier Λ u f (S.map e.toEmbedding) =
        biasedFourier (Fin (Fintype.card Λ)) u f' S := by
      unfold biasedFourier
      rw [biasedExpect_congr_equiv e]
      simp_rw [hchar, hpre]; rfl
    rw [hS, Finset.card_map, hfour, hchar, hpre]
  simp_rw [hnoise_eq]
  exact biased_hypercontractive_two_four_fin (Fintype.card Λ) hu f'

/-! ## Section 4: Unconditional `p`-Biased Friedgut–Kalai / KKL Sharp-Threshold Theorem -/

/-- `u`-biased discrete derivative `D_i^{(u)} f(U) = √(u(1-u)) (f(insert i U) - f(erase U i))`. -/
def biasedDeriv {Λ : Type*} [DecidableEq Λ] (u : ℝ) (i : Λ) (f : Finset Λ → ℝ) (U : Finset Λ) : ℝ :=
  Real.sqrt (u * (1 - u)) * (f (insert i U) - f (U.erase i))

lemma biasedFourier_deriv {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (i : Λ) (f : Finset Λ → ℝ) (S : Finset Λ) :
    biasedFourier Λ u (biasedDeriv u i f) S =
      if i ∈ S then 0 else biasedFourier Λ u f (insert i S) := by
  -- Split `Finset Λ` into pairs `(V, insert i V)` for `V ⊆ univ.erase i`
  have hsplit : ∀ g : Finset Λ → ℝ,
      biasedExpect Λ u g =
        ∑ V ∈ (Finset.univ.erase i).powerset,
          u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) *
            (u * g (insert i V) + (1 - u) * g V) := by
    intro g
    unfold biasedExpect biasedWeight
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset Λ)) (fun U => i ∈ U)]
    have h1 : ∑ U ∈ Finset.univ.filter (fun U : Finset Λ => i ∈ U),
          u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card) * g U =
        ∑ V ∈ (Finset.univ.erase i).powerset,
          u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) * (u * g (insert i V)) := by
      refine Finset.sum_bij (fun U _ => U.erase i) ?_ ?_ ?_ ?_
      · intro U _; rw [Finset.mem_powerset]; intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 := (Finset.mem_filter.mp hU₁).2
        have h2 := (Finset.mem_filter.mp hU₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro V hV
        have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
        exact ⟨insert i V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i V⟩,
          Finset.erase_insert hiV⟩
      · intro U hU
        have hiU : i ∈ U := (Finset.mem_filter.mp hU).2
        have hcard : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hiU
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hiU⟩
        have hle : U.card ≤ Fintype.card Λ := Finset.card_le_univ U
        rw [Finset.insert_erase hiU, hcard]
        have hsub : Fintype.card Λ - 1 - (U.card - 1) = Fintype.card Λ - U.card := by omega
        have hpow : u ^ U.card = u ^ (U.card - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [hsub, hpow]; ring
    have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset Λ => i ∉ U),
          u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card) * g U =
        ∑ V ∈ (Finset.univ.erase i).powerset,
          u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) * ((1 - u) * g V) := by
      refine Finset.sum_congr ?_ fun V hV => ?_
      · ext V; simp [Finset.mem_powerset, Finset.subset_iff]
      · have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
        have hlt : V.card < Fintype.card Λ := by
          have := Finset.card_le_card (Finset.mem_powerset.mp hV)
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at this
          have hpos : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨i⟩
          omega
        have hsub : Fintype.card Λ - V.card = (Fintype.card Λ - 1 - V.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => by ring
  unfold biasedFourier
  rw [hsplit]
  by_cases hiS : i ∈ S
  · simp only [hiS, ↓reduceIte]
    refine Finset.sum_eq_zero fun V hV => ?_
    have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
    have hder : biasedDeriv u i f (insert i V) = biasedDeriv u i f V := by
      unfold biasedDeriv; rw [Finset.insert_idem, Finset.erase_insert hiV, Finset.erase_eq_of_notMem hiV]
    have hch1 : biasedChar u S (insert i V) = biasedCoordChar u true * biasedChar u (S.erase i) V := by
      unfold biasedChar
      rw [← Finset.mul_prod_erase S _ hiS]
      simp only [Finset.mem_insert_self, decide_true]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
    have hch0 : biasedChar u S V = biasedCoordChar u false * biasedChar u (S.erase i) V := by
      unfold biasedChar
      rw [← Finset.mul_prod_erase S _ hiS]
      simp only [hiV, decide_false]
    rw [hder, hch1, hch0]
    have hm := biasedCoordChar_mean hu0 hu1
    have hfactor : u * (biasedDeriv u i f V * (biasedCoordChar u true * biasedChar u (S.erase i) V)) +
        (1 - u) * (biasedDeriv u i f V * (biasedCoordChar u false * biasedChar u (S.erase i) V)) =
        biasedDeriv u i f V * biasedChar u (S.erase i) V * (u * biasedCoordChar u true + (1 - u) * biasedCoordChar u false) := by ring
    rw [hfactor, hm, mul_zero, mul_zero]
  · simp only [hiS, ↓reduceIte]
    rw [hsplit]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
    have hchS : biasedChar u S (insert i V) = biasedChar u S V := by
      unfold biasedChar
      refine Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ i := fun h => hiS (h ▸ hj)
        simp [hne]
    have hchI1 : biasedChar u (insert i S) (insert i V) = biasedCoordChar u true * biasedChar u S V := by
      unfold biasedChar
      rw [Finset.prod_insert hiS]
      simp only [Finset.mem_insert_self, decide_true, mul_eq_mul_left_iff]
      left
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hiS (h ▸ hj)
      simp [hne]
    have hchI0 : biasedChar u (insert i S) V = biasedCoordChar u false * biasedChar u S V := by
      unfold biasedChar
      rw [Finset.prod_insert hiS]
      simp only [hiV, decide_false]
    have hder1 : biasedDeriv u i f (insert i V) = Real.sqrt (u * (1 - u)) * (f (insert i V) - f V) := by
      unfold biasedDeriv; rw [Finset.insert_idem, Finset.erase_insert hiV]
    have hder0 : biasedDeriv u i f V = Real.sqrt (u * (1 - u)) * (f (insert i V) - f V) := by
      unfold biasedDeriv; rw [Finset.erase_eq_of_notMem hiV]
    rw [hder1, hder0, hchS, hchI1, hchI0]
    have hA := mul_biasedCoordChar_true hu0 hu1
    have hB := mul_biasedCoordChar_false hu0 hu1
    congr 1
    linear_combination -(f (insert i V) * biasedChar u S V) * hA - (f V * biasedChar u S V) * hB

/-- `(4/3, 2)` hypercontractivity bound for `{0, c, -c}`-valued functions via Hölder `(4/3, 4)`
    and `(2, 4)` hypercontractivity. -/
lemma biased_noiseOp_two_sq_le_of_two_val {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) {c : ℝ} (hc : 0 < c)
    (g : Finset Λ → ℝ) (hg : ∀ U, g U = 0 ∨ g U = c ∨ g U = -c) :
    biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) g U) ^ 2) ≤
      c⁻¹ * (biasedExpect Λ u (fun U => (g U) ^ 2)) ^ ((3 : ℝ) / 2) := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  set h := biasedNoiseOp Λ u (1 / 2) g
  set E2 := biasedExpect Λ u (fun U => (h U) ^ 2)
  have hE2_nn : 0 ≤ E2 :=
    Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (sq_nonneg _)
  by_cases hE2_zero : E2 = 0
  · rw [hE2_zero]
    have hG2_nn : 0 ≤ biasedExpect Λ u (fun U => (g U) ^ 2) :=
      Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (sq_nonneg _)
    exact mul_nonneg (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hG2_nn _)
  have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2_nn (Ne.symm hE2_zero)
  -- `E2 = E_u[g · T_{1/2} h]`
  have hinner : E2 = biasedExpect Λ u (fun U => g U * biasedNoiseOp Λ u (1 / 2) h U) := by
    simp only [E2]
    rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1, biasedExpect_mul_eq_sum_fourier hu0 hu1]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [h, biasedFourier_noiseOp hu0 hu1]
    ring
  -- Hölder `(4/3, 4)`: `E_u[g · k] ≤ (E_u[|g|^{4/3}])^{3/4} * (E_u[k^4])^{1/4}`
  set k := biasedNoiseOp Λ u (1 / 2) h
  have hholder : E2 ≤
      (biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
        (biasedExpect Λ u (fun U => (k U) ^ 4)) ^ ((1 : ℝ) / 4) := by
    rw [hinner]
    have hconj : (4 / 3 : ℝ).HolderConjugate 4 := by
      constructor <;> norm_num
    have hH := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Finset Λ))
      (fun U => biasedWeight u U ^ ((3 : ℝ) / 4) * |g U|)
      (fun U => biasedWeight u U ^ ((1 : ℝ) / 4) * |k U|) hconj
    have hlhs : biasedExpect Λ u (fun U => g U * k U) ≤
        ∑ U : Finset Λ, (biasedWeight u U ^ ((3 : ℝ) / 4) * |g U|) *
          (biasedWeight u U ^ ((1 : ℝ) / 4) * |k U|) := by
      unfold biasedExpect
      refine Finset.sum_le_sum fun U _ => ?_
      have hw := biasedWeight_nonneg hu0.le hu1.le U
      have hwp : biasedWeight u U ^ ((3 : ℝ) / 4) * biasedWeight u U ^ ((1 : ℝ) / 4) = biasedWeight u U := by
        by_cases hw0 : biasedWeight u U = 0
        · rw [hw0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
        · rw [← Real.rpow_add (lt_of_le_of_ne hw (Ne.symm hw0))]
          norm_num
      calc biasedWeight u U * (g U * k U)
          ≤ biasedWeight u U * (|g U| * |k U|) :=
            mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) hw
        _ = (biasedWeight u U ^ ((3 : ℝ) / 4) * biasedWeight u U ^ ((1 : ℝ) / 4)) * (|g U| * |k U|) := by
            rw [hwp]
        _ = (biasedWeight u U ^ ((3 : ℝ) / 4) * |g U|) * (biasedWeight u U ^ ((1 : ℝ) / 4) * |k U|) := by ring
    have hr1 : ∑ U : Finset Λ, abs (biasedWeight u U ^ ((3 : ℝ) / 4) * |g U|) ^ ((4 : ℝ) / 3) =
        biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3)) := by
      unfold biasedExpect
      refine Finset.sum_congr rfl fun U _ => ?_
      have hw := biasedWeight_nonneg hu0.le hu1.le U
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (abs_nonneg _)),
        Real.mul_rpow (Real.rpow_nonneg hw _) (abs_nonneg _), ← Real.rpow_mul hw]
      norm_num
    have hr2 : ∑ U : Finset Λ, abs (biasedWeight u U ^ ((1 : ℝ) / 4) * |k U|) ^ (4 : ℝ) =
        biasedExpect Λ u (fun U => (k U) ^ 4) := by
      unfold biasedExpect
      refine Finset.sum_congr rfl fun U _ => ?_
      have hw := biasedWeight_nonneg hu0.le hu1.le U
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (abs_nonneg _)),
        Real.mul_rpow (Real.rpow_nonneg hw _) (abs_nonneg _), ← Real.rpow_mul hw]
      norm_num
      left
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have h13 : (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 := by norm_num
    rw [hr1, hr2, h13] at hH
    exact hlhs.trans hH
  -- By `(2, 4)` hypercontractivity on `h`: `(E_u[k^4])^{1/4} ≤ E2^{1/2}`
  have hhyp : (biasedExpect Λ u (fun U => (k U) ^ 4)) ^ ((1 : ℝ) / 4) ≤ E2 ^ ((1 : ℝ) / 2) := by
    have h4 := biased_hypercontractive_two_four hu h
    calc (biasedExpect Λ u (fun U => (k U) ^ 4)) ^ ((1 : ℝ) / 4)
        ≤ (E2 ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (by positivity))
            h4 (by norm_num)
      _ = E2 ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast E2 2, ← Real.rpow_mul hE2_nn]; norm_num
  have hcancel : E2 ^ ((1 : ℝ) / 2) ≤ (biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) := by
    have h1 : E2 ≤ (biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) * E2 ^ ((1 : ℝ) / 2) :=
      hholder.trans (mul_le_mul_of_nonneg_left hhyp (Real.rpow_nonneg
        (Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (Real.rpow_nonneg (abs_nonneg _) _)) _))
    have hE2_split : E2 = E2 ^ ((1 : ℝ) / 2) * E2 ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hE2_pos]; norm_num
    conv_lhs at h1 => rw [hE2_split]
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hE2_pos _)
  -- Square both sides: `E2 ≤ (E_u[|g|^{4/3}])^{3/2}`
  have hsq : E2 ≤ (biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hE2_nn _) hcancel 2
    rw [← Real.rpow_natCast (E2 ^ _) 2, ← Real.rpow_mul hE2_nn] at hpow
    have hG43_nn : 0 ≤ biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3)) :=
      Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← Real.rpow_natCast (_ ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hG43_nn] at hpow
    norm_num at hpow
    exact hpow
  -- Since `|g U| ∈ {0, c}`, `|g U|^{4/3} = c^{-2/3} * (g U)^2`
  have hg43 : biasedExpect Λ u (fun U => |g U| ^ ((4 : ℝ) / 3)) =
      c ^ (-(2 : ℝ) / 3) * biasedExpect Λ u (fun U => (g U) ^ 2) := by
    unfold biasedExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hpt : |g U| ^ ((4 : ℝ) / 3) = c ^ (-(2 : ℝ) / 3) * (g U) ^ 2 := by
      rcases hg U with h0 | hpos | hneg
      · rw [h0, abs_zero, Real.zero_rpow (by norm_num)]; ring
      · rw [hpos, abs_of_pos hc, ← Real.rpow_natCast c 2, ← Real.rpow_add hc]; norm_num
      · rw [hneg, abs_neg, abs_of_pos hc, neg_sq, ← Real.rpow_natCast c 2, ← Real.rpow_add hc]; norm_num
    dsimp only; rw [hpt]; ring
  have hG2_nn : 0 ≤ biasedExpect Λ u (fun U => (g U) ^ 2) :=
    Finset.sum_nonneg fun U _ => mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (sq_nonneg _)
  rw [hg43, Real.mul_rpow (Real.rpow_nonneg hc.le _) hG2_nn, ← Real.rpow_mul hc.le] at hsq
  have hc_inv : c ^ (-(2 : ℝ) / 3 * (3 / 2)) = c⁻¹ := by
    norm_num; exact Real.rpow_neg_one c
  rwa [hc_inv] at hsq

/-- `u`-biased Russo–Margulis derivative formula on any finite `Λ` for a monotone event `P`. -/
lemma deriv_finErasureProb_eq_sum_deriv_sq {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (P : Finset Λ → Prop) (hmono : ∀ U V : Finset Λ, U ⊆ V → P U → P V)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
    deriv (finErasureProb Λ P) u =
      (u * (1 - u))⁻¹ * ∑ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) := by
  classical
  intro ind
  -- Differentiate `finErasureProb Λ P` term by term
  have hhas : HasDerivAt (finErasureProb Λ P)
      (∑ i : Λ, ∑ V ∈ (Finset.univ.erase i).powerset,
        ((if P (insert i V) then (1 : ℝ) else 0) - (if P V then (1 : ℝ) else 0)) *
          u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card)) u := by
    -- Compute derivative of `u^k (1-u)^{N-k}` and double-count over `i ∈ U` vs `i ∉ U`
    have hterm : ∀ U : Finset Λ,
        HasDerivAt (fun t => t ^ U.card * (1 - t) ^ (Fintype.card Λ - U.card))
          ((U.card : ℝ) * u ^ (U.card - 1) * (1 - u) ^ (Fintype.card Λ - U.card) -
            ((Fintype.card Λ - U.card : ℕ) : ℝ) * u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card - 1)) u := by
      intro U
      have h1 : HasDerivAt (fun t : ℝ => t ^ U.card) ((U.card : ℝ) * u ^ (U.card - 1)) u := by
        simpa using hasDerivAt_pow U.card u
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (Fintype.card Λ - U.card))
          (-(((Fintype.card Λ - U.card : ℕ) : ℝ) * (1 - u) ^ (Fintype.card Λ - U.card - 1))) u := by
        have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
          have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
          simpa [Pi.sub_def] using this
        have hc := (hasDerivAt_pow (Fintype.card Λ - U.card) (1 - u)).comp u ha
        exact hc.congr_deriv (by ring)
      convert h1.mul h2 using 1
      ring
    have hsum := HasDerivAt.fun_sum fun U (_ : U ∈ Finset.univ.filter P) => hterm U
    refine hsum.congr_deriv ?_
    -- Split RHS into `P (insert i V)` sum minus `P V` sum, and swap sums
    have hR : (∑ i : Λ, ∑ V ∈ (Finset.univ.erase i).powerset,
          ((if P (insert i V) then (1 : ℝ) else 0) - (if P V then (1 : ℝ) else 0)) *
            u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card)) =
        (∑ i : Λ, ∑ V ∈ (Finset.univ.erase i).powerset,
          (if P (insert i V) then (1 : ℝ) else 0) * u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card)) -
        (∑ i : Λ, ∑ V ∈ (Finset.univ.erase i).powerset,
          (if P V then (1 : ℝ) else 0) * u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_sub_distrib, hR]
    -- Part 1: `∑_i ∑_{V ⊆ univ  {i}} 1_{P(insert i V)} u^{|V|} (1-u)^{N-1-|V|} = ∑_{U : P U} |U| u^{|U|-1} (1-u)^{N-|U|}`
    have hA : ∑ U ∈ Finset.univ.filter P,
          (U.card : ℝ) * u ^ (U.card - 1) * (1 - u) ^ (Fintype.card Λ - U.card) =
        ∑ i : Λ, ∑ V ∈ (Finset.univ.erase i).powerset,
          (if P (insert i V) then (1 : ℝ) else 0) * u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) := by
      have hrew : ∀ i : Λ,
          ∑ V ∈ (Finset.univ.erase i).powerset,
            (if P (insert i V) then (1 : ℝ) else 0) * u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) =
          ∑ U ∈ Finset.univ.filter P,
            if i ∈ U then u ^ (U.card - 1) * (1 - u) ^ (Fintype.card Λ - U.card) else 0 := by
        intro i
        simp only [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun U _ => U.erase i) ?_ ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun y hy =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩, ?_⟩
          rw [Finset.insert_erase hU.2]; exact hU.1
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
          rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
        · intro V hV
          simp only [Finset.mem_filter, Finset.mem_powerset] at hV
          have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (hV.1 h)).1 rfl
          exact ⟨insert i V, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV.2⟩,
            Finset.mem_insert_self i V⟩, Finset.erase_insert hiV⟩
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          have hcard : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hU.2
          have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hU.2⟩
          have hle : U.card ≤ Fintype.card Λ := Finset.card_le_univ U
          have hsub : Fintype.card Λ - 1 - (U.card - 1) = Fintype.card Λ - U.card := by omega
          rw [hcard, hsub]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    -- Part 2: `∑_i ∑_{V ⊆ univ  {i}} 1_{P V} u^{|V|} (1-u)^{N-1-|V|} = ∑_{U : P U} (N - |U|) u^{|U|} (1-u)^{N-|U|-1}`
    have hB : ∑ U ∈ Finset.univ.filter P,
          ((Fintype.card Λ - U.card : ℕ) : ℝ) * u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card - 1) =
        ∑ i : Λ, ∑ V ∈ (Finset.univ.erase i).powerset,
          (if P V then (1 : ℝ) else 0) * u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) := by
      have hrew : ∀ i : Λ,
          ∑ V ∈ (Finset.univ.erase i).powerset,
            (if P V then (1 : ℝ) else 0) * u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) =
          ∑ U ∈ Finset.univ.filter P,
            if i ∉ U then u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card - 1) else 0 := by
        intro i
        simp only [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun U hU => ?_
        · ext U; simp [Finset.mem_powerset, Finset.subset_iff, and_comm]
        · rw [Nat.sub_right_comm]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Λ => i ∉ U)).card = Fintype.card Λ - U.card := by
        have := Finset.card_sdiff_of_subset (Finset.subset_univ U)
        simpa [Finset.sdiff_eq_filter] using this
      rw [hcard]; ring
    rw [← hA, ← hB]
  rw [hhas.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Show `(u(1-u))⁻¹ * E_u[(D_i ind)^2] = ∑_{V ⊆ univ  {i}} (ind(insert i V) - ind V) u^{|V|} (1-u)^{N-1-|V|}`
  have hsplit : biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
      ∑ V ∈ (Finset.univ.erase i).powerset,
        u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) *
          (u * (biasedDeriv u i ind (insert i V)) ^ 2 + (1 - u) * (biasedDeriv u i ind V) ^ 2) := by
    unfold biasedExpect biasedWeight
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset Λ)) (fun U => i ∈ U)]
    have h1 : ∑ U ∈ Finset.univ.filter (fun U : Finset Λ => i ∈ U),
          u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card) * (biasedDeriv u i ind U) ^ 2 =
        ∑ V ∈ (Finset.univ.erase i).powerset,
          u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) * (u * (biasedDeriv u i ind (insert i V)) ^ 2) := by
      refine Finset.sum_bij (fun U _ => U.erase i) ?_ ?_ ?_ ?_
      · intro U _; exact Finset.mem_powerset.mpr fun y hy => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hU₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hU₂).2, heq]
      · intro V hV
        have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
        exact ⟨insert i V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i V⟩, Finset.erase_insert hiV⟩
      · intro U hU
        have hiU := (Finset.mem_filter.mp hU).2
        have hcard : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hiU
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hiU⟩
        have hle : U.card ≤ Fintype.card Λ := Finset.card_le_univ U
        rw [Finset.insert_erase hiU, hcard, show Fintype.card Λ - 1 - (U.card - 1) = Fintype.card Λ - U.card by omega,
          show u ^ U.card = u ^ (U.card - 1) * u by rw [← pow_succ, Nat.sub_add_cancel hpos]]; ring
    have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset Λ => i ∉ U),
          u ^ U.card * (1 - u) ^ (Fintype.card Λ - U.card) * (biasedDeriv u i ind U) ^ 2 =
        ∑ V ∈ (Finset.univ.erase i).powerset,
          u ^ V.card * (1 - u) ^ (Fintype.card Λ - 1 - V.card) * ((1 - u) * (biasedDeriv u i ind V) ^ 2) := by
      refine Finset.sum_congr ?_ fun V hV => ?_
      · ext V; simp [Finset.mem_powerset, Finset.subset_iff]
      · have hlt : V.card < Fintype.card Λ := by
          have := Finset.card_le_card (Finset.mem_powerset.mp hV)
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at this
          have hpos : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨i⟩
          omega
        rw [show Fintype.card Λ - V.card = (Fintype.card Λ - 1 - V.card) + 1 by omega, pow_succ]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => by ring
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
  have hd1 : biasedDeriv u i ind (insert i V) = Real.sqrt (u * (1 - u)) * (ind (insert i V) - ind V) := by
    unfold biasedDeriv; rw [Finset.insert_idem, Finset.erase_insert hiV]
  have hd0 : biasedDeriv u i ind V = Real.sqrt (u * (1 - u)) * (ind (insert i V) - ind V) := by
    unfold biasedDeriv; rw [Finset.erase_eq_of_notMem hiV]
  rw [hd1, hd0]
  have hsq_ind : (ind (insert i V) - ind V) ^ 2 = ind (insert i V) - ind V := by
    simp only [ind]
    by_cases hPV : P V
    · have hPiV : P (insert i V) := hmono V (insert i V) (Finset.subset_insert i V) hPV
      simp [hPV, hPiV]
    · by_cases hPiV : P (insert i V) <;> simp [hPV, hPiV]
  have hprod_pos : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
  have hval : u * (Real.sqrt (u * (1 - u)) * (ind (insert i V) - ind V)) ^ 2 +
      (1 - u) * (Real.sqrt (u * (1 - u)) * (ind (insert i V) - ind V)) ^ 2 =
      u * (1 - u) * (ind (insert i V) - ind V) := by
    rw [mul_pow, Real.sq_sqrt hprod_pos.le, hsq_ind]; ring
  rw [hval]
  have hne : u * (1 - u) ≠ 0 := hprod_pos.ne'
  simp only [ind]
  field_simp

set_option maxHeartbeats 800000 in
/-- **Unconditional `p`-biased Friedgut–Kalai / KKL Sharp-Threshold Theorem**:
    For every finite `Λ` with `2 ≤ |Λ|`, every transitive `Γ ≤ Perm Λ`, every monotone
    `Γ`-invariant event `P`, and every `u ∈ [1/4, 3/4]`,
    `(1 / 64) * Real.log |Λ| * μ_u(P) * (1 - μ_u(P)) ≤ deriv (finErasureProb Λ P) u`. -/
theorem friedgut_kalai_biased {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (hcard : 2 ≤ Fintype.card Λ)
    (Γ : Subgroup (Equiv.Perm Λ)) (htrans : ∀ x y : Λ, ∃ g ∈ Γ, g x = y)
    (P : Finset Λ → Prop)
    (hmono : ∀ U V : Finset Λ, U ⊆ V → P U → P V)
    (hinv : ∀ g ∈ Γ, ∀ U : Finset Λ, P (U.image g) ↔ P U)
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 64 : ℝ) * Real.log (Fintype.card Λ : ℝ) *
      finErasureProb Λ P u * (1 - finErasureProb Λ P u) ≤
      deriv (finErasureProb Λ P) u := by
  classical
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  have hu_prod_ge : (3 / 16 : ℝ) ≤ u * (1 - u) := by nlinarith [hu.1, hu.2]
  have hu_prod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  set M : ℕ := Fintype.card Λ
  set μ : ℝ := finErasureProb Λ P u
  set ind : Finset Λ → ℝ := fun U => if P U then 1 else 0
  set D_tot : ℝ := deriv (finErasureProb Λ P) u
  have hrusso : D_tot = (u * (1 - u))⁻¹ * ∑ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) :=
    deriv_finErasureProb_eq_sum_deriv_sq P hmono hu0 hu1
  have hD_nn : 0 ≤ D_tot := by
    rw [hrusso]
    exact mul_nonneg (inv_nonneg.mpr (by linarith [hu_prod_ge]))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun U _ =>
        mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (sq_nonneg _))
  -- Variance `μ(1 - μ) = ∑_{S ≠ ∅} f̂(S)^2`
  have hE1 : biasedExpect Λ u ind = μ := by
    simp only [μ, finErasureProb]
    unfold biasedExpect biasedWeight ind
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  have hE2 : biasedExpect Λ u (fun U => (ind U) ^ 2) = μ := by
    rw [← hE1]; unfold biasedExpect; refine Finset.sum_congr rfl fun U _ => by simp only [ind]; split_ifs <;> ring
  have hf_empty : biasedFourier Λ u ind ∅ = μ := by
    unfold biasedFourier biasedChar; simpa using hE1
  have hvar : μ * (1 - μ) = ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (biasedFourier Λ u ind S) ^ 2 := by
    have hP := biasedExpect_sq_eq_sum_fourier_sq hu0 hu1 ind
    rw [hE2, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hf_empty] at hP
    linarith
  have hvar_nn : 0 ≤ μ * (1 - μ) := by
    rw [hvar]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- All coordinates have identical `E_u[(D_i ind)^2]` by transitivity of `Γ`
  have hderiv_eq : ∀ i j : Λ,
      biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
        biasedExpect Λ u (fun U => (biasedDeriv u j ind U) ^ 2) := by
    intro i j
    obtain ⟨g, hg, hgi⟩ := htrans i j
    conv_rhs => rw [biasedExpect_congr_equiv g]
    unfold biasedExpect
    refine Finset.sum_congr rfl fun U _ => ?_
    congr 1
    have hmap : U.map g.toEmbedding = U.image g := Finset.map_eq_image g.toEmbedding U
    have hP_eq : ∀ W : Finset Λ, ind (W.image g) = ind W := fun W => by
      simp only [ind]; rw [hinv g hg W]
    have hins : insert j (U.image g) = (insert i U).image g := by rw [Finset.image_insert, hgi]
    have her : (U.image g).erase j = (U.erase i).image g := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hxj, y, hy, rfl⟩
        exact ⟨y, ⟨fun h => hxj (h ▸ hgi), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyi, hy⟩, rfl⟩
        exact ⟨fun h => hyi (g.injective (h.trans hgi.symm)), y, hy, rfl⟩
    dsimp only
    unfold biasedDeriv
    rw [hmap, hins, her, hP_eq, hP_eq]
  -- So for every `i`, `E_u[(D_i ind)^2] = u(1-u) * D_tot / M`
  have hderiv_val : ∀ i : Λ,
      biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) = u * (1 - u) * D_tot / (M : ℝ) := by
    intro i
    have hsum : ∑ j : Λ, biasedExpect Λ u (fun U => (biasedDeriv u j ind U) ^ 2) =
        (M : ℝ) * biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) := by
      calc ∑ j : Λ, biasedExpect Λ u (fun U => (biasedDeriv u j ind U) ^ 2)
          = ∑ _j : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) :=
            Finset.sum_congr rfl fun j _ => hderiv_eq j i
        _ = (M : ℝ) * biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hprod_ne : u * (1 - u) ≠ 0 := by linarith
    rw [hrusso, hsum]
    field_simp
  -- Total degree-weighted Fourier energy: `∑_S |S| f̂(S)^2 = u(1-u) * D_tot`
  have hdeg_sum : ∑ S : Finset Λ, (S.card : ℝ) * (biasedFourier Λ u ind S) ^ 2 = u * (1 - u) * D_tot := by
    have h1 : ∀ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
        ∑ S : Finset Λ, if i ∈ S then (biasedFourier Λ u ind S) ^ 2 else 0 := by
      intro i
      rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
      simp_rw [biasedFourier_deriv hu0 hu1]
      symm
      rw [← Finset.sum_filter]
      have hbi : ∑ S ∈ Finset.univ.filter (fun S : Finset Λ => i ∈ S), (biasedFourier Λ u ind S) ^ 2 =
          ∑ S ∈ Finset.univ.filter (fun S : Finset Λ => i ∉ S), (biasedFourier Λ u ind (insert i S)) ^ 2 := by
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩
        · intro S₁ hS₁ S₂ hS₂ h
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h]
        · intro T hT
          have hiT := (Finset.mem_filter.mp hT).2
          exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
        · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
      rw [hbi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    have hsum : ∑ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
        ∑ S : Finset Λ, (S.card : ℝ) * (biasedFourier Λ u ind S) ^ 2 := by
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← hsum, hrusso]
    have hne : u * (1 - u) ≠ 0 := by linarith
    field_simp
  -- Noise-damped Fourier energy: `∑_{S ≠ ∅} (1/4)^{|S| - 1} f̂(S)^2 ≤ ∑_i E_u[(T_{1/2} D_i ind)^2]`
  have hnoise_bound : ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
        ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 ≤
      u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by
    -- First bound LHS by `∑_i E_u[(T_{1/2} D_i ind)^2]`
    have hlhs : ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
          ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 ≤
        ∑ i : Λ, biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) := by
      have hterm : ∀ i : Λ,
          biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) =
          ∑ S : Finset Λ, if i ∈ S then ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 else 0 := by
        intro i
        rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
        simp_rw [biasedFourier_noiseOp hu0 hu1, biasedFourier_deriv hu0 hu1]
        symm
        rw [← Finset.sum_filter]
        have hbi : ∑ S ∈ Finset.univ.filter (fun S : Finset Λ => i ∈ S),
              ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 =
            ∑ S ∈ Finset.univ.filter (fun S : Finset Λ => i ∉ S),
              (((1 / 2 : ℝ) ^ S.card) * biasedFourier Λ u ind (insert i S)) ^ 2 := by
          refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
          · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩
          · intro S₁ hS₁ S₂ hS₂ h
            rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h]
          · intro T hT
            have hiT := (Finset.mem_filter.mp hT).2
            exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
          · intro S hS
            have hiS := (Finset.mem_filter.mp hS).2
            rw [Finset.insert_erase hiS, Finset.card_erase_of_mem hiS, mul_pow, ← pow_mul,
              show (S.card - 1) * 2 = 2 * (S.card - 1) by ring, pow_mul]
            norm_num
        rw [hbi, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
            ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
            (S.card : ℝ) * (((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
            have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
            have hnn : 0 ≤ ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 := by positivity
            nlinarith
        _ ≤ ∑ S : Finset Λ, (S.card : ℝ) * (((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
        _ = ∑ S : Finset Λ, ∑ i : Λ, if i ∈ S then ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    -- Apply `biased_noiseOp_two_sq_le_of_two_val` to each `D_i ind` (values in `{0, ±√(u(1-u))}`)
    set c := Real.sqrt (u * (1 - u))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hrhs : ∑ i : Λ, biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) ≤
        u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by
      have hcoord : ∀ i : Λ,
          biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) ≤
          c⁻¹ * (u * (1 - u) * D_tot / (M : ℝ)) ^ ((3 : ℝ) / 2) := by
        intro i
        have h2v : ∀ U, biasedDeriv u i ind U = 0 ∨ biasedDeriv u i ind U = c ∨ biasedDeriv u i ind U = -c := by
          intro U; unfold biasedDeriv; simp only [ind]; split_ifs <;> simp [c]
        have h := biased_noiseOp_two_sq_le_of_two_val hu hc_pos (biasedDeriv u i ind) h2v
        rwa [hderiv_val i] at h
      calc ∑ i : Λ, biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2)
          ≤ ∑ _i : Λ, c⁻¹ * (u * (1 - u) * D_tot / (M : ℝ)) ^ ((3 : ℝ) / 2) :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = (M : ℝ) * (c⁻¹ * (u * (1 - u) * D_tot / (M : ℝ)) ^ ((3 : ℝ) / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by
            have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            have hup : 0 < u * (1 - u) := by linarith
            rw [Real.div_rpow (mul_nonneg hup.le hD_nn) hM_pos.le,
              Real.mul_rpow hup.le hD_nn]
            have hc32 : c⁻¹ * (u * (1 - u)) ^ ((3 : ℝ) / 2) = u * (1 - u) := by
              rw [show c = (u * (1 - u)) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
                ← Real.rpow_neg hup.le, ← Real.rpow_add hup]
              norm_num
            have hM32 : (M : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2) = (Real.sqrt (M : ℝ))⁻¹ := by
              calc (M : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2)
                  = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
                _ = (M : ℝ) ^ (1 - (3 : ℝ) / 2) := (Real.rpow_sub hM_pos _ _).symm
                _ = (M : ℝ) ^ (-((1 : ℝ) / 2)) := by norm_num
                _ = (Real.sqrt (M : ℝ))⁻¹ := by rw [Real.rpow_neg hM_pos.le, Real.sqrt_eq_rpow]
            calc (M : ℝ) * (c⁻¹ * ((u * (1 - u)) ^ ((3 : ℝ) / 2) * D_tot ^ ((3 : ℝ) / 2) / (M : ℝ) ^ ((3 : ℝ) / 2)))
                = ((M : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2)) * ((c⁻¹ * (u * (1 - u)) ^ ((3 : ℝ) / 2)) * D_tot ^ ((3 : ℝ) / 2)) := by ring
              _ = (Real.sqrt (M : ℝ))⁻¹ * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2)) := by rw [hM32, hc32]
              _ = u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by ring
    exact hlhs.trans hrhs
  -- Now finish KKL / Friedgut–Kalai by splitting Fourier levels at `k := ⌊Real.log M / (4 * Real.log 4)⌋`
  by_contra hlt
  push Not at hlt
  have hlt' : D_tot < (1 / 64 : ℝ) * Real.log (M : ℝ) * (μ * (1 - μ)) := by
    change D_tot < (1 / 64 : ℝ) * Real.log (M : ℝ) * μ * (1 - μ) at hlt
    linarith [show (1 / 64 : ℝ) * Real.log (M : ℝ) * μ * (1 - μ) = (1 / 64) * Real.log (M : ℝ) * (μ * (1 - μ)) by ring]
  -- From `hlt`: `D_tot < (1/64) * log M * Var`, so `Var > 0` and `D_tot ≤ (1/64) * log M`
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hvar_pos : 0 < μ * (1 - μ) := by
    by_contra hle; push Not at hle
    have h0 : μ * (1 - μ) = 0 := le_antisymm hle hvar_nn
    rw [show (1 / 64 : ℝ) * Real.log (M : ℝ) * μ * (1 - μ) = (1 / 64 : ℝ) * Real.log (M : ℝ) * (μ * (1 - μ)) by ring, h0, mul_zero] at hlt
    linarith
  have hvar_le : μ * (1 - μ) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
  -- Also `D_tot ≥ Var` (Poincaré: `u(1-u) D_tot = ∑ |S| f̂(S)^2 ≥ ∑_{S ≠ ∅} f̂(S)^2 = Var`)
  have hpoinc : μ * (1 - μ) ≤ u * (1 - u) * D_tot := by
    rw [hvar, ← hdeg_sum]
    calc ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (biasedFourier Λ u ind S) ^ 2
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (S.card : ℝ) * (biasedFourier Λ u ind S) ^ 2 := by
          refine Finset.sum_le_sum fun S hS => ?_
          have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1)
          nlinarith [sq_nonneg (biasedFourier Λ u ind S)]
      _ ≤ ∑ S : Finset Λ, (S.card : ℝ) * (biasedFourier Λ u ind S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
  -- From `hlt` and `hpoinc`: `Real.log M > 16` (since `Var ≤ (1/4) D_tot < (1/256) log M * Var` -> `log M > 256`!)
  have hlogM_gt : (256 : ℝ) < Real.log (M : ℝ) := by
    have h1 : μ * (1 - μ) < (1 / 256 : ℝ) * Real.log (M : ℝ) * (μ * (1 - μ)) := by
      have : u * (1 - u) * D_tot ≤ (1 / 4) * D_tot := mul_le_mul_of_nonneg_right hu_prod_le hD_nn
      linarith [hpoinc, hlt,
        show (1 / 64 : ℝ) * Real.log (M : ℝ) * μ * (1 - μ) = (1 / 64) * Real.log (M : ℝ) * (μ * (1 - μ)) by ring]
    nlinarith
  -- Choose cutoff `K : ℝ := Real.log M / 8` (so `K ≥ 32`)
  set K : ℝ := Real.log (M : ℝ) / 8
  have hK_ge : (32 : ℝ) ≤ K := by simp only [K]; linarith
  -- High-degree mass: `∑_{|S| > K} f̂(S)^2 ≤ u(1-u) D_tot / K < (1/4) * (1/64) log M * Var / (log M / 8) = Var / 32`
  have hhi : ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => K < (S.card : ℝ)),
        (biasedFourier Λ u ind S) ^ 2 ≤ (1 / 32 : ℝ) * (μ * (1 - μ)) := by
    have h1 : K * ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => K < (S.card : ℝ)),
          (biasedFourier Λ u ind S) ^ 2 ≤ u * (1 - u) * D_tot := by
      rw [Finset.mul_sum, ← hdeg_sum]
      calc ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => K < (S.card : ℝ)),
            K * (biasedFourier Λ u ind S) ^ 2
          ≤ ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => K < (S.card : ℝ)),
            (S.card : ℝ) * (biasedFourier Λ u ind S) ^ 2 :=
            Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hS).2.le (sq_nonneg _)
        _ ≤ ∑ S : Finset Λ, (S.card : ℝ) * (biasedFourier Λ u ind S) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
    have h2 : u * (1 - u) * D_tot ≤ (1 / 4) * ((1 / 64) * Real.log (M : ℝ) * (μ * (1 - μ))) := by
      have : u * (1 - u) * D_tot ≤ (1 / 4) * D_tot := mul_le_mul_of_nonneg_right hu_prod_le hD_nn
      linarith [hlt']
    have h3 : (1 / 4) * ((1 / 64) * Real.log (M : ℝ) * (μ * (1 - μ))) = K * ((1 / 32 : ℝ) * (μ * (1 - μ))) := by
      simp only [K]; ring
    exact le_of_mul_le_mul_left (h1.trans (h2.trans_eq h3)) (by linarith [hK_ge] : 0 < K)
  -- Low-degree mass: `∑_{1 ≤ |S| ≤ K} f̂(S)^2 ≤ 4^K * ∑_{S ≠ ∅} (1/4)^{|S|-1} f̂(S)^2 ≤ 4^K * u(1-u) D_tot^{3/2} / √M`
  have hlo : ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => ¬ K < (S.card : ℝ)),
        (biasedFourier Λ u ind S) ^ 2 ≤
      (4 : ℝ) ^ K * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ)) := by
    have h1 : ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => ¬ K < (S.card : ℝ)),
          (biasedFourier Λ u ind S) ^ 2 ≤
        (4 : ℝ) ^ K * ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
          ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => ¬ K < (S.card : ℝ)),
            (biasedFourier Λ u ind S) ^ 2
          ≤ ∑ S ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun S => ¬ K < (S.card : ℝ)),
            (4 : ℝ) ^ K * (((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hle : (S.card : ℝ) ≤ K := not_lt.mp (Finset.mem_filter.mp hS).2
            have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ K * (1 / 4 : ℝ) ^ (S.card - 1) := by
              have hsub : ((S.card - 1 : ℕ) : ℝ) ≤ K := by
                have : S.card - 1 ≤ S.card := Nat.sub_le _ _
                exact (Nat.cast_le.mpr this).trans hle
              rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.rpow_natCast (4 : ℝ) (S.card - 1),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
              exact Real.one_le_rpow (by norm_num) (by linarith)
            nlinarith [sq_nonneg (biasedFourier Λ u ind S)]
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
            (4 : ℝ) ^ K * (((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hnoise_bound (Real.rpow_nonneg (by norm_num) _))
  -- Sum of low + high = `Var`, so `(31/32) Var ≤ 4^K * (1/4) * D_tot^{3/2} / √M`
  have hcomb : (31 / 32 : ℝ) * (μ * (1 - μ)) ≤
      (4 : ℝ) ^ K * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ)) := by
    have hsplit_var := Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Finset Λ)).erase ∅)
      (fun S : Finset Λ => K < (S.card : ℝ)) (fun S => (biasedFourier Λ u ind S) ^ 2)
    rw [← hvar] at hsplit_var
    linarith [hhi, hlo]
  -- Now bound RHS using `4^K = M^{(log 4)/8} ≤ M^{1/4}`, `D_tot < (1/64) log M * Var`, `(log M)^{3/2} ≤ M^{1/8}`
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h4K : (4 : ℝ) ^ K ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hM_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      have : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    simp only [K]; nlinarith
  have hD_lt : D_tot ≤ (1 / 64 : ℝ) * Real.log (M : ℝ) * (μ * (1 - μ)) := hlt'.le
  have hD32 : D_tot ^ ((3 : ℝ) / 2) ≤ ((1 / 64 : ℝ) * Real.log (M : ℝ) * (μ * (1 - μ))) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hD_nn hD_lt (by norm_num)
  -- Since `Var ≤ 1/4`, `Var^{3/2} ≤ (1/2) Var`
  have hV32 : (μ * (1 - μ)) ^ ((3 : ℝ) / 2) ≤ (1 / 2 : ℝ) * (μ * (1 - μ)) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hvar_pos, Real.rpow_one]
    have hsq : (μ * (1 - μ)) ^ ((1 : ℝ) / 2) ≤ 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    nlinarith
  -- `(log M)^{3/2} ≤ 64 * M^{1/4}` (in fact `log M / 12 ≤ M^{1/12}`, so `(log M)^{3/2} ≤ 12^{3/2} M^{1/8} ≤ 64 M^{1/4}`!)
  have hlog_bound : (Real.log (M : ℝ)) ^ ((3 : ℝ) / 2) ≤ 64 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
    -- `e^{x} ≥ 1 + x + x^2/2` for `x = (1/6) log M ≥ 0` gives `M^{1/6} ≥ (1/72) (log M)^2`,
    -- hence `(log M)^{3/2} ≤ (log M)^2 ≤ 72 M^{1/6} ≤ 64 M^{1/4}` (since `log M > 256`, `M^{1/12} > e^{20} > 2`)!
    have hx : 0 ≤ Real.log (M : ℝ) / 6 := by linarith
    have hexp_ge : 1 + (Real.log (M : ℝ) / 6) + (Real.log (M : ℝ) / 6) ^ 2 / 2 ≤ Real.exp (Real.log (M : ℝ) / 6) := by
      have := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hM16 : Real.exp (Real.log (M : ℝ) / 6) = (M : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.rpow_def_of_pos hM_pos]; congr 1; ring
    rw [hM16] at hexp_ge
    have hlog2_le : (Real.log (M : ℝ)) ^ 2 ≤ 72 * (M : ℝ) ^ ((1 : ℝ) / 6) := by nlinarith
    have hM12_ge : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [Real.rpow_def_of_pos hM_pos]
      linarith [Real.add_one_le_exp (Real.log (M : ℝ) * (1 / 12))]
    have hM16_le : 72 * (M : ℝ) ^ ((1 : ℝ) / 6) ≤ 64 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsplit : (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      rw [hsplit]
      have hpos16 : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hM_pos.le _
      nlinarith
    have hlog32_le : (Real.log (M : ℝ)) ^ ((3 : ℝ) / 2) ≤ (Real.log (M : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (Real.log (M : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  -- Combine all bounds: RHS ≤ `(1/4) * (1/64)^{3/2} * 64 * (1/2) * Var = (1 / 64) * Var < (31/32) * Var`!
  have h64_32 : ((1 / 64 : ℝ)) ^ ((3 : ℝ) / 2) = 1 / 512 := by
    rw [show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (1 / 8 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hRHS_ub : (4 : ℝ) ^ K * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ)) ≤
      (1 / 64 : ℝ) * (μ * (1 - μ)) := by
    have hD_ub2 : D_tot ^ ((3 : ℝ) / 2) ≤ (1 / 16 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * (μ * (1 - μ)) := by
      calc D_tot ^ ((3 : ℝ) / 2)
          ≤ ((1 / 64 : ℝ) * Real.log (M : ℝ) * (μ * (1 - μ))) ^ ((3 : ℝ) / 2) := hD32
        _ = (1 / 64 : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (M : ℝ)) ^ ((3 : ℝ) / 2) * (μ * (1 - μ)) ^ ((3 : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) hvar_nn, Real.mul_rpow (by norm_num) hlogM_pos.le]
        _ ≤ (1 / 512 : ℝ) * (64 * (M : ℝ) ^ ((1 : ℝ) / 4)) * ((1 / 2 : ℝ) * (μ * (1 - μ))) := by
            rw [h64_32]
            have h1 := mul_le_mul_of_nonneg_left hlog_bound (by norm_num : (0 : ℝ) ≤ 1 / 512)
            exact mul_le_mul h1 hV32 (Real.rpow_nonneg hvar_nn _) (by positivity)
        _ = (1 / 16 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * (μ * (1 - μ)) := by ring
    have hsqrtM : (M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (M : ℝ) := by
      rw [← Real.rpow_add hM_pos, Real.sqrt_eq_rpow]; norm_num
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    calc (4 : ℝ) ^ K * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ))
        ≤ (M : ℝ) ^ ((1 : ℝ) / 4) * ((1 / 4) * ((1 / 16 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * (μ * (1 - μ))) / Real.sqrt (M : ℝ)) := by
          gcongr
      _ = (1 / 64 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (M : ℝ)) * (μ * (1 - μ)) := by ring
      _ = (1 / 64 : ℝ) * (μ * (1 - μ)) := by rw [hsqrtM, div_self hsqrt_pos.ne', mul_one]
  linarith

/-- **Unconditional linear-in-`n` sharp-threshold derivative bound for Reed–Muller EXIT functions**:
    For all `n ≥ 2`, `k < n`, and `t ∈ [1/4, 3/4]`,
    `(Real.log 2 / 128) * n * rmExitFunc n k t * (1 - rmExitFunc n k t) ≤ deriv (rmExitFunc n k) t`.
    This proves the Friedgut–Kalai / Kudekar et al. linear-in-`n` derivative bound unconditionally,
    isolating the exact remaining gap to Anthony's Lemma 3 as the `ln n` factor in
    `WreathBourgainKalaiHypothesis`. -/
theorem rmExitFunc_deriv_ge_linear {n k : ℕ} (hn : 2 ≤ n) (_hk : k < n)
    {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (Real.log 2 / 128) * (n : ℝ) * rmExitFunc n k t * (1 - rmExitFunc n k t) ≤
      deriv (rmExitFunc n k) t := by
  classical
  have hcard : 2 ≤ Fintype.card (NonzeroCube n) := by
    rw [card_nonzeroCube]
    have : 4 ≤ 2 ^ n := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hinv : ∀ g ∈ glGroup n, ∀ U : Finset (NonzeroCube n),
      rmExitEvent n k (U.image g) ↔ rmExitEvent n k U := by
    rintro _ ⟨L, rfl⟩ U
    exact glPerm_preserves_rmExitEvent L U
  have hfk := friedgut_kalai_biased hcard (glGroup n) (glGroup_transitive n)
    (rmExitEvent n k) (rmExitEvent_mono n k) hinv ht
  have heq : finErasureProb (NonzeroCube n) (rmExitEvent n k) = rmExitFunc n k := by
    ext u; exact (rmExitFunc_eq_finErasureProb n k u).symm
  rw [heq] at hfk
  -- `Real.log (2^n - 1) ≥ (n / 2) * Real.log 2` for `n ≥ 2` (since `2^n - 1 ≥ 2^{n-1} ≥ 2^{n/2}`)
  have hlog : (n : ℝ) / 2 * Real.log 2 ≤ Real.log (Fintype.card (NonzeroCube n) : ℝ) := by
    rw [card_nonzeroCube]
    have hpow : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by
      have h1 : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
        have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ (n - 1 : ℕ) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n - 1)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact h2.trans (by exact_mod_cast h1)
    have h3 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow
    rwa [Real.log_rpow (by norm_num)] at h3
  have hvar_nn : 0 ≤ rmExitFunc n k t * (1 - rmExitFunc n k t) := by
    have h0 : 0 ≤ rmExitFunc n k t := erasureEventProb_nonneg _ (by linarith [ht.1]) (by linarith [ht.2])
    have h1 : rmExitFunc n k t ≤ 1 := erasureEventProb_le_one _ (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith
  have hstep : (Real.log 2 / 128) * (n : ℝ) * (rmExitFunc n k t * (1 - rmExitFunc n k t)) ≤
      (1 / 64 : ℝ) * Real.log (Fintype.card (NonzeroCube n) : ℝ) *
        (rmExitFunc n k t * (1 - rmExitFunc n k t)) := by
    refine mul_le_mul_of_nonneg_right ?_ hvar_nn
    linarith
  linarith [hstep, hfk,
    show (Real.log 2 / 128) * (n : ℝ) * rmExitFunc n k t * (1 - rmExitFunc n k t) =
      (Real.log 2 / 128) * (n : ℝ) * (rmExitFunc n k t * (1 - rmExitFunc n k t)) by ring,
    show (1 / 64 : ℝ) * Real.log (Fintype.card (NonzeroCube n) : ℝ) * rmExitFunc n k t * (1 - rmExitFunc n k t) =
      (1 / 64 : ℝ) * Real.log (Fintype.card (NonzeroCube n) : ℝ) * (rmExitFunc n k t * (1 - rmExitFunc n k t)) by ring]

end Anthony2026
