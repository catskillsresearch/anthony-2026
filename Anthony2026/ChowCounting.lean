module

public import Anthony2026.BinomialAsymptotics
public import Anthony2026.MedianConcentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counting the Possible Chow Vectors (Section 2.3)

Formalizes the Hoeffding bound, the weighted Chow-vector count, the rounding bounds (2.4),
**Proposition 2.1** (`prop:many`), and the lower bound `Pr(D_n ≥ ℓ_n) → 1` of Theorem 1
from Martin Anthony (2026), *How many Fourier levels determine a random Boolean function?*
(arXiv:2612.47375v1).
-/

@[expose] public section

namespace Anthony2026

/-- Elementary hyperbolic cosine bound: `(e^u + e^{-u}) / 2 ≤ e^{u^2 / 2}` for all `u ∈ ℝ`. -/
lemma half_exp_add_exp_neg_le (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  -- Prove for x ≥ 0 first, then use evenness.
  have hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    -- Step 1: sinh y ≤ y * cosh y for y ≥ 0, i.e. 0 ≤ y * (e^y + e^{-y}) - (e^y - e^{-y}).
    have hsinh : ∀ y : ℝ, 0 ≤ y →
        Real.exp y - Real.exp (-y) ≤ y * (Real.exp y + Real.exp (-y)) := by
      intro y hy
      let f : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
      have hf_deriv : ∀ t : ℝ, HasDerivAt f (t * (Real.exp t - Real.exp (-t))) t := by
        intro t
        have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
        have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          simpa [Function.comp_def] using h
        have hprod : HasDerivAt (fun s => s * (Real.exp s + Real.exp (-s)))
            (1 * (Real.exp t + Real.exp (-t)) + t * (Real.exp t + -Real.exp (-t))) t :=
          (hasDerivAt_id t).mul (h1.add h2)
        have hsub : HasDerivAt (fun s => Real.exp s - Real.exp (-s))
            (Real.exp t - -Real.exp (-t)) t := h1.sub h2
        convert hprod.sub hsub using 1
        ring
      have hf_mono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          rw [(hf_deriv t).deriv]
          have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
          nlinarith
      have h0 : f 0 = 0 := by simp [f]
      have hle := hf_mono (Set.mem_Ici.mpr (le_refl 0)) hy hy
      simp only [f, h0] at hle
      linarith
    -- Step 2: g(t) = e^{-t^2/2} * (e^t + e^{-t}) / 2 is antitone on [0, ∞) and g(0) = 1.
    let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt g (Real.exp (-(t ^ 2 / 2)) *
          ((Real.exp t - Real.exp (-t)) - t * (Real.exp t + Real.exp (-t))) / 2) t := by
      intro t
      have hq : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert (hp.div_const 2).neg using 1
        ring
      have he1 : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
        (Real.hasDerivAt_exp _).comp t hq
      have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using h
      have he2 : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
          ((Real.exp t + -Real.exp (-t)) / 2) t := (h1.add h2).div_const 2
      convert he1.mul he2 using 1
      ring
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hg_deriv t).deriv]
        have hs := hsinh t ht0
        have he : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
        nlinarith
    have hg0 : g 0 = 1 := by simp [g]
    have hgx : g x ≤ 1 := by
      have := hg_anti (Set.mem_Ici.mpr (le_refl 0)) hx hx
      rwa [hg0] at this
    have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hgx (le_of_lt hpos)
    simp only [g, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have := hnonneg (-u) (by linarith)
    simpa [neg_neg, neg_sq, add_comm] using this

/-- Hoeffding's inequality for Rademacher sums over the Boolean cube:
for any `v : Cube n → ℝ` with `S2 = ∑ x, v x ^ 2 > 0` and any `T > 0`,
`Pr(∑ x, f(x) v(x) > T) ≤ exp(-T^2 / (2 S2))`. -/
theorem rademacher_hoeffding {n : ℕ} (v : Cube n → ℝ) (T : ℝ) (hT : 0 < T)
    (hS2 : 0 < ∑ x : Cube n, v x ^ 2) :
    ((Finset.univ.filter (fun f : BoolFun n => T < ∑ x : Cube n, boolVal f x * v x)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤
      Real.exp (-(T ^ 2 / (2 * ∑ x : Cube n, v x ^ 2))) := by
  set S2 := ∑ x : Cube n, v x ^ 2
  set lam := T / S2
  have hlam : 0 < lam := div_pos hT hS2
  set A := Finset.univ.filter (fun f : BoolFun n => T < ∑ x : Cube n, boolVal f x * v x)
  -- Markov's inequality on exp(lam * ∑ x, f(x) v(x))
  have hmarkov : (A.card : ℝ) * Real.exp (lam * T) ≤
      ∑ f : BoolFun n, Real.exp (lam * ∑ x : Cube n, boolVal f x * v x) := by
    calc (A.card : ℝ) * Real.exp (lam * T)
        = ∑ _f ∈ A, Real.exp (lam * T) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ A, Real.exp (lam * ∑ x : Cube n, boolVal f x * v x) := by
          apply Finset.sum_le_sum
          intro f hf
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∑ f : BoolFun n, Real.exp (lam * ∑ x : Cube n, boolVal f x * v x) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
  -- Factor the sum over BoolFun n = Cube n → Bool into a product over Cube n
  have hfactor : ∑ f : BoolFun n, Real.exp (lam * ∑ x : Cube n, boolVal f x * v x) =
      ∏ x : Cube n, (Real.exp (lam * v x) + Real.exp (-(lam * v x))) := by
    have hprod : ∀ f : BoolFun n,
        Real.exp (lam * ∑ x : Cube n, boolVal f x * v x) =
          ∏ x : Cube n, Real.exp (lam * (signReal (f x) * v x)) := by
      intro f
      rw [Finset.mul_sum, Real.exp_sum]
      rfl
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun x b => Real.exp (lam * (signReal b * v x)))]
    apply Finset.prod_congr rfl
    intro x _
    simp [signReal]
  -- Apply half_exp_add_exp_neg_le at each x
  have hmgf : ∏ x : Cube n, (Real.exp (lam * v x) + Real.exp (-(lam * v x))) ≤
      (Fintype.card (BoolFun n) : ℝ) * Real.exp (lam ^ 2 * S2 / 2) := by
    have hcard_prod : (Fintype.card (BoolFun n) : ℝ) = ∏ _x : Cube n, (2 : ℝ) := by
      rw [card_boolFun, Finset.prod_const, Finset.card_univ, card_cube]
      push_cast; rfl
    have hexp_prod : Real.exp (lam ^ 2 * S2 / 2) = ∏ x : Cube n, Real.exp ((lam * v x) ^ 2 / 2) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [S2, mul_pow, Finset.mul_sum, Finset.sum_div]
    rw [hcard_prod, hexp_prod, ← Finset.prod_mul_distrib]
    gcongr with x _
    linarith [half_exp_add_exp_neg_le (lam * v x)]
  have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := card_boolFun_pos n
  have hexp_pos : (0 : ℝ) < Real.exp (lam * T) := Real.exp_pos _
  have hcomb : (A.card : ℝ) * Real.exp (lam * T) ≤
      (Fintype.card (BoolFun n) : ℝ) * Real.exp (lam ^ 2 * S2 / 2) :=
    le_trans hmarkov (hfactor ▸ hmgf)
  rw [div_le_iff₀ hcard_pos]
  have hdiv : (A.card : ℝ) ≤
      (Fintype.card (BoolFun n) : ℝ) * (Real.exp (lam ^ 2 * S2 / 2) / Real.exp (lam * T)) := by
    rw [← mul_div_assoc, le_div_iff₀ hexp_pos]
    exact hcomb
  have hexp_eq : Real.exp (lam ^ 2 * S2 / 2) / Real.exp (lam * T) =
      Real.exp (-(T ^ 2 / (2 * S2))) := by
    rw [← Real.exp_sub]
    congr 1
    simp only [lam]
    have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
    field_simp
    ring
  rw [hexp_eq] at hdiv
  linarith

/-- Union bound on the L1 norm of the degree-`d` Chow vector:
for `d ≤ n` and `R > 0`,
`Pr(∑_{|S| ≤ d} |c_S(f)| > 2 √(2^n R m_{n, d})) ≤ 2^{m_{n, d}} exp(-2 R)`. -/
theorem chow_l1_tail_bound {n d : ℕ} (R : ℝ) (hR : 0 < R) :
    let m := m_nd n d
    let U := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
    ((Finset.univ.filter (fun f : BoolFun n =>
      2 * Real.sqrt ((2 : ℝ) ^ n * R * (m : ℝ)) <
        ∑ S ∈ U, |(chowCoeff f S : ℝ)|)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤
      (2 : ℝ) ^ m * Real.exp (-2 * R) := by
  classical
  intro m U
  have hm_pos : 0 < m := by
    have h0 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
    have hcard : U.card = m := card_subsets_le n d
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨∅, h0⟩
  set T : ℝ := 2 * Real.sqrt ((2 : ℝ) ^ n * R * (m : ℝ))
  have hT_pos : 0 < T := by positivity
  -- For each sign assignment σ : U → Bool, define v_σ(x) = ∑_{S ∈ U} sign(σ S) χ_S(x)
  let vSign : (U → Bool) → Cube n → ℝ := fun σ x =>
    ∑ S : U, signReal (σ S) * chi S.1 x
  -- By orthogonality, ∑_x v_σ(x)^2 = 2^n * m
  have hv_sq : ∀ σ : U → Bool, ∑ x : Cube n, vSign σ x ^ 2 = (2 : ℝ) ^ n * (m : ℝ) := by
    intro σ
    have hsq : ∀ x : Cube n, vSign σ x ^ 2 =
        ∑ S : U, ∑ T' : U, (signReal (σ S) * signReal (σ T')) * (chi S.1 x * chi T'.1 x) := by
      intro x
      simp only [vSign, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S _
      apply Finset.sum_congr rfl; intro T' _
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∀ S : U,
        ∑ x : Cube n, ∑ T' : U, (signReal (σ S) * signReal (σ T')) * (chi S.1 x * chi T'.1 x) =
        ∑ T' : U, (signReal (σ S) * signReal (σ T')) * ∑ x : Cube n, chi S.1 x * chi T'.1 x := by
      intro S
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T' _
      rw [← Finset.mul_sum]
    simp_rw [hswap, orthogonality, mul_ite, mul_zero]
    have hsub_eq : ∀ S T' : U, (S.1 = T'.1) ↔ (S = T') := fun _ _ => Subtype.ext_iff.symm
    simp_rw [hsub_eq]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, signReal_mul_self, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hUcard : U.card = m := card_subsets_le n d
    rw [hUcard]
    ring
  -- Every f with ∑_{S ∈ U} |c_S(f)| > T satisfies ∑_x f(x) v_σ(x) > T for some σ
  have hcover : (Finset.univ.filter (fun f : BoolFun n => T < ∑ S ∈ U, |(chowCoeff f S : ℝ)|)) ⊆
      (Finset.univ : Finset (U → Bool)).biUnion (fun σ =>
        Finset.univ.filter (fun f : BoolFun n => T < ∑ x : Cube n, boolVal f x * vSign σ x)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hf ⊢
    let σ : U → Bool := fun S => decide (0 ≤ chowCoeff f S.1)
    refine ⟨σ, ?_⟩
    have hsum_eq : ∑ x : Cube n, boolVal f x * vSign σ x = ∑ S ∈ U, |(chowCoeff f S : ℝ)| := by
      have h1 : ∑ x : Cube n, boolVal f x * vSign σ x =
          ∑ S : U, signReal (σ S) * (chowCoeff f S.1 : ℝ) := by
        simp only [vSign, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        simp only [chowCoeff, fourierCoeffZ, Int.cast_sum, Int.cast_mul,
          boolValZ_cast_real, chiZ_cast_real, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _; ring
      rw [h1, ← Finset.sum_coe_sort U (fun S => |(chowCoeff f S : ℝ)|)]
      apply Finset.sum_congr rfl
      intro S _
      simp only [σ]
      by_cases h0 : 0 ≤ chowCoeff f S.1
      · have h0r : (0 : ℝ) ≤ (chowCoeff f S.1 : ℝ) := by exact_mod_cast h0
        simp [h0, signReal, abs_of_nonneg h0r]
      · have h0r : (chowCoeff f S.1 : ℝ) ≤ 0 := by
          have : chowCoeff f S.1 < 0 := by omega
          exact_mod_cast le_of_lt this
        simp [h0, signReal, abs_of_nonpos h0r]
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := card_boolFun_pos n
  have hcard_le : ((Finset.univ.filter (fun f : BoolFun n =>
      T < ∑ S ∈ U, |(chowCoeff f S : ℝ)|)).card : ℝ) ≤
      ∑ σ : U → Bool, ((Finset.univ.filter (fun f : BoolFun n =>
        T < ∑ x : Cube n, boolVal f x * vSign σ x)).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hcover) (Finset.card_biUnion_le)
    exact_mod_cast hnat
  calc ((Finset.univ.filter (fun f : BoolFun n =>
          T < ∑ S ∈ U, |(chowCoeff f S : ℝ)|)).card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
      ≤ (∑ σ : U → Bool, ((Finset.univ.filter (fun f : BoolFun n =>
          T < ∑ x : Cube n, boolVal f x * vSign σ x)).card : ℝ)) /
          (Fintype.card (BoolFun n) : ℝ) :=
        div_le_div_of_nonneg_right hcard_le (le_of_lt hcard_pos)
    _ = ∑ σ : U → Bool, ((Finset.univ.filter (fun f : BoolFun n =>
          T < ∑ x : Cube n, boolVal f x * vSign σ x)).card : ℝ) /
          (Fintype.card (BoolFun n) : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ _σ : U → Bool, Real.exp (-2 * R) := by
        apply Finset.sum_le_sum
        intro σ _
        have hS2 : 0 < ∑ x : Cube n, vSign σ x ^ 2 := by rw [hv_sq σ]; positivity
        have hhoeff := rademacher_hoeffding (vSign σ) T hT_pos hS2
        have hexp_eq : -(T ^ 2 / (2 * ∑ x : Cube n, vSign σ x ^ 2)) = -2 * R := by
          rw [hv_sq σ]
          have hsq : T ^ 2 = 4 * ((2 : ℝ) ^ n * R * (m : ℝ)) := by
            simp only [T, mul_pow]
            rw [Real.sq_sqrt (by positivity)]
            ring
          rw [hsq]
          have hden : (2 : ℝ) ^ n * (m : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        rwa [hexp_eq] at hhoeff
    _ = (2 : ℝ) ^ m * Real.exp (-2 * R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, card_subsets_le n d, nsmul_eq_mul]
        push_cast; rfl

/-- Geometric-series bound on an arithmetic progression of integers:
for any finite set `A ⊆ ℤ` whose elements are pairwise congruent modulo `Q ≥ 1`, and any `α > 0`,
`∑ a ∈ A, exp(-α * |a|) ≤ 2 + 2 / (α * Q)`. -/
lemma sum_exp_neg_abs_mod_le {A : Finset ℤ} {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : 0 < α)
    (hmod : ∀ a ∈ A, ∀ b ∈ A, a ≡ b [ZMOD (Q : ℤ)]) :
    ∑ a ∈ A, Real.exp (-(α * |(a : ℝ)|)) ≤ 2 + 2 / (α * (Q : ℝ)) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  set r : ℝ := Real.exp (-(α * (Q : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  -- Helper: any finite set S of nonnegative integers spaced by Q has ∑ exp(-α a) ≤ 1 / (1 - r)
  have hnonneg_sum : ∀ S : Finset ℤ, (∀ a ∈ S, 0 ≤ a) →
      (∀ a ∈ S, ∀ b ∈ S, a ≡ b [ZMOD (Q : ℤ)]) →
      ∑ a ∈ S, Real.exp (-(α * |(a : ℝ)|)) ≤ 1 / (1 - r) := by
    intro S hS_nn hS_mod
    by_cases hne : S.Nonempty
    · obtain ⟨a0, ha0_mem, ha0_min⟩ := S.exists_min_image id hne
      -- Map each a ∈ S to k = ((a - a0) / Q).toNat, which is injective!
      let toK : ℤ → ℕ := fun a => ((a - a0) / (Q : ℤ)).toNat
      have hinj : Set.InjOn toK (S : Set ℤ) := by
        intro a ha b hb hab
        have hda : (Q : ℤ) ∣ (a - a0) := Int.modEq_iff_dvd.mp (hS_mod a0 ha0_mem a ha)
        have hdb : (Q : ℤ) ∣ (b - a0) := Int.modEq_iff_dvd.mp (hS_mod a0 ha0_mem b hb)
        have ha_ge : 0 ≤ a - a0 := sub_nonneg.mpr (ha0_min a ha)
        have hb_ge : 0 ≤ b - a0 := sub_nonneg.mpr (ha0_min b hb)
        have hqa_nn : 0 ≤ (a - a0) / (Q : ℤ) := Int.ediv_nonneg ha_ge (by omega)
        have hqb_nn : 0 ≤ (b - a0) / (Q : ℤ) := Int.ediv_nonneg hb_ge (by omega)
        have hq_eq : (a - a0) / (Q : ℤ) = (b - a0) / (Q : ℤ) := by
          have := congrArg (fun n : ℕ => (n : ℤ)) hab
          simp only [toK, Int.toNat_of_nonneg hqa_nn, Int.toNat_of_nonneg hqb_nn] at this
          exact this
        have ha_eq : (Q : ℤ) * ((a - a0) / (Q : ℤ)) = a - a0 := Int.mul_ediv_cancel' hda
        have hb_eq : (Q : ℤ) * ((b - a0) / (Q : ℤ)) = b - a0 := Int.mul_ediv_cancel' hdb
        rw [hq_eq] at ha_eq
        omega
      have hterm : ∀ a ∈ S, Real.exp (-(α * |(a : ℝ)|)) ≤ r ^ (toK a) := by
        intro a ha
        have ha_nn : 0 ≤ a := hS_nn a ha
        have ha0_nn : 0 ≤ a0 := hS_nn a0 ha0_mem
        have hda : (Q : ℤ) ∣ (a - a0) := Int.modEq_iff_dvd.mp (hS_mod a0 ha0_mem a ha)
        have ha_ge : 0 ≤ a - a0 := sub_nonneg.mpr (ha0_min a ha)
        have hqa_nn : 0 ≤ (a - a0) / (Q : ℤ) := Int.ediv_nonneg ha_ge (by omega)
        have hmul : (Q : ℤ) * (toK a : ℤ) = a - a0 := by
          simp only [toK, Int.toNat_of_nonneg hqa_nn]
          exact Int.mul_ediv_cancel' hda
        have ha_lower : ((toK a : ℕ) : ℝ) * (Q : ℝ) ≤ (a : ℝ) := by
          have : (Q : ℤ) * (toK a : ℤ) ≤ a := by omega
          have hcast : (Q : ℝ) * ((toK a : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
          linarith
        have habs : |(a : ℝ)| = (a : ℝ) := abs_of_nonneg (by exact_mod_cast ha_nn)
        rw [habs, ← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        nlinarith
      set M := (S.image toK).sup id + 1
      have himg_sub : S.image toK ⊆ Finset.range M := by
        intro k hk
        rw [Finset.mem_range]
        have : k ≤ (S.image toK).sup id := Finset.le_sup (f := id) hk
        omega
      calc ∑ a ∈ S, Real.exp (-(α * |(a : ℝ)|))
          ≤ ∑ a ∈ S, r ^ (toK a) := Finset.sum_le_sum hterm
        _ = ∑ k ∈ S.image toK, r ^ k := (Finset.sum_image hinj).symm
        _ ≤ ∑ k ∈ Finset.range M, r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
        _ = (1 - r ^ M) / (1 - r) := by
            rw [geom_sum_eq (ne_of_lt hr_lt1)]
            have hne1 : 1 - r ≠ 0 := by linarith
            have hne2 : r - 1 ≠ 0 := by linarith
            field_simp; ring
        _ ≤ 1 / (1 - r) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            have : 0 ≤ r ^ M := by positivity
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have : 0 < 1 - r := by linarith
      positivity
  -- Split A into A_pos = {a ∈ A | 0 ≤ a} and A_neg = {a ∈ A | a < 0}
  let Apos := A.filter (fun a : ℤ => 0 ≤ a)
  let Aneg := A.filter (fun a : ℤ => a < 0)
  have hsplit : ∑ a ∈ A, Real.exp (-(α * |(a : ℝ)|)) =
      (∑ a ∈ Apos, Real.exp (-(α * |(a : ℝ)|))) + (∑ a ∈ Aneg, Real.exp (-(α * |(a : ℝ)|))) := by
    have hunion : A = Apos ∪ Aneg := by
      ext a
      simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha; rcases le_or_gt 0 a with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hdisj : Disjoint Apos Aneg := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Apos, Aneg, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  have h1 : ∑ a ∈ Apos, Real.exp (-(α * |(a : ℝ)|)) ≤ 1 / (1 - r) := by
    apply hnonneg_sum Apos (fun a ha => (Finset.mem_filter.mp ha).2)
    intro a ha b hb
    exact hmod a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have h2 : ∑ a ∈ Aneg, Real.exp (-(α * |(a : ℝ)|)) ≤ 1 / (1 - r) := by
    let Aneg' := Aneg.image (fun a : ℤ => -a)
    have heq : ∑ a ∈ Aneg, Real.exp (-(α * |(a : ℝ)|)) =
        ∑ a ∈ Aneg', Real.exp (-(α * |(a : ℝ)|)) := by
      rw [Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
      apply Finset.sum_congr rfl
      intro a _
      simp
    rw [heq]
    apply hnonneg_sum Aneg'
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have := (Finset.mem_filter.mp ha).2; omega
    · intro b₁ hb₁ b₂ hb₂
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hb₂
      exact (hmod a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1).neg
  -- Finally, 2 / (1 - e^{-u}) = 2 + 2 / (e^u - 1) ≤ 2 + 2 / u
  have hgeom_ub : 2 / (1 - r) ≤ 2 + 2 / (α * (Q : ℝ)) := by
    set u := α * (Q : ℝ)
    have hu : 0 < u := mul_pos hα hQ_pos
    have h1mr : 0 < 1 - r := by linarith
    have heu : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have hpos_eu : 0 < Real.exp u - 1 := by linarith
    have hid : 2 / (1 - r) = 2 + 2 / (Real.exp u - 1) := by
      have hr_inv : r = (Real.exp u)⁻¹ := by simp [r, u, Real.exp_neg]
      rw [hr_inv]
      have he_ne : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
      have h1_ne : 1 - (Real.exp u)⁻¹ ≠ 0 := by rw [← hr_inv]; linarith
      have h2_ne : Real.exp u - 1 ≠ 0 := ne_of_gt hpos_eu
      field_simp
      ring
    rw [hid]
    have hdiv : 2 / (Real.exp u - 1) ≤ 2 / u :=
      div_le_div_of_nonneg_left (by norm_num) hu heu
    linarith
  have h2r : 1 / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
  linarith

/-- **Weighted Chow-vector count (Section 2.3)**:
for `2 * d < n`, the total weight of all distinct degree-`d` Chow vectors satisfies
`∑_{v ∈ V_d} exp(- (1/√N) ∑_{|S| ≤ d} |v_S|) ≤ 3^{m_{n, d}} * 2^{A_{n, d}}`. -/
theorem weighted_chow_count {n d : ℕ} (hd : 2 * d < n) :
    let U := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
    let chowMap : BoolFun n → (U → ℤ) := fun f S => chowCoeff f S.1
    let V := Finset.univ.image chowMap
    ∑ v ∈ V, Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U, |(v S : ℝ)|)) ≤
      (3 : ℝ) ^ (m_nd n d) * (2 : ℝ) ^ (A_nd n d) := by
  classical
  -- Prove more generally by induction on the size of any downward-closed family U₀ ⊆ U!
  have hgen : ∀ (k : ℕ) (U₀ : Finset (Finset (Fin n))),
      U₀.card = k →
      (∀ S ∈ U₀, S.card ≤ d) →
      (∀ S ∈ U₀, ∀ T ⊆ S, T ∈ U₀) →
      ∑ v ∈ (Finset.univ.image (fun f : BoolFun n => fun S : U₀ => chowCoeff f S.1)),
        Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₀, |(v S : ℝ)|)) ≤
        ∏ S ∈ U₀, (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (S.card : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro U₀ hk _ _
      have hU0 : U₀ = ∅ := Finset.card_eq_zero.mp hk
      subst hU0
      have hcard1 : (Finset.univ.image (fun f : BoolFun n =>
          fun S : (∅ : Finset (Finset (Fin n))) => chowCoeff f S.1)).card = 1 := by
        apply Finset.card_eq_one.mpr
        refine ⟨fun S => False.elim (Finset.notMem_empty S.1 S.2), ?_⟩
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; funext S; exact False.elim (Finset.notMem_empty S.1 S.2)
        · rintro rfl; refine ⟨fun _ => false, ?_⟩; funext S; exact False.elim (Finset.notMem_empty S.1 S.2)
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hcard1
      rw [hv0, Finset.sum_singleton, Finset.prod_empty]
      simp
    | succ m ih =>
      intro U₀ hk hU_le hU_down
      -- Pick a maximal-cardinality element Smax ∈ U₀; then U₁ = U₀.erase Smax is downward-closed!
      have hne : U₀.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := U₀.exists_max_image Finset.card hne
      let U₁ := U₀.erase Smax
      have hU1_card : U₁.card = m := by rw [Finset.card_erase_of_mem hSmax_mem, hk]; omega
      have hU1_le : ∀ S ∈ U₁, S.card ≤ d := fun S hS => hU_le S (Finset.mem_of_mem_erase hS)
      have hU1_down : ∀ S ∈ U₁, ∀ T ⊆ S, T ∈ U₁ := by
        intro S hS T hTS
        have hS_in : S ∈ U₀ := Finset.mem_of_mem_erase hS
        have hT_in : T ∈ U₀ := hU_down S hS_in T hTS
        refine Finset.mem_erase.mpr ⟨?_, hT_in⟩
        intro hEq
        rw [hEq] at hTS
        have hcard_le : Smax.card ≤ S.card := Finset.card_le_card hTS
        have hcard_ge : S.card ≤ Smax.card := hSmax_max S hS_in
        have hSeq : Smax = S := Finset.eq_of_subset_of_card_le hTS (by omega)
        exact (Finset.mem_erase.mp hS).1 hSeq.symm
      -- Define restriction map res : (U₀ → ℤ) → (U₁ → ℤ)
      let res : (U₀ → ℤ) → (U₁ → ℤ) := fun v S => v ⟨S.1, Finset.mem_of_mem_erase S.2⟩
      let V₀ := Finset.univ.image (fun f : BoolFun n => fun S : U₀ => chowCoeff f S.1)
      let V₁ := Finset.univ.image (fun f : BoolFun n => fun S : U₁ => chowCoeff f S.1)
      have hres_maps : ∀ v ∈ V₀, res v ∈ V₁ := by
        intro v hv
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
      -- Partition V₀ by fibers of res over V₁
      have hfiber_sum : ∑ v ∈ V₀, Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₀, |(v S : ℝ)|)) =
          ∑ w ∈ V₁, ∑ v ∈ V₀.filter (fun v => res v = w),
            Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₀, |(v S : ℝ)|)) :=
        (Finset.sum_fiberwise_of_maps_to hres_maps _).symm
      -- For each fixed w ∈ V₁, bound the fiber sum by (3 * 2^{n/2 - |Smax|}) * weight(w)
      have hfiber_le : ∀ w ∈ V₁,
          ∑ v ∈ V₀.filter (fun v => res v = w),
            Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₀, |(v S : ℝ)|)) ≤
          (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (Smax.card : ℝ))) *
            Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₁, |(w S : ℝ)|)) := by
        intro w _
        let fib := V₀.filter (fun v => res v = w)
        -- On fib, the map v ↦ v ⟨Smax, hSmax_mem⟩ is injective!
        let evalMax : (U₀ → ℤ) → ℤ := fun v => v ⟨Smax, hSmax_mem⟩
        have hinj : Set.InjOn evalMax (fib : Set (U₀ → ℤ)) := by
          intro v₁ hv₁ v₂ hv₂ hEq
          have h1 : res v₁ = w := (Finset.mem_filter.mp hv₁).2
          have h2 : res v₂ = w := (Finset.mem_filter.mp hv₂).2
          funext ⟨S, hS⟩
          by_cases hSm : S = Smax
          · subst hSm; exact hEq
          · have hSU1 : S ∈ U₁ := Finset.mem_erase.mpr ⟨hSm, hS⟩
            have := congrFun (h1.trans h2.symm) ⟨S, hSU1⟩
            exact this
        -- All elements of fib.image evalMax are pairwise congruent mod 2^{|Smax| + 1}!
        have hmod : ∀ a ∈ fib.image evalMax, ∀ b ∈ fib.image evalMax,
            a ≡ b [ZMOD ((2 ^ (Smax.card + 1) : ℕ) : ℤ)] := by
          intro a ha b hb
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨hv₁V0, hres1⟩ := Finset.mem_filter.mp hv₁
          obtain ⟨hv₂V0, hres2⟩ := Finset.mem_filter.mp hv₂
          obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hv₁V0
          obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp hv₂V0
          have hc1 := chow_congruence f₁ Smax
          have hc2 := chow_congruence f₂ Smax
          -- All proper subsets T ⊂ Smax are in U₁, so chowCoeff f₁ T = chowCoeff f₂ T!
          have hprop : ∑ T ∈ Smax.powerset.erase Smax, chowCoeff f₁ T =
              ∑ T ∈ Smax.powerset.erase Smax, chowCoeff f₂ T := by
            apply Finset.sum_congr rfl
            intro T hT
            have hTne : T ≠ Smax := (Finset.mem_erase.mp hT).1
            have hTsub : T ⊆ Smax := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
            have hTU1 : T ∈ U₁ := Finset.mem_erase.mpr ⟨hTne, hU_down Smax hSmax_mem T hTsub⟩
            exact congrFun (hres1.trans hres2.symm) ⟨T, hTU1⟩
          have hsplit1 : ∑ T ∈ Smax.powerset, chowCoeff f₁ T =
              chowCoeff f₁ Smax + ∑ T ∈ Smax.powerset.erase Smax, chowCoeff f₁ T :=
            (Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Finset.Subset.rfl)).symm
          have hsplit2 : ∑ T ∈ Smax.powerset, chowCoeff f₂ T =
              chowCoeff f₂ Smax + ∑ T ∈ Smax.powerset.erase Smax, chowCoeff f₂ T :=
            (Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Finset.Subset.rfl)).symm
          have htr := hc1.trans hc2.symm
          rw [hsplit1, hsplit2, hprop] at htr
          push_cast
          exact Int.ModEq.add_right_cancel' _ htr
        -- Factor out the weight of w
        have hsum_eq : ∑ v ∈ fib, Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₀, |(v S : ℝ)|)) =
            (∑ a ∈ fib.image evalMax, Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * |(a : ℝ)|))) *
              Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₁, |(w S : ℝ)|)) := by
          rw [Finset.sum_mul, Finset.sum_image hinj]
          apply Finset.sum_congr rfl
          intro v hv
          have hresv : res v = w := (Finset.mem_filter.mp hv).2
          rw [← Real.exp_add]
          congr 1
          have hU0_sum : ∑ S : U₀, |(v S : ℝ)| =
              |(evalMax v : ℝ)| + ∑ S : U₁, |(w S : ℝ)| := by
            have hsub1 : ∑ S : U₀, |(v S : ℝ)| =
                ∑ S ∈ U₀.attach, |(v S : ℝ)| := rfl
            have hmem_att : (⟨Smax, hSmax_mem⟩ : U₀) ∈ U₀.attach := Finset.mem_attach _ _
            rw [hsub1, ← Finset.add_sum_erase _ _ hmem_att]
            congr 1
            refine Finset.sum_bij (fun S hS => ⟨S.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hS).1 (Subtype.ext h), S.2⟩⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro b _
              refine ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩, ?_, rfl⟩
              exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
            · intro a ha
              have hne' : a.1 ≠ Smax := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
              have hw := congrFun hresv ⟨a.1, Finset.mem_erase.mpr ⟨hne', a.2⟩⟩
              simp only [res] at hw
              rw [hw]
          rw [hU0_sum]
          ring
        rw [hsum_eq]
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        have hα_pos : (0 : ℝ) < (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by positivity
        have hgeom := sum_exp_neg_abs_mod_le (Nat.one_le_two_pow) hα_pos hmod
        -- Show 2 + 2 / ((√(2^n))⁻¹ * 2^{|Smax|+1}) ≤ 3 * 2^{n/2 - |Smax|}
        have hpow_eq : 2 / ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ((2 ^ (Smax.card + 1) : ℕ) : ℝ)) =
            (2 : ℝ) ^ ((n : ℝ) / 2 - (Smax.card : ℝ)) := by
          have hsqrt : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [hsqrt]
          have hcast : ((2 ^ (Smax.card + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (Smax.card : ℝ) := by
            push_cast; rw [pow_succ, Real.rpow_natCast]; ring
          rw [hcast, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          have h1 : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (Smax.card : ℝ) ≠ 0 := by positivity
          field_simp
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - (Smax.card : ℝ)) := by
          apply Real.one_le_rpow (by norm_num)
          have hSc : Smax.card ≤ d := hU_le Smax hSmax_mem
          have hlt : 2 * Smax.card < n := by omega
          have hcast : (2 : ℝ) * (Smax.card : ℝ) < (n : ℝ) := by exact_mod_cast hlt
          linarith
        linarith
      -- Combine fiber bounds with IH!
      rw [hfiber_sum]
      calc ∑ w ∈ V₁, ∑ v ∈ V₀.filter (fun v => res v = w),
            Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₀, |(v S : ℝ)|))
          ≤ ∑ w ∈ V₁, (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (Smax.card : ℝ))) *
              Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₁, |(w S : ℝ)|)) :=
            Finset.sum_le_sum hfiber_le
        _ = (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (Smax.card : ℝ))) *
              ∑ w ∈ V₁, Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U₁, |(w S : ℝ)|)) := by
            rw [← Finset.mul_sum]
        _ ≤ (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (Smax.card : ℝ))) *
              ∏ S ∈ U₁, (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (S.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (ih U₁ hU1_card hU1_le hU1_down) (by positivity)
        _ = ∏ S ∈ U₀, (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (S.card : ℝ))) :=
            Finset.mul_prod_erase U₀ (fun S => 3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (S.card : ℝ))) hSmax_mem
  -- Apply hgen to U = {S : Finset (Fin n) | S.card ≤ d}
  intro U chowMap V
  have hU_card : U.card = m_nd n d := card_subsets_le n d
  have hU_le : ∀ S ∈ U, S.card ≤ d := fun S hS => (Finset.mem_filter.mp hS).2
  have hU_down : ∀ S ∈ U, ∀ T ⊆ S, T ∈ U := fun S hS T hTS =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ T, le_trans (Finset.card_le_card hTS) (hU_le S hS)⟩
  have hres := hgen (m_nd n d) U hU_card hU_le hU_down
  -- Evaluate ∏ S ∈ U, (3 * 2^{n/2 - |S|}) = 3^{m_nd n d} * 2^{A_nd n d}
  have hprod_eq : ∏ S ∈ U, (3 * (2 : ℝ) ^ ((n : ℝ) / 2 - (S.card : ℝ))) =
      (3 : ℝ) ^ (m_nd n d) * (2 : ℝ) ^ (A_nd n d) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hU_card, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2
    -- Show ∑ S ∈ U, (n/2 - |S|) = A_nd n d
    have hpart : U = (Finset.range (d + 1)).biUnion
        (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
      ext S
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hS⟩ => by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · unfold A_nd
      apply Finset.sum_congr rfl
      intro j _
      have hconst : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ((n : ℝ) / 2 - (S.card : ℝ)) =
          ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            ((n : ℝ) / 2 - (j : ℝ)) := by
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
  rwa [hprod_eq] at hres

/-- Finite-n quantitative form of **Proposition 2.1**: for any `n, d` with `2 * d < n`, `R > 0`,
and `M > 0`, the proportion of Boolean functions with `|[f]_d| < M` is bounded by
`3^m * 2^{A_{n,d}} * exp(2 √(R m)) * M / 2^{2^n} + 2^m * exp(-2 R)`. -/
theorem prob_small_chowClass_le {n d : ℕ} (hd : 2 * d < n) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    let m := m_nd n d
    ((Finset.univ.filter (fun f : BoolFun n => ((chowClass d f).card : ℝ) < M)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤
      ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) * M) /
        (2 : ℝ) ^ (2 ^ n) + (2 : ℝ) ^ m * Real.exp (-2 * R) := by
  classical
  intro m
  set U := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
  set T : ℝ := 2 * Real.sqrt ((2 : ℝ) ^ n * R * (m : ℝ))
  let good : Finset (BoolFun n) := Finset.univ.filter (fun f => ∑ S ∈ U, |(chowCoeff f S : ℝ)| ≤ T)
  let bad : Finset (BoolFun n) := Finset.univ.filter (fun f => T < ∑ S ∈ U, |(chowCoeff f S : ℝ)|)
  let small : Finset (BoolFun n) := Finset.univ.filter (fun f => ((chowClass d f).card : ℝ) < M)
  let chowMap : BoolFun n → (U → ℤ) := fun f S => chowCoeff f S.1
  let Vgood := good.image chowMap
  -- Bound |Vgood| via weighted_chow_count: |Vgood| * exp(-2 √(R m)) ≤ W_m ≤ 3^m * 2^{A_{n, d}}
  have hK_bound : (Vgood.card : ℝ) ≤
      (3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) := by
    have hVsub : Vgood ⊆ Finset.univ.image chowMap := Finset.image_subset_image (Finset.subset_univ _)
    have hterm_ge : ∀ v ∈ Vgood,
        Real.exp (-(2 * Real.sqrt (R * (m : ℝ)))) ≤
          Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U, |(v S : ℝ)|)) := by
      intro v hv
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
      have hfl1 : ∑ S ∈ U, |(chowCoeff f S : ℝ)| ≤ T := (Finset.mem_filter.mp hf).2
      apply Real.exp_le_exp.mpr
      have hsum_eq : ∑ S : U, |(chowCoeff f S.1 : ℝ)| = ∑ S ∈ U, |(chowCoeff f S : ℝ)| :=
        Finset.sum_coe_sort U (fun S => |(chowCoeff f S : ℝ)|)
      rw [hsum_eq]
      have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity
      have hT_div : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * T = 2 * Real.sqrt (R * (m : ℝ)) := by
        simp only [T]
        rw [mul_assoc ((2 : ℝ) ^ n), Real.sqrt_mul (by positivity)]
        field_simp
      have hmul := mul_le_mul_of_nonneg_left hfl1 (le_of_lt (inv_pos.mpr hsqrt_pos))
      linarith
    have h1 : (Vgood.card : ℝ) * Real.exp (-(2 * Real.sqrt (R * (m : ℝ)))) ≤
        (3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) := by
      calc (Vgood.card : ℝ) * Real.exp (-(2 * Real.sqrt (R * (m : ℝ))))
          = ∑ _v ∈ Vgood, Real.exp (-(2 * Real.sqrt (R * (m : ℝ)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Vgood, Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U, |(v S : ℝ)|)) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ v ∈ Finset.univ.image chowMap,
              Real.exp (-((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ S : U, |(v S : ℝ)|)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hVsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
        _ ≤ (3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) := weighted_chow_count hd
    have hexp_pos : 0 < Real.exp (2 * Real.sqrt (R * (m : ℝ))) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  -- Bound |(small ∩ good)| ≤ |Vgood| * M
  have hsmall_good : ((small ∩ good).card : ℝ) ≤ (Vgood.card : ℝ) * M := by
    have hmaps : ∀ f ∈ small ∩ good, chowMap f ∈ Vgood := fun f hf =>
      Finset.mem_image_of_mem chowMap (Finset.mem_inter.mp hf).2
    have hfib : (small ∩ good).card =
        ∑ v ∈ Vgood, ((small ∩ good).filter (fun f => chowMap f = v)).card :=
      (Finset.card_eq_sum_card_fiberwise hmaps)
    rw [hfib, Nat.cast_sum]
    calc ∑ v ∈ Vgood, (((small ∩ good).filter (fun f => chowMap f = v)).card : ℝ)
        ≤ ∑ _v ∈ Vgood, M := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hne : ((small ∩ good).filter (fun f => chowMap f = v)).Nonempty
          · obtain ⟨f0, hf0⟩ := hne
            have hf0_small : ((chowClass d f0).card : ℝ) < M :=
              (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hf0).1).1).2
            have hf0_v : chowMap f0 = v := (Finset.mem_filter.mp hf0).2
            have hsub_cl : (small ∩ good).filter (fun f => chowMap f = v) ⊆ chowClass d f0 := by
              intro g hg
              have hgv : chowMap g = v := (Finset.mem_filter.mp hg).2
              simp only [chowClass, Finset.mem_filter, Finset.mem_univ, true_and]
              intro S hS
              have := congrFun (hf0_v.trans hgv.symm) ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
              exact this
            have hcle : (((small ∩ good).filter (fun f => chowMap f = v)).card : ℝ) ≤
                ((chowClass d f0).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_cl)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            exact hM
      _ = (Vgood.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  -- small ⊆ (small ∩ good) ∪ bad
  have hsmall_le : (small.card : ℝ) ≤ ((small ∩ good).card : ℝ) + (bad.card : ℝ) := by
    have hsub : small ⊆ (small ∩ good) ∪ bad := by
      intro f hf
      by_cases h : ∑ S ∈ U, |(chowCoeff f S : ℝ)| ≤ T
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hf, Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩⟩)
      · push Not at h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
    have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hcard_eq : (Fintype.card (BoolFun n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [card_boolFun]; push_cast; rfl
  have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := card_boolFun_pos n
  have hbad := chow_l1_tail_bound (n := n) (d := d) R hR
  calc (small.card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
      ≤ (((small ∩ good).card : ℝ) + (bad.card : ℝ)) / (Fintype.card (BoolFun n) : ℝ) :=
        div_le_div_of_nonneg_right hsmall_le (le_of_lt hcard_pos)
    _ = ((small ∩ good).card : ℝ) / (Fintype.card (BoolFun n) : ℝ) +
          (bad.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) := add_div _ _ _
    _ ≤ ((Vgood.card : ℝ) * M) / (2 : ℝ) ^ (2 ^ n) + (2 : ℝ) ^ m * Real.exp (-2 * R) := by
        rw [hcard_eq] at *
        have h1 : ((small ∩ good).card : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤
            ((Vgood.card : ℝ) * M) / (2 : ℝ) ^ (2 ^ n) :=
          div_le_div_of_nonneg_right hsmall_good (by positivity)
        linarith
    _ ≤ ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) * M) /
          (2 : ℝ) ^ (2 ^ n) + (2 : ℝ) ^ m * Real.exp (-2 * R) := by
        have h1 : ((Vgood.card : ℝ) * M) / (2 : ℝ) ^ (2 ^ n) ≤
            ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n d) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) * M) /
              (2 : ℝ) ^ (2 ^ n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK_bound hM) (by positivity)
        linarith

end Anthony2026
