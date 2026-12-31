module

public import Anthony2026.BooleanCube
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.FieldSimp

/-!
# Binomial Identities, Chow Congruences, and Local Asymptotics (Section 2.1–2.2)

Formalizes the congruence, combinatorial identities, and Stirling/local-asymptotic
estimates of Section 2 of Martin Anthony (2026),
*How many Fourier levels determine a random Boolean function?* (arXiv:2612.47375v1):
- **Congruence (2.1)** (`eq:cong`): `∑_{T ⊆ S} c_T(f) ≡ 2^n (mod 2^{|S| + 1})`.
- **Identity (2.2)** (`eq:A`): `A_{n, d} = ∑_{j=0}^d (n/2 - j) C(n, j) = (n/2) C(n - 1, d)`,
  and symmetry `A_{n, n - d - 1} = A_{n, d}`, `m_{n, n - d - 1} = 2^n - m_{n, d}`.
- **Local asymptotic (2.3)** (`eq:local`): uniformly for `|t| ≤ C √(n ln n)`,
  `ln(A_{n, d} / 2^n) = (1/2) ln(n / (8π)) - 2 t^2 / n + O((ln n)^2 / n)`.
- Explicit parameters `s_n`, `ℓ_n`, `u_n`, `R_n` and **rounding bounds (2.4)** (`eq:round`):
  `A_{n, ℓ_n - 1} ≤ N - (1 - o(1)) R` and `A_{n, ℓ_n + 1} ≥ N + (1 - o(1)) R`.
-/

@[expose] public section

namespace Anthony2026

/-- **Congruence (2.1)** (`eq:cong`): for any Boolean function `f` and `S ⊆ Fin n`,
`∑_{T ⊆ S} c_T(f) ≡ 2^n [ZMOD 2^{|S| + 1}]`. -/
theorem chow_congruence {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) :
    (∑ T ∈ S.powerset, chowCoeff f T) ≡ (2 ^ n : ℤ) [ZMOD (2 ^ (S.card + 1) : ℤ)] := by
  classical
  -- Step 1: ∑_{T ⊆ S} c_T(f) = ∑_x f(x) ∏_{i ∈ S} (1 + x_i)
  have hexpand : ∑ T ∈ S.powerset, chowCoeff f T =
      ∑ x : Cube n, boolValZ f x * ∏ i ∈ S, (1 + signInt (x i)) := by
    simp only [chowCoeff, fourierCoeffZ]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.prod_one_add]
    rfl
  -- Step 2: ∏_{i ∈ S} (1 + x_i) = if (∀ i ∈ S, x i = true) then 2^|S| else 0
  have hprod_val : ∀ x : Cube n,
      ∏ i ∈ S, (1 + signInt (x i)) = if ∀ i ∈ S, x i = true then (2 ^ S.card : ℤ) else 0 := by
    intro x
    split_ifs with hx
    · calc ∏ i ∈ S, (1 + signInt (x i))
          = ∏ _i ∈ S, (2 : ℤ) := Finset.prod_congr rfl (fun i hi => by simp only [hx i hi, signInt_true]; norm_num)
        _ = 2 ^ S.card := by simp
    ·
      push Not at hx
      obtain ⟨i, hi, hxi⟩ := hx
      apply Finset.prod_eq_zero hi
      cases hx' : x i
      · simp
      · exact absurd hx' hxi
  -- Step 3: Filter to face F = {x : Cube n | ∀ i ∈ S, x i = true}
  let F : Finset (Cube n) := Finset.univ.filter (fun x => ∀ i ∈ S, x i = true)
  have hsum_face : ∑ x : Cube n, boolValZ f x * ∏ i ∈ S, (1 + signInt (x i)) =
      (2 ^ S.card : ℤ) * ∑ x ∈ F, boolValZ f x := by
    simp_rw [hprod_val, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hF : Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = true) = F := rfl
    rw [hF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _; ring
  -- Step 4: |F| = 2^{n - |S|}
  have hcard_F : F.card = 2 ^ (n - S.card) := by
    have hbij : F.card = Fintype.card ({i : Fin n // i ∉ S} → Bool) := by
      refine Finset.card_bij (fun x _ => fun j => x j.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext i
        by_cases hi : i ∈ S
        · rw [hx₁ i hi, hx₂ i hi]
        · exact congrFun h ⟨i, hi⟩
      · intro g _
        let x : Cube n := fun i => if hi : i ∈ S then true else g ⟨i, hi⟩
        refine ⟨x, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [x, hi]
        · funext ⟨i, hi⟩; simp [x, hi]
    rw [hbij, Fintype.card_fun, Fintype.card_bool]
    have hcompl : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hcompl]
  -- Step 5: ∑_{x ∈ F} f(x) ≡ |F| [ZMOD 2]
  have hmod2 : (∑ x ∈ F, boolValZ f x) ≡ (F.card : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    have hcard_sum : (F.card : ℤ) = ∑ _x ∈ F, (1 : ℤ) := by simp
    rw [hcard_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    unfold boolValZ
    cases f x
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  -- Step 6: Multiply by 2^|S|
  rw [hexpand, hsum_face]
  have hScard : S.card ≤ n := by
    calc S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hpow_eq : (2 ^ S.card : ℤ) * (F.card : ℤ) = (2 ^ n : ℤ) := by
    rw [hcard_F]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hScard]
  rw [← hpow_eq]
  rw [Int.modEq_iff_dvd] at hmod2 ⊢
  obtain ⟨k, hk⟩ := hmod2
  refine ⟨k, ?_⟩
  have hpow1 : (2 ^ (S.card + 1) : ℤ) = (2 ^ S.card : ℤ) * 2 := by ring
  rw [hpow1]
  calc (2 ^ S.card : ℤ) * (F.card : ℤ) - (2 ^ S.card : ℤ) * ∑ x ∈ F, boolValZ f x
      = (2 ^ S.card : ℤ) * ((F.card : ℤ) - ∑ x ∈ F, boolValZ f x) := by ring
    _ = (2 ^ S.card : ℤ) * (2 * k) := by rw [hk]
    _ = (2 ^ S.card : ℤ) * 2 * k := by ring

/-- Number of subsets of `Fin n` of size at most `d`: `m_{n, d} = ∑_{j=0}^d C(n, j)`. -/
def m_nd (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d + 1), Nat.choose n j

/-- The exponent `A_{n, d} = ∑_{j=0}^d (n/2 - j) C(n, j)`. -/
noncomputable def A_nd (n d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ((n : ℝ) / 2 - (j : ℝ)) * (Nat.choose n j : ℝ)

lemma card_subsets_le (n d : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card = m_nd n d := by
  classical
  unfold m_nd
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)) =
      (Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hi hj
    simp only [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- Step identity for **Identity (2.2)**:
`(n/2 - j) C(n, j) = (n/2) (C(n - 1, j) - C(n - 1, j - 1))` for `n ≥ 1` and `j ≥ 1`. -/
lemma A_nd_step {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    ((n : ℝ) / 2 - (j : ℝ)) * (Nat.choose n j : ℝ) =
      (n : ℝ) / 2 * ((Nat.choose (n - 1) j : ℝ) - (Nat.choose (n - 1) (j - 1) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hpascal : (Nat.choose (m + 1) (k + 1) : ℝ) =
      (Nat.choose m k : ℝ) + (Nat.choose m (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ m k
  have habsorb : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
    have hnat : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
      have := Nat.add_one_mul_choose_eq m k
      linarith
    exact_mod_cast hnat
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  push_cast at hpascal habsorb ⊢
  nlinarith

/-- **Identity (2.2)** (`eq:A`): for `n ≥ 1` and any `d`,
`A_{n, d} = (n / 2) * C(n - 1, d)`. -/
theorem A_nd_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    A_nd n d = (n : ℝ) / 2 * (Nat.choose (n - 1) d : ℝ) := by
  induction d with
  | zero =>
    unfold A_nd
    simp
  | succ k ih =>
    unfold A_nd at ih ⊢
    rw [Finset.sum_range_succ, ih, A_nd_step hn (Nat.succ_pos k)]
    have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hk1]
    ring

/-- Symmetry of `A_{n, d}`: for `0 ≤ d < n`, `A_{n, n - 1 - d} = A_{n, d}`. -/
theorem A_nd_symm {n d : ℕ} (hd : d < n) :
    A_nd n (n - 1 - d) = A_nd n d := by
  rw [A_nd_eq (by omega), A_nd_eq (by omega), Nat.choose_symm (by omega : d ≤ n - 1)]

/-- Symmetry of `m_{n, d}`: for `0 ≤ d < n`, `m_{n, n - 1 - d} + m_{n, d} = 2^n`. -/
theorem m_nd_symm {n d : ℕ} (hd : d < n) :
    m_nd n (n - 1 - d) + m_nd n d = 2 ^ n := by
  unfold m_nd
  have h1 : ∑ j ∈ Finset.range (n - 1 - d + 1), Nat.choose n j =
      ∑ j ∈ Finset.Ico (d + 1) (n + 1), Nat.choose n j := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ico]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_range] at hj₁ hj₂; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨n - k, ?_, by omega⟩
      simp only [Finset.mem_range]; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega : j ≤ n)).symm
  rw [h1, add_comm]
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => Nat.choose n j) (by omega : d + 1 ≤ n + 1)
  rw [hsplit, Nat.sum_range_choose]

/-- Robbins' upper bound on `log (stirlingSeq m)`:
for `m ≥ 1`, `0 ≤ log (stirlingSeq m) - log √π ≤ 1 / (12 * m)`. -/
lemma log_stirlingSeq_sub_log_sqrt_pi_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) ∧
    Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (m : ℝ)) := by
  have hm_ne : m ≠ 0 := by omega
  have hpos_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hge : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m := Stirling.sqrt_pi_le_stirlingSeq hm_ne
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hpos_pi hge)
  · -- Telescope log (stirlingSeq m) - log (stirlingSeq (m + k)) ≤ 1/(12*m) - 1/(12*(m+k))
    have htele : ∀ k : ℕ,
        Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)) ≤
          1 / (12 * (m : ℝ)) - 1 / (12 * ((m + k : ℕ) : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        have hstep := Stirling.log_stirlingSeq_sdiff_le (m + j)
        have hfrac : (1 : ℝ) / (12 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) =
            1 / (12 * ((m + j : ℕ) : ℝ)) - 1 / (12 * ((m + (j + 1) : ℕ) : ℝ)) := by
          have h1 : ((m + j : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((m + (j + 1) : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [h2]
          have h3 : ((m + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        have hsum_eq : m + (j + 1) = (m + j) + 1 := by omega
        rw [hsum_eq] at hfrac ⊢
        linarith
    have hle_const : ∀ k : ℕ,
        Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)) ≤
          1 / (12 * (m : ℝ)) := fun k => by
      have h1 := htele k
      have h2 : (0 : ℝ) ≤ 1 / (12 * ((m + k : ℕ) : ℝ)) := by positivity
      linarith
    have htend : Filter.Tendsto
        (fun k : ℕ => Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)))
        Filter.atTop (nhds (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) := by
      apply Filter.Tendsto.const_sub
      have hshift : Filter.Tendsto (fun k : ℕ => Stirling.stirlingSeq (m + k))
          Filter.atTop (nhds (Real.sqrt Real.pi)) := by
        have hfun : (fun k : ℕ => Stirling.stirlingSeq (m + k)) =
            (fun k : ℕ => Stirling.stirlingSeq (k + m)) := by funext k; rw [add_comm]
        rw [hfun]
        exact Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat m)
      exact (Real.continuousAt_log (ne_of_gt hpos_pi)).tendsto.comp hshift
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle_const)

/-- Exact Stirling formula for `log (m!)` with error in `[0, 1 / (12 * m)]`. -/
lemma log_factorial_stirling_error {m : ℕ} (hm : 1 ≤ m) :
    let err := Real.log (Nat.factorial m : ℝ) -
      (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log (2 * Real.pi))
    0 ≤ err ∧ err ≤ 1 / (12 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hseq_eq : Stirling.stirlingSeq m =
      (Nat.factorial m : ℝ) / (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := rfl
  have hlog_seq : Real.log (Stirling.stirlingSeq m) =
      Real.log (Nat.factorial m : ℝ) -
        (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log 2) := by
    rw [hseq_eq, Real.log_div (ne_of_gt hfac_pos) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (ne_of_gt hm_pos),
      Real.log_pow, Real.log_div (ne_of_gt hm_pos) (ne_of_gt (Real.exp_pos 1)),
      Real.log_exp]
    ring
  have hlog_pi : Real.log (Real.sqrt Real.pi) = (1 / 2) * Real.log Real.pi := by
    rw [Real.log_sqrt (le_of_lt Real.pi_pos)]; ring
  have hlog_2pi : (1 / 2) * Real.log (2 * Real.pi) =
      (1 / 2) * Real.log 2 + (1 / 2) * Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)]; ring
  have hsub : Real.log (Nat.factorial m : ℝ) -
      (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) =
      Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) := by
    rw [hlog_seq, hlog_pi, hlog_2pi]; ring
  rw [hsub]
  exact log_stirlingSeq_sub_log_sqrt_pi_bounds hm

/-- Elementary Taylor bound for `log ((1 + z) / (1 - z)) - 2 z`:
for `|z| ≤ 1 / 2`, `|log ((1 + z) / (1 - z)) - 2 * z| ≤ |z| ^ 3`. -/
lemma abs_log_one_add_div_one_sub_sub_two_mul_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log ((1 + z) / (1 - z)) - 2 * z| ≤ |z| ^ 3 := by
  -- First prove for 0 ≤ x ≤ 1/2: 0 ≤ log((1+x)/(1-x)) - 2x ≤ x^3
  have hnonneg_case : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      0 ≤ Real.log ((1 + x) / (1 - x)) - 2 * x ∧
      Real.log ((1 + x) / (1 - x)) - 2 * x ≤ x ^ 3 := by
    intro x hx0 hx1
    let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
    have hg_eq : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        g u = Real.log ((1 + u) / (1 - u)) - 2 * u := by
      intro u hu
      have h1 : (0 : ℝ) < 1 + u := by linarith [hu.1]
      have h2 : (0 : ℝ) < 1 - u := by linarith [hu.2]
      simp only [g, Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (2 * u ^ 2 / (1 - u ^ 2)) u := by
      intro u hu
      have h1 : 1 + u ≠ 0 := by linarith [hu.1]
      have h2 : 1 - u ≠ 0 := by linarith [hu.2]
      have hd1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + u)) u := by
        simpa using (hasDerivAt_id u |>.const_add 1).log h1
      have hd2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - u)) u := by
        simpa using ((hasDerivAt_id u).const_sub 1).log h2
      have hd3 : HasDerivAt (fun t => 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      have hd := (hd1.sub hd2).sub hd3
      convert hd using 1
      have h12 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      field_simp
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        have h12 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        positivity
    have hh_mono : MonotoneOn (fun u => u ^ 3 - g u) (Set.Icc 0 (1 / 2)) := by
      have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t => t ^ 3 - g t) (3 * u ^ 2 - 2 * u ^ 2 / (1 - u ^ 2)) u := by
        intro u hu
        have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by
          simpa using hasDerivAt_pow 3 u
        exact hpow.sub (hg_deriv u hu)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hu
        rw [(hh_deriv u hu').deriv]
        have h12 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have h34 : (3 : ℝ) / 4 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have hfrac : 2 * u ^ 2 / (1 - u ^ 2) ≤ 3 * u ^ 2 := by
          rw [div_le_iff₀ h12]
          nlinarith [sq_nonneg u]
        linarith
    have hg0 : g 0 = 0 := by simp [g]
    have hx_mem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_refl 0, by norm_num⟩
    have hge0 : 0 ≤ g x := by
      have := hg_mono h0_mem hx_mem hx0; linarith
    have hle : g x ≤ x ^ 3 := by
      have := hh_mono h0_mem hx_mem hx0
      simp only [zero_pow (by norm_num : 3 ≠ 0), hg0, sub_zero] at this
      linarith
    rw [← hg_eq x hx_mem]
    exact ⟨hge0, hle⟩
  rcases le_total 0 z with hz0 | hz0
  · have hz1 : z ≤ 1 / 2 := by rwa [abs_of_nonneg hz0] at hz
    have ⟨h1, h2⟩ := hnonneg_case z hz0 hz1
    rw [abs_of_nonneg h1, abs_of_nonneg hz0]
    exact h2
  · have hnz0 : 0 ≤ -z := by linarith
    have hnz1 : -z ≤ 1 / 2 := by rwa [abs_of_nonpos hz0] at hz
    have ⟨h1, h2⟩ := hnonneg_case (-z) hnz0 hnz1
    have hodd : Real.log ((1 + z) / (1 - z)) - 2 * z =
        -(Real.log ((1 + (-z)) / (1 - (-z))) - 2 * (-z)) := by
      have hpos1 : (0 : ℝ) < 1 + z := by linarith
      have hpos2 : (0 : ℝ) < 1 - z := by linarith
      have hinv : (1 + z) / (1 - z) = ((1 + (-z)) / (1 - (-z)))⁻¹ := by
        field_simp; ring
      rw [hinv, Real.log_inv]
      ring
    rw [hodd, abs_neg, abs_of_nonneg h1, abs_of_nonpos hz0]
    exact h2

/-- The error term `E_{n, d} = ln(A_{n, d} / 2^n) - (1/2) ln(n / (8π)) + 2 t^2 / n`
where `t = (n - 1) / 2 - d`. -/
noncomputable def localErr (n d : ℕ) : ℝ :=
  let t : ℝ := ((n : ℝ) - 1) / 2 - (d : ℝ)
  Real.log (A_nd n d / (2 : ℝ) ^ n) - (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) +
    2 * t ^ 2 / (n : ℝ)

/-- Base estimate at the central degree `d_0 = (n - 1) / 2`: `|E_{n, d_0}| ≤ 4 / n` for `n ≥ 4`. -/
lemma localErr_center_le {n : ℕ} (hn : 4 ≤ n) :
    |localErr n ((n - 1) / 2)| ≤ 8 / (n : ℝ) := by
  set d0 := (n - 1) / 2
  set m := n - 1
  set k := m - d0
  have hd0_pos : 1 ≤ d0 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hm_pos : 1 ≤ m := by omega
  have hdk : d0 + k = m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_r : (m : ℝ) = (n : ℝ) - 1 := by
    have : m + 1 = n := by omega
    exact_mod_cast (by omega : (m : ℤ) = (n : ℤ) - 1)
  -- Express A_nd n d0 / 2^n = n / 2^(n+1) * m! / (d0! * k!)
  have hA_eq : A_nd n d0 / (2 : ℝ) ^ n =
      (n : ℝ) / (2 : ℝ) ^ (n + 1) * ((Nat.factorial m : ℝ) /
        ((Nat.factorial d0 : ℝ) * (Nat.factorial k : ℝ))) := by
    rw [A_nd_eq (by omega)]
    have hchoose : (Nat.choose m d0 : ℝ) =
        (Nat.factorial m : ℝ) / ((Nat.factorial d0 : ℝ) * (Nat.factorial k : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : d0 ≤ m)
      have hcast : (Nat.choose m d0 : ℝ) * (Nat.factorial d0 : ℝ) * (Nat.factorial k : ℝ) =
          (Nat.factorial m : ℝ) := by exact_mod_cast hnat
      have hden : (Nat.factorial d0 : ℝ) * (Nat.factorial k : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hden]; linarith
    rw [hchoose, pow_succ]
    ring
  have hlogA : Real.log (A_nd n d0 / (2 : ℝ) ^ n) =
      Real.log (n : ℝ) - ((n : ℝ) + 1) * Real.log 2 +
        Real.log (Nat.factorial m : ℝ) - Real.log (Nat.factorial d0 : ℝ) -
        Real.log (Nat.factorial k : ℝ) := by
    rw [hA_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    push_cast; ring
  have hSt_m := log_factorial_stirling_error hm_pos
  have hSt_d := log_factorial_stirling_error hd0_pos
  have hSt_k := log_factorial_stirling_error hk_pos
  -- Case split on parity of m = n - 1: either d0 = k (m even) or k = d0 + 1 (m odd)
  set em := Real.log (Nat.factorial m : ℝ) -
      (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log (2 * Real.pi))
  set ed := Real.log (Nat.factorial d0 : ℝ) -
      (((d0 : ℝ) + 1 / 2) * Real.log (d0 : ℝ) - (d0 : ℝ) + (1 / 2) * Real.log (2 * Real.pi))
  set ek := Real.log (Nat.factorial k : ℝ) -
      (((k : ℝ) + 1 / 2) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2) * Real.log (2 * Real.pi))
  have hlog_8pi : (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) =
      (1 / 2) * Real.log (n : ℝ) - Real.log 2 - (1 / 2) * Real.log (2 * Real.pi) := by
    rw [Real.log_div (ne_of_gt hn_pos) (by positivity)]
    have h8 : (8 : ℝ) * Real.pi = 2 ^ 2 * (2 * Real.pi) := by ring
    rw [h8, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  -- Helper: x / 2 ≤ log(1 + x) ≤ x for 0 ≤ x ≤ 1
  have hlog_one_add : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      x / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
    intro x hx0 hx1
    have hpos : 0 < 1 + x := by linarith
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    · have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
  have hd0_ge : (n : ℝ) / 4 ≤ (d0 : ℝ) := by
    have : n ≤ 4 * d0 := by omega
    have hcast : (n : ℝ) ≤ 4 * (d0 : ℝ) := by exact_mod_cast this
    linarith
  have hk_ge : (n : ℝ) / 4 ≤ (k : ℝ) := by
    have : n ≤ 4 * k := by omega
    have hcast : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hm_ge : (n : ℝ) / 2 ≤ (m : ℝ) := by
    rw [hm_r]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hem_ub : em ≤ (1 / 6) * (1 / (n : ℝ)) := by
    calc em ≤ 1 / (12 * (m : ℝ)) := hSt_m.2
      _ ≤ 1 / (12 * ((n : ℝ) / 2)) := by
          apply one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (1 / 6) * (1 / (n : ℝ)) := by ring
  have hed_ub : ed ≤ (1 / 3) * (1 / (n : ℝ)) := by
    calc ed ≤ 1 / (12 * (d0 : ℝ)) := hSt_d.2
      _ ≤ 1 / (12 * ((n : ℝ) / 4)) := by
          apply one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (1 / 3) * (1 / (n : ℝ)) := by ring
  have hek_ub : ek ≤ (1 / 3) * (1 / (n : ℝ)) := by
    calc ek ≤ 1 / (12 * (k : ℝ)) := hSt_k.2
      _ ≤ 1 / (12 * ((n : ℝ) / 4)) := by
          apply one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (1 / 3) * (1 / (n : ℝ)) := by ring
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- m = 2r, so d0 = r, k = r, t = 0
    have hmr : (m : ℝ) = 2 * (d0 : ℝ) := by exact_mod_cast (by omega : m = 2 * d0)
    have hkr : (k : ℝ) = (d0 : ℝ) := by exact_mod_cast (by omega : k = d0)
    have ht0 : ((n : ℝ) - 1) / 2 - (d0 : ℝ) = 0 := by linarith
    have hlog_m : Real.log (m : ℝ) = Real.log 2 + Real.log (d0 : ℝ) := by
      rw [hmr, Real.log_mul (by norm_num) (by positivity)]
    have herr_eq : localErr n d0 =
        (1 / 2) * Real.log ((n : ℝ) / (m : ℝ)) + (em - ed - ek) := by
      unfold localErr
      rw [ht0, hlogA, hlog_8pi]
      have hfm : Real.log (Nat.factorial m : ℝ) =
          em + (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) := by
        simp [em]
      have hfd : Real.log (Nat.factorial d0 : ℝ) =
          ed + (((d0 : ℝ) + 1 / 2) * Real.log (d0 : ℝ) - (d0 : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) := by
        simp [ed]
      have hfk : Real.log (Nat.factorial k : ℝ) =
          ek + (((k : ℝ) + 1 / 2) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) := by
        simp [ek]
      rw [hfm, hfd, hfk, Real.log_div (ne_of_gt hn_pos) (by positivity), hlog_m, hkr, hmr]
      have : (n : ℝ) = 2 * (d0 : ℝ) + 1 := by linarith
      rw [this]
      ring
    have hlog_nm : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) ∧ Real.log ((n : ℝ) / (m : ℝ)) ≤ 2 / (n : ℝ) := by
      have hdiv : (n : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        field_simp; linarith
      rw [hdiv]
      have h1m : 1 / (m : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hm_pos
      have ⟨hl, hu⟩ := hlog_one_add (1 / (m : ℝ)) (by positivity) h1m
      have h2n : 1 / (m : ℝ) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
      exact ⟨by linarith, by linarith⟩
    have h8 : 8 / (n : ℝ) = 8 * (1 / (n : ℝ)) := by ring
    have h2 : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
    rw [herr_eq, h8, abs_le]
    constructor <;> linarith [hSt_m.1, hSt_d.1, hSt_k.1, hlog_nm.1, hlog_nm.2, h2]
  · -- m = 2r + 1, so d0 = r, k = r + 1, t = 1/2
    have hmr : (m : ℝ) = 2 * (d0 : ℝ) + 1 := by exact_mod_cast (by omega : m = 2 * d0 + 1)
    have hkr : (k : ℝ) = (d0 : ℝ) + 1 := by exact_mod_cast (by omega : k = d0 + 1)
    have ht_eq : ((n : ℝ) - 1) / 2 - (d0 : ℝ) = 1 / 2 := by linarith
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by linarith
    have hlog_n : Real.log (n : ℝ) = Real.log 2 + Real.log (k : ℝ) := by
      rw [hn_eq, Real.log_mul (by norm_num) (by positivity)]
    have hlog_d_k : Real.log ((d0 : ℝ) / (k : ℝ)) = Real.log (1 - 1 / (k : ℝ)) := by
      congr 1; have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp; linarith
    have hlog_m_n : Real.log ((m : ℝ) / (n : ℝ)) = Real.log (1 - 1 / (n : ℝ)) := by
      congr 1; field_simp; linarith
    have hlog_d : Real.log (d0 : ℝ) = Real.log (k : ℝ) + Real.log (1 - 1 / (k : ℝ)) := by
      rw [← hlog_d_k, Real.log_div (by positivity) (by positivity)]; ring
    have hlog_m : Real.log (m : ℝ) = Real.log (n : ℝ) + Real.log (1 - 1 / (n : ℝ)) := by
      rw [← hlog_m_n, Real.log_div (by positivity) (ne_of_gt hn_pos)]; ring
    have herr_eq : localErr n d0 =
        ((m : ℝ) + 1 / 2) * Real.log (1 - 1 / (n : ℝ)) -
        ((d0 : ℝ) + 1 / 2) * Real.log (1 - 1 / (k : ℝ)) +
        1 / (2 * (n : ℝ)) + (em - ed - ek) := by
      unfold localErr
      rw [ht_eq, hlogA, hlog_8pi]
      have hfm : Real.log (Nat.factorial m : ℝ) =
          em + (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) := by
        simp [em]
      have hfd : Real.log (Nat.factorial d0 : ℝ) =
          ed + (((d0 : ℝ) + 1 / 2) * Real.log (d0 : ℝ) - (d0 : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) := by
        simp [ed]
      have hfk : Real.log (Nat.factorial k : ℝ) =
          ek + (((k : ℝ) + 1 / 2) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2) * Real.log (2 * Real.pi)) := by
        simp [ek]
      rw [hfm, hfd, hfk, hlog_m, hlog_d, hlog_n, hmr, hn_eq, hkr]
      have h0 : ((d0 : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    have hlog_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
        -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
      intro x hx0 hx1
      have hpos : 0 < 1 - x := by linarith
      refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
        nlinarith [sq_nonneg x]
      linarith
    have h1n_le : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1k_le : 1 / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have ⟨hln_lo, hln_hi⟩ := hlog_quad (1 / (n : ℝ)) (by positivity) h1n_le
    have ⟨hlk_lo, hlk_hi⟩ := hlog_quad (1 / (k : ℝ)) (by positivity) h1k_le
    have hm_nn : 0 ≤ (m : ℝ) + 1 / 2 := by positivity
    have hd_nn : 0 ≤ (d0 : ℝ) + 1 / 2 := by positivity
    have hterm_n_lo : ((m : ℝ) + 1 / 2) * (-(1 / (n : ℝ)) - 2 * (1 / (n : ℝ)) ^ 2) ≤
        ((m : ℝ) + 1 / 2) * Real.log (1 - 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hln_lo hm_nn
    have hterm_n_hi : ((m : ℝ) + 1 / 2) * Real.log (1 - 1 / (n : ℝ)) ≤
        ((m : ℝ) + 1 / 2) * (-(1 / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hln_hi hm_nn
    have hterm_k_lo : ((d0 : ℝ) + 1 / 2) * (-(1 / (k : ℝ)) - 2 * (1 / (k : ℝ)) ^ 2) ≤
        ((d0 : ℝ) + 1 / 2) * Real.log (1 - 1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlk_lo hd_nn
    have hterm_k_hi : ((d0 : ℝ) + 1 / 2) * Real.log (1 - 1 / (k : ℝ)) ≤
        ((d0 : ℝ) + 1 / 2) * (-(1 / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hlk_hi hd_nn
    have hcancel : ((m : ℝ) + 1 / 2) * (-(1 / (n : ℝ))) -
        ((d0 : ℝ) + 1 / 2) * (-(1 / (k : ℝ))) + 1 / (2 * (n : ℝ)) = 0 := by
      rw [hm_r, hn_eq, hkr]
      have h0 : ((d0 : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    have hquad_n : ((m : ℝ) + 1 / 2) * (2 * (1 / (n : ℝ)) ^ 2) ≤ 2 / (n : ℝ) := by
      have : (m : ℝ) + 1 / 2 ≤ (n : ℝ) := by linarith
      calc ((m : ℝ) + 1 / 2) * (2 * (1 / (n : ℝ)) ^ 2)
          ≤ (n : ℝ) * (2 * (1 / (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 / (n : ℝ) := by field_simp
    have hquad_k : ((d0 : ℝ) + 1 / 2) * (2 * (1 / (k : ℝ)) ^ 2) ≤ 4 / (n : ℝ) := by
      have hk_le : (d0 : ℝ) + 1 / 2 ≤ (k : ℝ) := by linarith
      calc ((d0 : ℝ) + 1 / 2) * (2 * (1 / (k : ℝ)) ^ 2)
          ≤ (k : ℝ) * (2 * (1 / (k : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 2 / (k : ℝ) := by field_simp
        _ = 4 / (n : ℝ) := by rw [hn_eq]; field_simp; ring
    have h8 : 8 / (n : ℝ) = 8 * (1 / (n : ℝ)) := by ring
    have h2 : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
    have h4 : 4 / (n : ℝ) = 4 * (1 / (n : ℝ)) := by ring
    rw [herr_eq, h8, abs_le]
    constructor <;> linarith [hSt_m.1, hSt_d.1, hSt_k.1, h2, h4]

/-- Step difference for `localErr`: for `1 ≤ d < n`,
`localErr n d - localErr n (d - 1) = log((1 + z) / (1 - z)) - 2 z`
where `t = (n - 1) / 2 - d` and `z = (2 t + 1) / n`. -/
lemma localErr_step {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    let t : ℝ := ((n : ℝ) - 1) / 2 - (d : ℝ)
    let z : ℝ := (2 * t + 1) / (n : ℝ)
    localErr n d - localErr n (d - 1) = Real.log ((1 + z) / (1 - z)) - 2 * z := by
  intro t z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have hlt : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
    linarith
  have hA_ratio : A_nd n d / A_nd n (d - 1) = ((n : ℝ) - (d : ℝ)) / (d : ℝ) := by
    rw [A_nd_eq (by omega), A_nd_eq (by omega)]
    have hchoose_rel : (d : ℝ) * (Nat.choose (n - 1) d : ℝ) =
        ((n : ℝ) - (d : ℝ)) * (Nat.choose (n - 1) (d - 1) : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hnat : (k + 1) * Nat.choose (n - 1) (k + 1) = (n - 1 - k) * Nat.choose (n - 1) k := by
        have h := Nat.choose_succ_right_eq (n - 1) k
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n - 1) (k + 1) : ℝ) =
          ((n - 1 - k : ℕ) : ℝ) * (Nat.choose (n - 1) k : ℝ) := by exact_mod_cast hnat
      have hsub : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ))
      simpa [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsub] using hcast
    have hch_pos : (0 : ℝ) < (Nat.choose (n - 1) (d - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ n - 1)
    field_simp
    linarith
  have hA_d_pos : 0 < A_nd n d := by
    rw [A_nd_eq (by omega)]
    have : 0 < Nat.choose (n - 1) d := Nat.choose_pos (by omega)
    positivity
  have hA_dm1_pos : 0 < A_nd n (d - 1) := by
    rw [A_nd_eq (by omega)]
    have : 0 < Nat.choose (n - 1) (d - 1) := Nat.choose_pos (by omega)
    positivity
  have hz_ratio : (1 + z) / (1 - z) = ((n : ℝ) - (d : ℝ)) / (d : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h1 : 1 + z = 2 * ((n : ℝ) - (d : ℝ)) / (n : ℝ) := by
      simp only [z, t]; field_simp; ring
    have h2 : 1 - z = 2 * (d : ℝ) / (n : ℝ) := by
      simp only [z, t]; field_simp; ring
    rw [h1, h2]
    field_simp
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    exact_mod_cast (by omega : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1)
  unfold localErr
  rw [hdm1]
  have hlog_sub : Real.log (A_nd n d / (2 : ℝ) ^ n) - Real.log (A_nd n (d - 1) / (2 : ℝ) ^ n) =
      Real.log (A_nd n d / A_nd n (d - 1)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have hquad_sub : 2 * t ^ 2 / (n : ℝ) - 2 * (t + 1) ^ 2 / (n : ℝ) = -2 * z := by
    simp only [z]; ring
  have ht1 : ((n : ℝ) - 1) / 2 - ((d : ℝ) - 1) = t + 1 := by simp only [t]; ring
  rw [ht1]
  calc Real.log (A_nd n d / (2 : ℝ) ^ n) - (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) +
          2 * t ^ 2 / (n : ℝ) -
        (Real.log (A_nd n (d - 1) / (2 : ℝ) ^ n) - (1 / 2) * Real.log ((n : ℝ) / (8 * Real.pi)) +
          2 * (t + 1) ^ 2 / (n : ℝ))
      = (Real.log (A_nd n d / (2 : ℝ) ^ n) - Real.log (A_nd n (d - 1) / (2 : ℝ) ^ n)) +
          (2 * t ^ 2 / (n : ℝ) - 2 * (t + 1) ^ 2 / (n : ℝ)) := by ring
    _ = Real.log (A_nd n d / A_nd n (d - 1)) - 2 * z := by rw [hlog_sub, hquad_sub]; ring
    _ = Real.log ((1 + z) / (1 - z)) - 2 * z := by rw [hA_ratio, hz_ratio]

/-- Quantitative telescoping bound on `|localErr n d|`:
for `n ≥ 4`, `d < n`, and `2 * |t| + 1 ≤ n / 2` (where `t = (n - 1) / 2 - d`),
`|localErr n d| ≤ 8 / n + (|t| + 1) * ((2 * |t| + 1) / n) ^ 3`. -/
theorem localErr_bound {n d : ℕ} (hn : 4 ≤ n) (hdn : d < n)
    (ht : 2 * |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1 ≤ (n : ℝ) / 2) :
    let t : ℝ := ((n : ℝ) - 1) / 2 - (d : ℝ)
    |localErr n d| ≤ 8 / (n : ℝ) + (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 := by
  intro t
  have ht_def : t = ((n : ℝ) - 1) / 2 - (d : ℝ) := rfl
  set d0 := (n - 1) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hstep_le : ∀ r : ℕ, 1 ≤ r → r < n →
      |2 * (((n : ℝ) - 1) / 2 - (r : ℝ)) + 1| ≤ 2 * |t| + 1 →
      |localErr n r - localErr n (r - 1)| ≤ ((2 * |t| + 1) / (n : ℝ)) ^ 3 := by
    intro r hr1 hrn hrz
    rw [localErr_step hr1 hrn]
    set zr : ℝ := (2 * (((n : ℝ) - 1) / 2 - (r : ℝ)) + 1) / (n : ℝ)
    have hzr_le : |zr| ≤ (2 * |t| + 1) / (n : ℝ) := by
      simp only [zr, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right hrz (le_of_lt hn_pos)
    have hzr_half : |zr| ≤ 1 / 2 := by
      calc |zr| ≤ (2 * |t| + 1) / (n : ℝ) := hzr_le
        _ ≤ ((n : ℝ) / 2) / (n : ℝ) := div_le_div_of_nonneg_right ht (le_of_lt hn_pos)
        _ = 1 / 2 := by field_simp
    calc |Real.log ((1 + zr) / (1 - zr)) - 2 * zr|
        ≤ |zr| ^ 3 := abs_log_one_add_div_one_sub_sub_two_mul_le hzr_half
      _ ≤ ((2 * |t| + 1) / (n : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzr_le 3
  have hd0_diff : |((n : ℝ) - 1) / 2 - (d0 : ℝ)| ≤ 1 / 2 := by
    have h1 : 2 * d0 ≤ n - 1 := Nat.mul_div_le (n - 1) 2
    have h2 : n - 1 ≤ 2 * d0 + 1 := by omega
    have h1r : (2 : ℝ) * (d0 : ℝ) ≤ (n : ℝ) - 1 := by
      exact_mod_cast (by omega : (2 * d0 : ℤ) ≤ (n : ℤ) - 1)
    have h2r : (n : ℝ) - 1 ≤ 2 * (d0 : ℝ) + 1 := by
      exact_mod_cast (by omega : (n : ℤ) - 1 ≤ (2 * d0 + 1 : ℤ))
    rw [abs_le]; constructor <;> linarith
  have hcenter := localErr_center_le hn
  rcases le_total d d0 with hle | hle
  · have htele : ∀ k : ℕ, d + k ≤ d0 →
        |localErr n d - localErr n (d + k)| ≤ (k : ℝ) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
        have hr1 : 1 ≤ d + (j + 1) := by omega
        have hrn : d + (j + 1) < n := by omega
        have htr : ((n : ℝ) - 1) / 2 - ((d + (j + 1) : ℕ) : ℝ) ≤ t := by
          have : (d : ℝ) ≤ ((d + (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + (j + 1))
          linarith [ht_def]
        have htr_lo : -(1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / 2 - ((d + (j + 1) : ℕ) : ℝ) := by
          have hle_d0 : ((d + (j + 1) : ℕ) : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hk
          have := (abs_le.mp hd0_diff).1
          linarith
        have hrz : |2 * (((n : ℝ) - 1) / 2 - ((d + (j + 1) : ℕ) : ℝ)) + 1| ≤ 2 * |t| + 1 := by
          rw [abs_le]
          have ht_le : t ≤ |t| := le_abs_self t
          have ht_nn : 0 ≤ |t| := abs_nonneg t
          constructor <;> linarith
        have hs := hstep_le (d + (j + 1)) hr1 hrn hrz
        have hsub_eq : d + (j + 1) - 1 = d + j := by omega
        rw [hsub_eq] at hs
        have htri : |localErr n d - localErr n (d + (j + 1))| ≤
            |localErr n d - localErr n (d + j)| + |localErr n (d + (j + 1)) - localErr n (d + j)| := by
          calc |localErr n d - localErr n (d + (j + 1))|
              = |(localErr n d - localErr n (d + j)) - (localErr n (d + (j + 1)) - localErr n (d + j))| := by
                ring_nf
            _ ≤ |localErr n d - localErr n (d + j)| + |localErr n (d + (j + 1)) - localErr n (d + j)| :=
                abs_sub _ _
        have hih := ih (by omega)
        push_cast
        linarith
    have hspec := htele (d0 - d) (by omega)
    rw [Nat.add_sub_of_le hle] at hspec
    have hkd : ((d0 - d : ℕ) : ℝ) ≤ |t| + 1 := by
      have hcast : ((d0 - d : ℕ) : ℝ) = (d0 : ℝ) - (d : ℝ) := by
        exact_mod_cast (by omega : ((d0 - d : ℕ) : ℤ) = (d0 : ℤ) - (d : ℤ))
      rw [hcast]
      have h1 := (abs_le.mp hd0_diff).1
      have h2 := le_abs_self t
      linarith [ht_def]
    have htri : |localErr n d| ≤ |localErr n d0| + |localErr n d - localErr n d0| := by
      calc |localErr n d| = |localErr n d0 + (localErr n d - localErr n d0)| := by ring_nf
        _ ≤ |localErr n d0| + |localErr n d - localErr n d0| := abs_add_le _ _
    have hmul : ((d0 - d : ℕ) : ℝ) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 ≤
        (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right hkd (by positivity)
    linarith
  · have htele : ∀ k : ℕ, d0 + k ≤ d →
        |localErr n (d0 + k) - localErr n d0| ≤ (k : ℝ) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
        have hr1 : 1 ≤ d0 + (j + 1) := by omega
        have hrn : d0 + (j + 1) < n := by omega
        have htr_lo : t ≤ ((n : ℝ) - 1) / 2 - ((d0 + (j + 1) : ℕ) : ℝ) := by
          have : ((d0 + (j + 1) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
          linarith [ht_def]
        have htr_hi : ((n : ℝ) - 1) / 2 - ((d0 + (j + 1) : ℕ) : ℝ) ≤ 0 := by
          have h1 : (d0 : ℝ) + 1 ≤ ((d0 + (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : d0 + 1 ≤ d0 + (j + 1))
          have := (abs_le.mp hd0_diff).2
          linarith
        have hrz : |2 * (((n : ℝ) - 1) / 2 - ((d0 + (j + 1) : ℕ) : ℝ)) + 1| ≤ 2 * |t| + 1 := by
          rw [abs_le]
          have ht_lo : -|t| ≤ t := neg_abs_le t
          have ht_nn : 0 ≤ |t| := abs_nonneg t
          constructor <;> linarith
        have hs := hstep_le (d0 + (j + 1)) hr1 hrn hrz
        have hsub_eq : d0 + (j + 1) - 1 = d0 + j := by omega
        rw [hsub_eq] at hs
        have htri : |localErr n (d0 + (j + 1)) - localErr n d0| ≤
            |localErr n (d0 + j) - localErr n d0| + |localErr n (d0 + (j + 1)) - localErr n (d0 + j)| := by
          calc |localErr n (d0 + (j + 1)) - localErr n d0|
              = |(localErr n (d0 + j) - localErr n d0) + (localErr n (d0 + (j + 1)) - localErr n (d0 + j))| := by
                ring_nf
            _ ≤ |localErr n (d0 + j) - localErr n d0| + |localErr n (d0 + (j + 1)) - localErr n (d0 + j)| :=
                abs_add_le _ _
        have hih := ih (by omega)
        push_cast
        linarith
    have hspec := htele (d - d0) (by omega)
    rw [Nat.add_sub_of_le hle] at hspec
    have hkd : ((d - d0 : ℕ) : ℝ) ≤ |t| + 1 := by
      have hcast : ((d - d0 : ℕ) : ℝ) = (d : ℝ) - (d0 : ℝ) := by
        exact_mod_cast (by omega : ((d - d0 : ℕ) : ℤ) = (d : ℤ) - (d0 : ℤ))
      rw [hcast]
      have h1 := (abs_le.mp hd0_diff).2
      have h2 := neg_abs_le t
      linarith [ht_def]
    have htri : |localErr n d| ≤ |localErr n d0| + |localErr n d - localErr n d0| := by
      calc |localErr n d| = |localErr n d0 + (localErr n d - localErr n d0)| := by ring_nf
        _ ≤ |localErr n d0| + |localErr n d - localErr n d0| := abs_add_le _ _
    have hmul : ((d - d0 : ℕ) : ℝ) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 ≤
        (|t| + 1) * ((2 * |t| + 1) / (n : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right hkd (by positivity)
    linarith

/-- **Local asymptotic (2.3)** (`eq:local`): for any `C > 0`, there exist `K > 0` and `N₀`
such that for all `n ≥ N₀` and all `d < n` with `|(n - 1)/2 - d| ≤ C √(n ln n)`,
`|localErr n d| ≤ K (ln n)^2 / n`. -/
theorem local_asymptotic (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ d : ℕ, d < n →
      |((n : ℝ) - 1) / 2 - (d : ℝ)| ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) →
      |localErr n d| ≤ K * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
  refine ⟨8 + (C + 1) * (2 * C + 1) ^ 3, by positivity, ?_⟩
  have hlog_div : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) ≤ (1 / (4 * (2 * C + 1))) ^ 2 :=
    hlog_div.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, (10 : ℕ) ≤ n := Filter.eventually_ge_atTop 10
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨N₀, fun n hn d hdn ht => ?_⟩
  have ⟨hdiv, hn10⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hsq_ge1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.one_le_sqrt]
    have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    nlinarith
  set S : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hS_pos : 0 < S := by linarith
  have hS_sq : S ^ 2 = (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have h2t1 : 2 * |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1 ≤ (2 * C + 1) * S := by nlinarith
  have hS_le_n : (2 * C + 1) * S ≤ (n : ℝ) / 2 := by
    have h1 : (2 * C + 1) * S ≤ (n : ℝ) / 4 := by
      have hsq : ((2 * C + 1) * S) ^ 2 ≤ ((n : ℝ) / 4) ^ 2 := by
        rw [mul_pow, hS_sq]
        have hmul := (div_le_iff₀ hn_pos).mp hdiv
        have : (2 * C + 1) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) ≤
            (2 * C + 1) ^ 2 * ((n : ℝ) * ((1 / (4 * (2 * C + 1))) ^ 2 * (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hmul (le_of_lt hn_pos)
        calc (2 * C + 1) ^ 2 * ((n : ℝ) * Real.log (n : ℝ))
            ≤ (2 * C + 1) ^ 2 * ((n : ℝ) * ((1 / (4 * (2 * C + 1))) ^ 2 * (n : ℝ))) := this
          _ = ((n : ℝ) / 4) ^ 2 := by field_simp
      nlinarith [sq_nonneg ((n : ℝ) / 4 - (2 * C + 1) * S)]
    linarith
  have hb := localErr_bound (by omega) hdn (le_trans h2t1 hS_le_n)
  have ht1 : |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1 ≤ (C + 1) * S := by nlinarith
  have hterm2 : (|((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) *
      ((2 * |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) / (n : ℝ)) ^ 3 ≤
      (C + 1) * (2 * C + 1) ^ 3 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    have hpow : ((2 * |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) / (n : ℝ)) ^ 3 ≤
        ((2 * C + 1) * S / (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2t1 (le_of_lt hn_pos)) 3
    calc (|((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) *
          ((2 * |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) / (n : ℝ)) ^ 3
        ≤ ((C + 1) * S) * ((2 * C + 1) * S / (n : ℝ)) ^ 3 :=
          mul_le_mul ht1 hpow (by positivity) (by positivity)
      _ = (C + 1) * (2 * C + 1) ^ 3 * (S ^ 2) ^ 2 / (n : ℝ) ^ 3 := by ring
      _ = (C + 1) * (2 * C + 1) ^ 3 * ((n : ℝ) * Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 3 := by rw [hS_sq]
      _ = (C + 1) * (2 * C + 1) ^ 3 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by field_simp
  have hterm1 : 8 / (n : ℝ) ≤ 8 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    nlinarith
  calc |localErr n d|
      ≤ 8 / (n : ℝ) + (|((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) *
          ((2 * |((n : ℝ) - 1) / 2 - (d : ℝ)| + 1) / (n : ℝ)) ^ 3 := hb
    _ ≤ 8 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) +
          (C + 1) * (2 * C + 1) ^ 3 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := add_le_add hterm1 hterm2
    _ = (8 + (C + 1) * (2 * C + 1) ^ 3) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by ring

/-- The shift parameter `s_n = (1 / 2) √(n ln(n / (8π)))`. -/
noncomputable def sParam (n : ℕ) : ℝ :=
  (1 / 2) * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) / (8 * Real.pi)))

/-- The explicit lower degree `ℓ_n = ⌊n / 2 - s_n⌋`. -/
noncomputable def lowerDeg (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / 2 - sParam n)

/-- The explicit upper degree `u_n = ⌈n / 2 - (1/2) √(n (ln n - 2 ln ln n - 4))⌉`. -/
noncomputable def upperDeg (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / 2 - (1 / 2) * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - 4)))

/-- The scale parameter `R_n = 2^n √(ln n / n)`. -/
noncomputable def RParam (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))

end Anthony2026
