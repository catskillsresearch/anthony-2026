module

public import Anthony2026.BiasedHypercontractivity

@[expose] public section

/-!
# Symmetry Amplification and Isolation of the Bourgain–Kalai Shell-Decay Leaf

This module pushes the reduction of Anthony's Lemma 3 (`arXiv:2610.15057v2`) as far as
elementary `p`-biased `(2, 4)` hypercontractivity, Russo–Margulis, Markov truncation, and
`GL(n, 𝔽₂) ≀ S_r` orbit double-counting can reach unconditionally:

1. **`Γ`-invariance of `u`-biased Fourier coefficients** (`biasedFourier_image_eq`) and
   **orbit double-counting for truncated generalized influences** (`orbit_generalized_influence_le`):
   for any `Γ`-invariant event `P`, any subset `S` of size `s ≥ 1`, and any cutoff `D`,
   `∑_{T ⊇ S, |T| ≤ D} f̂(T)^2 ≤ (D.choose s / |Orb_Γ(S)|) * μ(1 - μ)`.
2. **Exponentially small generalized influences for `copyGroup n r = GL(n, 𝔽₂) ≀ S_r`**
   (`copyGroup_generalized_influence_le_exp`): at `s = ⌊√n⌋` and `D = ⌊c n ln n⌋`,
   `copyGroup_orbitCard_ge` yields `∑_{T ⊇ S, |T| ≤ D} f̂(T)^2 ≤ exp(-(1/5) n ln n) * μ(1 - μ)`.
3. **Unconditional low-degree Fourier suppression** (`low_degree_fourier_mass_le_quarter_var`)
   from `biased_hypercontractive_two_four`: whenever `deriv μ_u(P) < c n ln n μ(1 - μ)`,
   `∑_{1 ≤ |T| ≤ n/16} f̂(T)^2 ≤ (1/4) μ(1 - μ)` for all sufficiently large `n`.
4. **Unconditional degree-shell concentration** (`shell_fourier_mass_ge_half_var`):
   combining low-degree suppression with Markov's inequality on `|T| > c n ln n` shows
   `(1/2) μ(1 - μ) ≤ ∑_{n/16 < |T| ≤ ⌊c n ln n⌋} f̂(T)^2`.
5. **Group-free, monotonicity-free, derivative-free leaf** (`LowDegreeShellDecayHypothesis`):
   strips all group theory, monotonicity, Russo–Margulis, and degree `≤ n/16` / `> c n ln n`
   truncation out of `WreathBourgainKalaiHypothesis`, isolating the exact pure Boolean
   harmonic-analysis core of Bourgain–Kalai (1997, Theorem 2) and proving
   `wreathBourgainKalai_of_lowDegreeShellDecay`, `upperHalfCeil_of_lowDegreeShellDecay`,
   `cor_gap_of_lowDegreeShellDecay`, and `lowDegreeShellDecay_hypotheses_nonvacuous`.
-/

open Filter Topology BigOperators

namespace Anthony2026

/-! ## Section 1: Orbit Double-Counting for Truncated Generalized Influences -/

/-- If `P` is `Γ`-invariant, then `biasedFourier Λ u (1_P)` is constant on `Γ`-orbits. -/
lemma biasedFourier_image_eq {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (P : Finset Λ → Prop)
    (hinv : ∀ g ∈ Γ, ∀ U : Finset Λ, P (U.image g) ↔ P U)
    (u : ℝ) (g : Equiv.Perm Λ) (hg : g ∈ Γ) (T : Finset Λ) :
    let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
    biasedFourier Λ u ind (T.image g) = biasedFourier Λ u ind T := by
  classical
  intro ind
  unfold biasedFourier
  conv_lhs => rw [biasedExpect_congr_equiv g]
  unfold biasedExpect
  refine Finset.sum_congr rfl fun U _ => ?_
  dsimp only
  have hmap : U.map g.toEmbedding = U.image g := Finset.map_eq_image g.toEmbedding U
  have hP : ind (U.image g) = ind U := by
    simp only [ind]; by_cases h : P U <;> simp [h, hinv g hg U]
  have hchar : biasedChar u (T.image g) (U.image g) = biasedChar u T U := by
    unfold biasedChar
    rw [Finset.prod_image (fun x _ y _ h => g.injective h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmem : (g i ∈ U.image g) ↔ (i ∈ U) := by
      simp [Finset.mem_image, g.injective.eq_iff]
    simp only [hmem]
  rw [hmap, hP, hchar]

/-- **Orbit double-counting bound for truncated generalized influences**:
    For any `Γ`-invariant event `P`, `u ∈ (0, 1)`, subset `S` of size `s ≥ 1`, and cutoff `D`,
    `∑_{T ⊇ S, |T| ≤ D} f̂(T)^2 ≤ (D.choose s / orbitCard Γ S) * μ(1 - μ)`. -/
theorem orbit_generalized_influence_le {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (P : Finset Λ → Prop)
    (hinv : ∀ g ∈ Γ, ∀ U : Finset Λ, P (U.image g) ↔ P U)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (S : Finset Λ) (hS : 1 ≤ S.card) (D : ℕ) :
    let μ := finErasureProb Λ P u
    let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
    (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S ⊆ T ∧ T.card ≤ D),
      (biasedFourier Λ u ind T) ^ 2) ≤
      ((D.choose S.card : ℝ) / (orbitCard Γ S : ℝ)) * (μ * (1 - μ)) := by
  classical
  intro μ ind
  have hE1 : biasedExpect Λ u ind = μ := by
    simp only [μ, finErasureProb]
    unfold biasedExpect biasedWeight ind
    simp only [mul_ite, mul_one, mul_zero]
    convert (Finset.sum_filter ..).symm
  have hE2 : biasedExpect Λ u (fun U => (ind U) ^ 2) = μ := by
    rw [← hE1]; unfold biasedExpect
    refine Finset.sum_congr rfl fun U _ => by simp only [ind]; split_ifs <;> ring
  have hf_empty : biasedFourier Λ u ind ∅ = μ := by
    unfold biasedFourier biasedChar; simpa using hE1
  have hvar : μ * (1 - μ) =
      ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (biasedFourier Λ u ind T) ^ 2 := by
    have hP := biasedExpect_sq_eq_sum_fourier_sq hu0 hu1 ind
    rw [hE2, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hf_empty] at hP
    linarith
  have horb_eq : ∀ S' ∈ orbitFinset Γ S,
      (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S' ⊆ T ∧ T.card ≤ D),
        (biasedFourier Λ u ind T) ^ 2) =
      (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S ⊆ T ∧ T.card ≤ D),
        (biasedFourier Λ u ind T) ^ 2) := by
    intro S' hS'
    obtain ⟨g, hg, rfl⟩ := (mem_orbitFinset Γ S S').mp hS'
    symm
    refine Finset.sum_bij (fun T _ => T.image g) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨Finset.image_subset_image hT.1, by rw [Finset.card_image_of_injective T g.injective]; exact hT.2⟩
    · intro T₁ _ T₂ _ hEq
      ext x
      have hx := Finset.ext_iff.mp hEq (g x)
      simpa [Finset.mem_image, g.injective.eq_iff] using hx
    · intro T' hT'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT'
      refine ⟨T'.image g.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro x hx
        have hgx : g x ∈ T' := hT'.1 (Finset.mem_image_of_mem g hx)
        exact Finset.mem_image.mpr ⟨g x, hgx, g.symm_apply_apply x⟩
      · rw [Finset.card_image_of_injective T' g.symm.injective]; exact hT'.2
      · ext y; simp [Finset.mem_image]
    · intro T _
      rw [biasedFourier_image_eq Γ P hinv u g hg T]
  have hdouble : (orbitCard Γ S : ℝ) *
      (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S ⊆ T ∧ T.card ≤ D),
        (biasedFourier Λ u ind T) ^ 2) ≤
      (D.choose S.card : ℝ) * (μ * (1 - μ)) := by
    have hsum_orb : (orbitCard Γ S : ℝ) *
        (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S ⊆ T ∧ T.card ≤ D),
          (biasedFourier Λ u ind T) ^ 2) =
        ∑ S' ∈ orbitFinset Γ S,
          ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S' ⊆ T ∧ T.card ≤ D),
            (biasedFourier Λ u ind T) ^ 2 := by
      rw [Finset.sum_congr rfl horb_eq, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum_orb]
    have hrew : ∀ S' ∈ orbitFinset Γ S,
        (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => S' ⊆ T ∧ T.card ≤ D),
          (biasedFourier Λ u ind T) ^ 2) =
        ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
          if S' ⊆ T ∧ T.card ≤ D then (biasedFourier Λ u ind T) ^ 2 else 0 := by
      intro S' hS'
      obtain ⟨g, _, rfl⟩ := (mem_orbitFinset Γ S S').mp hS'
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hsub, hle⟩
        refine ⟨⟨?_, trivial⟩, hsub, hle⟩
        rintro rfl
        have hcard0 : (S.image g).card = 0 := by
          rw [Finset.subset_empty.mp hsub, Finset.card_empty]
        rw [Finset.card_image_of_injective S g.injective] at hcard0
        omega
      · rintro ⟨⟨_, _⟩, hsub, hle⟩; exact ⟨hsub, hle⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm, hvar, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hTD : T.card ≤ D
    · simp only [hTD, and_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub_ps : (orbitFinset Γ S).filter (fun S' => S' ⊆ T) ⊆ T.powersetCard S.card := by
        intro S' hS'
        simp only [Finset.mem_filter] at hS'
        obtain ⟨g, _, rfl⟩ := (mem_orbitFinset Γ S S').mp hS'.1
        exact Finset.mem_powersetCard.mpr ⟨hS'.2, Finset.card_image_of_injective S g.injective⟩
      have hcard_le : ((orbitFinset Γ S).filter (fun S' => S' ⊆ T)).card ≤ D.choose S.card :=
        (Finset.card_le_card hsub_ps).trans
          (by rw [Finset.card_powersetCard]; exact Nat.choose_le_choose S.card hTD)
      exact_mod_cast hcard_le
    · simp only [hTD, and_false, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have horb_pos : (0 : ℝ) < (orbitCard Γ S : ℝ) := by exact_mod_cast orbitCard_pos Γ S
  rw [div_mul_eq_mul_div, le_div_iff₀ horb_pos, mul_comm]
  exact hdouble

/-- For `copyGroup n r = GL(n, 𝔽₂) ≀ S_r`, every subset `S` of size `⌊√n⌋` has truncated
    generalized influence at most `exp(-(1/5) n ln n) * μ(1 - μ)` up to degree `⌊c n ln n⌋`. -/
theorem copyGroup_generalized_influence_le_exp {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ (P : Finset (Fin r × NonzeroCube n) → Prop),
        (∀ g ∈ copyGroup n r, ∀ U, P (U.image g) ↔ P U) →
        ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
          ∀ S : Finset (Fin r × NonzeroCube n), S.card = Nat.sqrt n →
            let μ := finErasureProb (Fin r × NonzeroCube n) P u
            let ind : Finset (Fin r × NonzeroCube n) → ℝ :=
              fun U => letI := Classical.decPred P; if P U then 1 else 0
            (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin r × NonzeroCube n) =>
                S ⊆ T ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
              (biasedFourier (Fin r × NonzeroCube n) u ind T) ^ 2) ≤
              Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ)) := by
  classical
  refine (eventually_ge_atTop (max 3600 (max (Nat.ceil c) (Nat.ceil c⁻¹)))).mono fun n hn => ?_
  have hn3600 : 3600 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : c ≤ (n : ℝ) := (Nat.le_ceil c).trans
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn_inv : c⁻¹ ≤ (n : ℝ) := (Nat.le_ceil c⁻¹).trans
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    exact (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3600)).le.trans
      (by exact_mod_cast hn3600)
  have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hcnlog_ge1 : (1 : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) := by
    have hcn1 : (1 : ℝ) ≤ c * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_inv hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    nlinarith
  have hcnlog_le : c * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc c * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have hsq_pos : 1 ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; omega
  have hsq_le_60 : (Nat.sqrt n : ℝ) ≤ (n : ℝ) / 60 := by
    have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
    have h3600 : (3600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3600
    nlinarith [sq_nonneg ((Nat.sqrt n : ℝ) - 60)]
  have hsq_le_half : Nat.sqrt n ≤ n / 2 := by
    have h60 : (60 : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by linarith
    have h60n : 60 * Nat.sqrt n ≤ n := by
      have : ((60 * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  intro r _hr P hinv u hu S hS
  set μ := finErasureProb (Fin r × NonzeroCube n) P u
  set D := Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  have hmain := orbit_generalized_influence_le (copyGroup n r) P hinv hu0 hu1 S (by omega) D
  refine hmain.trans ?_
  have hvar_nn : 0 ≤ μ * (1 - μ) := by
    have h0 : 0 ≤ μ := by
      unfold μ finErasureProb
      exact Finset.sum_nonneg fun U _ => mul_nonneg (pow_nonneg hu0.le _) (pow_nonneg (by linarith) _)
    have h1 : μ ≤ 1 := by
      have hsum : finErasureProb (Fin r × NonzeroCube n) (fun _ => True) u = 1 :=
        finErasureProb_univ_eq_one (Fin r × NonzeroCube n) u
      unfold μ finErasureProb at hsum ⊢
      calc ∑ U ∈ Finset.univ.filter P, u ^ U.card * (1 - u) ^ (Fintype.card (Fin r × NonzeroCube n) - U.card)
          ≤ ∑ U ∈ Finset.univ.filter (fun _ : Finset (Fin r × NonzeroCube n) => True),
              u ^ U.card * (1 - u) ^ (Fintype.card (Fin r × NonzeroCube n) - U.card) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => by simp) fun _ _ _ =>
              mul_nonneg (pow_nonneg hu0.le _) (pow_nonneg (by linarith) _)
        _ = 1 := by convert hsum
    nlinarith
  refine mul_le_mul_of_nonneg_right ?_ hvar_nn
  have hchoose_le : (D.choose S.card : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : D.choose S.card ≤ D ^ S.card := by
      have hmul : D.choose S.card * S.card.factorial ≤ D ^ S.card := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow D S.card
      exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) hmul
    have hD_le : (D : ℝ) ≤ (n : ℝ) ^ 3 := (Nat.floor_le (by linarith)).trans hcnlog_le
    have h2 : (D.choose S.card : ℝ) ≤ ((n : ℝ) ^ 3) ^ S.card := by
      calc (D.choose S.card : ℝ) ≤ (D : ℝ) ^ S.card := by exact_mod_cast h1
        _ ≤ ((n : ℝ) ^ 3) ^ S.card := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le _
    have h3 : ((n : ℝ) ^ 3) ^ S.card = Real.exp (3 * (S.card : ℝ) * Real.log (n : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast (n : ℝ) (3 * S.card), Real.rpow_def_of_pos hn_pos]
      congr 1; push_cast; ring
    rw [h3] at h2
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    rw [hS]
    have : 3 * (Nat.sqrt n : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by linarith [hsq_le_60]
    nlinarith
  have horb_ge : Real.exp ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤
      (orbitCard (copyGroup n r) S : ℝ) := by
    have hge := copyGroup_orbitCard_ge S (by omega : S.card ≤ n / 2)
    have hsq_ge : Real.sqrt (n : ℝ) ≤ (S.card : ℝ) + 1 := by
      rw [hS, Real.sqrt_le_left (by positivity)]
      have hlt : n < (Nat.sqrt n + 1) ^ 2 := by have := Nat.lt_succ_sqrt n; nlinarith
      exact_mod_cast hlt.le
    have hpow : (Real.sqrt (n : ℝ)) ^ ((n : ℝ) / 2) ≤ ((S.card : ℝ) + 1) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq_ge (by positivity)
    have hexp : Real.exp ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =
        (Real.sqrt (n : ℝ)) ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    rw [hexp]
    exact hpow.trans hge
  have horb_pos : (0 : ℝ) < (orbitCard (copyGroup n r) S : ℝ) := by exact_mod_cast orbitCard_pos _ S
  rw [div_le_iff₀ horb_pos]
  calc (D.choose S.card : ℝ)
      ≤ Real.exp ((1 / 20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := hchoose_le
    _ = Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
          Real.exp ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
          (orbitCard (copyGroup n r) S : ℝ) :=
        mul_le_mul_of_nonneg_left horb_ge (Real.exp_pos _).le

/-! ## Section 2: Unconditional Low-Degree Suppression and Degree-Shell Concentration -/

set_option maxHeartbeats 800000 in
/-- **Unconditional low-degree suppression (`|T| ≤ n / 16`)** from `biased_hypercontractive_two_four`:
    for any `c > 0`, eventually in `n`, for every `r ≥ 1`, every monotone `copyGroup n r`-invariant
    `P`, and `u ∈ [1/4, 3/4]` with `μ_u(P) ∈ [1/4, 3/4]`, if `deriv μ_u(P) < c n ln n μ(1-μ)`,
    then `∑_{1 ≤ |T| ≤ n/16} f̂(T)^2 ≤ (1/4) μ(1 - μ)`. -/
theorem low_degree_fourier_mass_le_quarter_var {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ (P : Finset (Fin r × NonzeroCube n) → Prop),
        (∀ U V, U ⊆ V → P U → P V) →
        (∀ g ∈ copyGroup n r, ∀ U, P (U.image g) ↔ P U) →
        ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
          finErasureProb (Fin r × NonzeroCube n) P u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
          deriv (finErasureProb (Fin r × NonzeroCube n) P) u <
            c * (n : ℝ) * Real.log (n : ℝ) *
              finErasureProb (Fin r × NonzeroCube n) P u *
              (1 - finErasureProb (Fin r × NonzeroCube n) P u) →
          let μ := finErasureProb (Fin r × NonzeroCube n) P u
          let ind : Finset (Fin r × NonzeroCube n) → ℝ :=
            fun U => letI := Classical.decPred P; if P U then 1 else 0
          (∑ T ∈ ((Finset.univ : Finset (Finset (Fin r × NonzeroCube n))).erase ∅).filter
              (fun T => T.card ≤ n / 16),
            (biasedFourier (Fin r × NonzeroCube n) u ind T) ^ 2) ≤
            (1 / 4 : ℝ) * (μ * (1 - μ)) := by
  classical
  -- For `n ≥ max 30000 ⌈c⌉`: `(c n log n)^{3/2} ≤ 2^{n/8}` and `2^{(n-1)/2} ≤ √M`
  refine (eventually_ge_atTop (max 30000 (Nat.ceil c))).mono fun n hn => ?_
  have hn30000 : 30000 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : c ≤ (n : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hcnlog_le : c * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc c * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have hpow_bound : (c * (n : ℝ) * Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 8) := by
    calc (c * (n : ℝ) * Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)
        ≤ ((n : ℝ) ^ 3) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hcnlog_le (by norm_num)
      _ = Real.exp ((9 / 2 : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
          congr 1; ring
      _ ≤ Real.exp (((n : ℝ) / 8) * Real.log 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
          have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
            rw [Real.log_sqrt hn_pos.le] at h1; linarith
          have hsq_le : 9 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 16 := by
            have h30000 : (30000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn30000
            have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
            have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
            nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 144)]
          nlinarith
      _ = (2 : ℝ) ^ ((n : ℝ) / 8) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  intro r hr P hmono hinv u hu hPu hDlt
  let Λ := Fin r × NonzeroCube n
  set M : ℕ := Fintype.card Λ
  set μ := finErasureProb Λ P u
  let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
  set D_tot : ℝ := deriv (finErasureProb Λ P) u
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  have hu_prod_ge : (3 / 16 : ℝ) ≤ u * (1 - u) := by nlinarith [hu.1, hu.2]
  have hu_prod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hM_ge : 2 ^ (n - 1) ≤ M := by
    have hM_eq : M = r * (2 ^ n - 1) := by
      simp only [M, Λ, Fintype.card_prod, Fintype.card_fin, card_nonzeroCube]
    have h2 : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [hM_eq]
    calc 2 ^ (n - 1) ≤ 2 ^ n - 1 := h2
      _ = 1 * (2 ^ n - 1) := (one_mul _).symm
      _ ≤ r * (2 ^ n - 1) := Nat.mul_le_mul_right _ hr
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 0 < M)
  have hrusso : D_tot = (u * (1 - u))⁻¹ * ∑ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) :=
    deriv_finErasureProb_eq_sum_deriv_sq P hmono hu0 hu1
  have hD_nn : 0 ≤ D_tot := by
    rw [hrusso]
    exact mul_nonneg (inv_nonneg.mpr (by linarith [hu_prod_ge]))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun U _ =>
        mul_nonneg (biasedWeight_nonneg hu0.le hu1.le U) (sq_nonneg _))
  have hvar_pos : 0 < μ * (1 - μ) := by nlinarith [hPu.1, hPu.2]
  have hvar_le : μ * (1 - μ) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
  -- All coordinates have identical `E_u[(D_i ind)^2] = u(1-u) D_tot / M` by transitivity of `copyGroup n r`
  have hderiv_eq : ∀ i j : Λ,
      biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
        biasedExpect Λ u (fun U => (biasedDeriv u j ind U) ^ 2) := by
    intro i j
    obtain ⟨g, hg, hgi⟩ := copyGroup_transitive n r i j
    conv_rhs => rw [biasedExpect_congr_equiv g]
    unfold biasedExpect
    refine Finset.sum_congr rfl fun U _ => ?_
    congr 1
    have hmap : U.map g.toEmbedding = U.image g := Finset.map_eq_image g.toEmbedding U
    have hP_eq : ∀ W : Finset Λ, ind (W.image g) = ind W := fun W => by simp only [ind]; by_cases h : P W <;> simp [h, hinv g hg W]
    have hins : insert j (U.image g) = (insert i U).image g := by rw [Finset.image_insert, hgi]
    have her : (U.image g).erase j = (U.erase i).image g := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hxj, y, hy, rfl⟩; exact ⟨y, ⟨fun h => hxj (h ▸ hgi), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyi, hy⟩, rfl⟩; exact ⟨fun h => hyi (g.injective (h.trans hgi.symm)), y, hy, rfl⟩
    dsimp only; unfold biasedDeriv; rw [hmap, hins, her, hP_eq, hP_eq]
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
    have hprod_ne : u * (1 - u) ≠ 0 := by linarith [hu_prod_ge]
    rw [hrusso, hsum]; field_simp
  -- Noise-damped Fourier bound via `biased_noiseOp_two_sq_le_of_two_val`
  have hnoise_bound : ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
        ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 ≤
      u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by
    have hlhs : ∑ S ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
          ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 ≤
        ∑ i : Λ, biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) := by
      have hterm : ∀ i : Λ,
          biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) =
          ∑ S : Finset Λ, if i ∈ S then ((1 / 4 : ℝ) ^ (S.card - 1)) * (biasedFourier Λ u ind S) ^ 2 else 0 := by
        intro i
        rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
        simp_rw [biasedFourier_noiseOp hu0 hu1, biasedFourier_deriv hu0 hu1]
        symm; rw [← Finset.sum_filter]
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
      simp_rw [hterm]; rw [Finset.sum_comm]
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
    set c0 := Real.sqrt (u * (1 - u))
    have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr (by linarith [hu_prod_ge])
    have hrhs : ∑ i : Λ, biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) ≤
        u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by
      have hcoord : ∀ i : Λ,
          biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2) ≤
          c0⁻¹ * (u * (1 - u) * D_tot / (M : ℝ)) ^ ((3 : ℝ) / 2) := by
        intro i
        have h2v : ∀ U, biasedDeriv u i ind U = 0 ∨ biasedDeriv u i ind U = c0 ∨ biasedDeriv u i ind U = -c0 := by
          intro U; unfold biasedDeriv; simp only [ind]; split_ifs <;> simp [c0]
        have h := biased_noiseOp_two_sq_le_of_two_val hu hc0_pos (biasedDeriv u i ind) h2v
        rwa [hderiv_val i] at h
      calc ∑ i : Λ, biasedExpect Λ u (fun U => (biasedNoiseOp Λ u (1 / 2) (biasedDeriv u i ind) U) ^ 2)
          ≤ ∑ _i : Λ, c0⁻¹ * (u * (1 - u) * D_tot / (M : ℝ)) ^ ((3 : ℝ) / 2) :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = (M : ℝ) * (c0⁻¹ * (u * (1 - u) * D_tot / (M : ℝ)) ^ ((3 : ℝ) / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by
            have hup : 0 < u * (1 - u) := by linarith [hu_prod_ge]
            rw [Real.div_rpow (mul_nonneg hup.le hD_nn) hM_pos.le, Real.mul_rpow hup.le hD_nn]
            have hc32 : c0⁻¹ * (u * (1 - u)) ^ ((3 : ℝ) / 2) = u * (1 - u) := by
              rw [show c0 = (u * (1 - u)) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
                ← Real.rpow_neg hup.le, ← Real.rpow_add hup]; norm_num
            have hM32 : (M : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2) = (Real.sqrt (M : ℝ))⁻¹ := by
              calc (M : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2)
                  = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
                _ = (M : ℝ) ^ (1 - (3 : ℝ) / 2) := (Real.rpow_sub hM_pos _ _).symm
                _ = (M : ℝ) ^ (-((1 : ℝ) / 2)) := by norm_num
                _ = (Real.sqrt (M : ℝ))⁻¹ := by rw [Real.rpow_neg hM_pos.le, Real.sqrt_eq_rpow]
            calc (M : ℝ) * (c0⁻¹ * ((u * (1 - u)) ^ ((3 : ℝ) / 2) * D_tot ^ ((3 : ℝ) / 2) / (M : ℝ) ^ ((3 : ℝ) / 2)))
                = ((M : ℝ) / (M : ℝ) ^ ((3 : ℝ) / 2)) * ((c0⁻¹ * (u * (1 - u)) ^ ((3 : ℝ) / 2)) * D_tot ^ ((3 : ℝ) / 2)) := by ring
              _ = (Real.sqrt (M : ℝ))⁻¹ * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2)) := by rw [hM32, hc32]
              _ = u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ) := by ring
    exact hlhs.trans hrhs
  -- Now bound `∑_{1 ≤ |T| ≤ n/16} f̂(T)^2 ≤ 4^{n/16} * (u(1-u) D_tot^{3/2} / √M) ≤ (1/4) μ(1 - μ)`
  have h4step : (∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => T.card ≤ n / 16),
        (biasedFourier Λ u ind T) ^ 2) ≤
      (4 : ℝ) ^ (n / 16) * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ)) := by
    have h1 : (∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => T.card ≤ n / 16),
          (biasedFourier Λ u ind T) ^ 2) ≤
        (4 : ℝ) ^ (n / 16) * ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
          ((1 / 4 : ℝ) ^ (T.card - 1)) * (biasedFourier Λ u ind T) ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => T.card ≤ n / 16),
            (biasedFourier Λ u ind T) ^ 2)
          ≤ ∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => T.card ≤ n / 16),
            (4 : ℝ) ^ (n / 16) * (((1 / 4 : ℝ) ^ (T.card - 1)) * (biasedFourier Λ u ind T) ^ 2) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hle : T.card - 1 ≤ n / 16 := le_trans (Nat.sub_le _ _) (Finset.mem_filter.mp hT).2
            have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (n / 16) * (1 / 4 : ℝ) ^ (T.card - 1) := by
              rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv,
                one_le_div (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) hle
            nlinarith [sq_nonneg (biasedFourier Λ u ind T)]
        _ ≤ ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅,
            (4 : ℝ) ^ (n / 16) * (((1 / 4 : ℝ) ^ (T.card - 1)) * (biasedFourier Λ u ind T) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hnoise_bound (by positivity))
  refine h4step.trans ?_
  have hD_le : D_tot ≤ (c * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ)) := by
    have : c * (n : ℝ) * Real.log (n : ℝ) * μ * (1 - μ) =
        (c * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ)) := by ring
    linarith
  have hD32 : D_tot ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 8) * (μ * (1 - μ)) := by
    have hV32 : (μ * (1 - μ)) ^ ((3 : ℝ) / 2) ≤ μ * (1 - μ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hvar_pos, Real.rpow_one]
      have hsq : (μ * (1 - μ)) ^ ((1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one hvar_pos.le (by linarith) (by norm_num)
      nlinarith
    calc D_tot ^ ((3 : ℝ) / 2)
        ≤ ((c * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ))) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hD_nn hD_le (by norm_num)
      _ = (c * (n : ℝ) * Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) * (μ * (1 - μ)) ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hvar_pos.le
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 8) * (μ * (1 - μ)) :=
          mul_le_mul hpow_bound hV32 (Real.rpow_nonneg hvar_pos.le _) (by positivity)
  have h4n16 : (4 : ℝ) ^ (n / 16) ≤ (2 : ℝ) ^ ((n : ℝ) / 8) := by
    have hle : 2 * ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) / 8 := by
      have : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
      have : (16 : ℝ) * ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    calc (4 : ℝ) ^ (n / 16) = (2 : ℝ) ^ (2 * (n / 16)) := by rw [pow_mul]; norm_num
      _ = (2 : ℝ) ^ ((2 * (n / 16) : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hle)
  have hsqrtM_ge : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ Real.sqrt (M : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h2n : (2 : ℝ) ^ (n - 1) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    calc ((2 : ℝ) ^ ((n : ℝ) / 4)) ^ 2 = (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith [show (30000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn30000]
      _ = (2 : ℝ) ^ (n - 1) := Real.rpow_natCast 2 (n - 1)
      _ ≤ (M : ℝ) := h2n
  have h2_mul : (2 : ℝ) ^ ((n : ℝ) / 8) * (2 : ℝ) ^ ((n : ℝ) / 8) = (2 : ℝ) ^ ((n : ℝ) / 4) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  calc (4 : ℝ) ^ (n / 16) * (u * (1 - u) * D_tot ^ ((3 : ℝ) / 2) / Real.sqrt (M : ℝ))
      ≤ (2 : ℝ) ^ ((n : ℝ) / 8) * ((1 / 4) * ((2 : ℝ) ^ ((n : ℝ) / 8) * (μ * (1 - μ))) / (2 : ℝ) ^ ((n : ℝ) / 4)) := by
        gcongr
    _ = (1 / 4 : ℝ) * (((2 : ℝ) ^ ((n : ℝ) / 8) * (2 : ℝ) ^ ((n : ℝ) / 8)) / (2 : ℝ) ^ ((n : ℝ) / 4)) * (μ * (1 - μ)) := by ring
    _ = (1 / 4 : ℝ) * (μ * (1 - μ)) := by rw [h2_mul, div_self h2_pos.ne', mul_one]

/-- **Unconditional degree-shell concentration (`n / 16 < |T| ≤ ⌊c n ln n⌋`)**:
    Under the same hypotheses, at least half of the variance `μ(1 - μ)` lies in the narrow
    degree shell `n / 16 < |T| ≤ ⌊c n ln n⌋`. -/
theorem shell_fourier_mass_ge_half_var {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ (P : Finset (Fin r × NonzeroCube n) → Prop),
        (∀ U V, U ⊆ V → P U → P V) →
        (∀ g ∈ copyGroup n r, ∀ U, P (U.image g) ↔ P U) →
        ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
          finErasureProb (Fin r × NonzeroCube n) P u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
          deriv (finErasureProb (Fin r × NonzeroCube n) P) u <
            c * (n : ℝ) * Real.log (n : ℝ) *
              finErasureProb (Fin r × NonzeroCube n) P u *
              (1 - finErasureProb (Fin r × NonzeroCube n) P u) →
          let μ := finErasureProb (Fin r × NonzeroCube n) P u
          let ind : Finset (Fin r × NonzeroCube n) → ℝ :=
            fun U => letI := Classical.decPred P; if P U then 1 else 0
          (1 / 2 : ℝ) * (μ * (1 - μ)) ≤
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin r × NonzeroCube n) =>
                n / 16 < T.card ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
              (biasedFourier (Fin r × NonzeroCube n) u ind T) ^ 2 := by
  classical
  have hev_floor : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) := by
    refine (eventually_ge_atTop (max 4 (Nat.ceil c⁻¹))).mono fun n hn => ?_
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
    have hn_inv : c⁻¹ ≤ (n : ℝ) := (Nat.le_ceil c⁻¹).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))]
      exact (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)).le.trans (by exact_mod_cast hn4)
    have hcn1 : (1 : ℝ) ≤ c * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_inv hc.le; rwa [mul_inv_cancel₀ hc.ne'] at this
    nlinarith
  filter_upwards [low_degree_fourier_mass_le_quarter_var hc, hev_floor] with n hlo hcn1
  intro r hr P hmono hinv u hu hPu hDlt
  let Λ := Fin r × NonzeroCube n
  set μ := finErasureProb Λ P u
  let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
  set D : ℕ := Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  have hu_prod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hE1 : biasedExpect Λ u ind = μ := by
    simp only [μ, finErasureProb]; unfold biasedExpect biasedWeight ind
    simp only [mul_ite, mul_one, mul_zero]; convert (Finset.sum_filter ..).symm
  have hE2 : biasedExpect Λ u (fun U => (ind U) ^ 2) = μ := by
    rw [← hE1]; unfold biasedExpect; refine Finset.sum_congr rfl fun U _ => by simp only [ind]; split_ifs <;> ring
  have hf_empty : biasedFourier Λ u ind ∅ = μ := by unfold biasedFourier biasedChar; simpa using hE1
  have hvar : μ * (1 - μ) =
      ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (biasedFourier Λ u ind T) ^ 2 := by
    have hP := biasedExpect_sq_eq_sum_fourier_sq hu0 hu1 ind
    rw [hE2, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hf_empty] at hP; linarith
  -- Total influence identity: `∑ |T| f̂(T)^2 = u(1-u) * deriv μ_u(P)`
  have hdeg_sum : ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 =
      u * (1 - u) * deriv (finErasureProb Λ P) u := by
    have hrusso := deriv_finErasureProb_eq_sum_deriv_sq P hmono hu0 hu1
    dsimp only at hrusso
    have h1 : ∀ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
        ∑ S : Finset Λ, if i ∈ S then (biasedFourier Λ u ind S) ^ 2 else 0 := by
      intro i
      rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
      simp_rw [biasedFourier_deriv hu0 hu1]
      symm; rw [← Finset.sum_filter]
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
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hne : u * (1 - u) ≠ 0 := by nlinarith [hu.1, hu.2]
    rw [hrusso, hsum]; field_simp
  -- High-degree Markov bound: `∑_{|T| > D} f̂(T)^2 ≤ (1/4) μ(1 - μ)`
  have hhi : ∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => D < T.card),
        (biasedFourier Λ u ind T) ^ 2 ≤ (1 / 4 : ℝ) * (μ * (1 - μ)) := by
    have hD1 : c * (n : ℝ) * Real.log (n : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : (c * (n : ℝ) * Real.log (n : ℝ)) *
          ∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => D < T.card),
            (biasedFourier Λ u ind T) ^ 2 ≤
        ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => D < T.card),
            (c * (n : ℝ) * Real.log (n : ℝ)) * (biasedFourier Λ u ind T) ^ 2
          ≤ ∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => D < T.card),
            (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hge : D + 1 ≤ T.card := (Finset.mem_filter.mp hT).2
            have hgeR : c * (n : ℝ) * Real.log (n : ℝ) ≤ (T.card : ℝ) :=
              hD1.le.trans (by exact_mod_cast hge)
            exact mul_le_mul_of_nonneg_right hgeR (sq_nonneg _)
        _ ≤ ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have hDnn : 0 ≤ deriv (finErasureProb Λ P) u := by
      have hnn : 0 ≤ ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [hdeg_sum] at hnn
      exact nonneg_of_mul_nonneg_right hnn (by nlinarith [hu.1, hu.2])
    have hub : u * (1 - u) * deriv (finErasureProb Λ P) u ≤
        (c * (n : ℝ) * Real.log (n : ℝ)) * ((1 / 4 : ℝ) * (μ * (1 - μ))) := by
      have h1 : u * (1 - u) * deriv (finErasureProb Λ P) u ≤ (1 / 4) * deriv (finErasureProb Λ P) u :=
        mul_le_mul_of_nonneg_right hu_prod_le hDnn
      have h2 : c * (n : ℝ) * Real.log (n : ℝ) * μ * (1 - μ) =
          (c * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ)) := by ring
      have h3 : (c * (n : ℝ) * Real.log (n : ℝ)) * ((1 / 4 : ℝ) * (μ * (1 - μ))) =
          (1 / 4 : ℝ) * (c * (n : ℝ) * Real.log (n : ℝ) * μ * (1 - μ)) := by ring
      linarith
    rw [hdeg_sum] at hmul
    exact le_of_mul_le_mul_left (hmul.trans hub) (by linarith [hcn1])
  -- Split `univ.erase ∅` into `|T| ≤ n/16`, `n/16 < |T| ≤ D`, and `D < |T|`
  have hlo' := hlo r hr P hmono hinv u hu hPu hDlt
  have hsplit : ∑ T ∈ (Finset.univ : Finset (Finset Λ)).erase ∅, (biasedFourier Λ u ind T) ^ 2 ≤
      (∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => T.card ≤ n / 16),
        (biasedFourier Λ u ind T) ^ 2) +
      (∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
        (biasedFourier Λ u ind T) ^ 2) +
      (∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => D < T.card),
        (biasedFourier Λ u ind T) ^ 2) := by
    have hsub1 := (Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Finset Λ)).erase ∅)
      (fun T : Finset Λ => T.card ≤ n / 16) (fun T => (biasedFourier Λ u ind T) ^ 2)).symm
    rw [hsub1]
    have hsub2 := (Finset.sum_filter_add_sum_filter_not
      (((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T : Finset Λ => ¬ T.card ≤ n / 16))
      (fun T : Finset Λ => D < T.card) (fun T => (biasedFourier Λ u ind T) ^ 2)).symm
    rw [hsub2]
    have hA : ∑ T ∈ (((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T : Finset Λ => ¬ T.card ≤ n / 16)).filter
          (fun T : Finset Λ => D < T.card), (biasedFourier Λ u ind T) ^ 2 ≤
        ∑ T ∈ ((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T => D < T.card),
          (biasedFourier Λ u ind T) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro T hT; simp only [Finset.mem_filter] at hT ⊢; exact ⟨hT.1.1, hT.2⟩
    have hB : ∑ T ∈ (((Finset.univ : Finset (Finset Λ)).erase ∅).filter (fun T : Finset Λ => ¬ T.card ≤ n / 16)).filter
          (fun T : Finset Λ => ¬ D < T.card), (biasedFourier Λ u ind T) ^ 2 ≤
        ∑ T ∈ Finset.univ.filter (fun T : Finset Λ => n / 16 < T.card ∧ T.card ≤ D),
          (biasedFourier Λ u ind T) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨Nat.lt_of_not_ge hT.1.2, Nat.le_of_not_lt hT.2⟩
    linarith
  linarith [hvar, hlo', hhi, hsplit]

/-! ## Section 3: Group-Free Shell-Decay Leaf and Audit -/

/-- **Smallest isolated Bourgain–Kalai symmetry-amplification leaf** (group-free,
    monotonicity-free, derivative-free): for every Boolean event `P` with bounded variance
    `μ ∈ [1/4, 3/4]`, `u ∈ [1/4, 3/4]`, total influence `I_u[P] ≤ (c/4) n ln n · μ(1 - μ)`,
    and all `⌊√n⌋`-order truncated generalized influences bounded by `exp(-(1/5) n ln n) μ(1 - μ)`,
    strictly less than half the variance lies in the degree shell `n/16 < |T| ≤ ⌊c n ln n⌋`. -/
def LowDegreeShellDecayHypothesis : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ],
        ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
          ∀ (P : Finset Λ → Prop),
            let μ := finErasureProb Λ P u
            let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
            μ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
            (∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2) ≤
              (c / 4) * (n : ℝ) * Real.log (n : ℝ) * (μ * (1 - μ)) →
            (∀ S : Finset Λ, S.card = Nat.sqrt n →
              (∑ T ∈ Finset.univ.filter (fun T : Finset Λ =>
                  S ⊆ T ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
                (biasedFourier Λ u ind T) ^ 2) ≤
                Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ))) →
            (∑ T ∈ Finset.univ.filter (fun T : Finset Λ =>
                n / 16 < T.card ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
              (biasedFourier Λ u ind T) ^ 2) <
              (1 / 2 : ℝ) * (μ * (1 - μ))

/-- **Audit / non-vacuity of `LowDegreeShellDecayHypothesis`**: for every `c > 0`, eventually in `n`,
    there exists an explicit Boolean event (the 1-coordinate dictator on `Fin 2` at `u = 1/2`)
    satisfying all three hypotheses AND the conclusion of `LowDegreeShellDecayHypothesis`. -/
theorem lowDegreeShellDecay_hypotheses_nonvacuous {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (u : ℝ) (P : Finset Λ → Prop),
        u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
        let μ := finErasureProb Λ P u
        let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
        μ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
        (∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2) ≤
          (c / 4) * (n : ℝ) * Real.log (n : ℝ) * (μ * (1 - μ)) ∧
        (∀ S : Finset Λ, S.card = Nat.sqrt n →
          (∑ T ∈ Finset.univ.filter (fun T : Finset Λ =>
              S ⊆ T ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
            (biasedFourier Λ u ind T) ^ 2) ≤
            Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (μ * (1 - μ))) ∧
        (∑ T ∈ Finset.univ.filter (fun T : Finset Λ =>
            n / 16 < T.card ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))),
          (biasedFourier Λ u ind T) ^ 2) <
          (1 / 2 : ℝ) * (μ * (1 - μ)) := by
  classical
  refine (eventually_ge_atTop (max 64 (Nat.ceil (16 / c)))).mono fun n hn => ?_
  have hn64 : 64 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : 16 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hμ : finErasureProb (Fin 2) (fun U => (0 : Fin 2) ∈ U) (1 / 2) = 1 / 2 := by
    unfold finErasureProb
    have hfilt : @Finset.filter (Finset (Fin 2)) (fun U => (0 : Fin 2) ∈ U)
          (Classical.decPred _) Finset.univ =
        ({({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h0
        by_cases h1 : (1 : Fin 2) ∈ U
        · right; ext x; fin_cases x <;> simp [h0, h1]
        · left; ext x; fin_cases x <;> simp [h0, h1]
      · rintro (rfl | rfl) <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨Fin 2, inferInstance, inferInstance, (1 / 2 : ℝ), (fun U => (0 : Fin 2) ∈ U), ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · rw [hμ]; constructor <;> norm_num
  · dsimp only
    let ind : Finset (Fin 2) → ℝ := fun U => letI := Classical.decPred (fun U : Finset (Fin 2) => (0 : Fin 2) ∈ U); if (0 : Fin 2) ∈ U then 1 else 0
    have hE1 : biasedExpect (Fin 2) (1 / 2) ind = 1 / 2 := by
      conv_rhs => rw [← hμ]
      simp only [finErasureProb]; unfold biasedExpect biasedWeight ind
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext U; simp) fun _ _ => rfl
    have hE2 : biasedExpect (Fin 2) (1 / 2) (fun U => (ind U) ^ 2) = 1 / 2 := by
      have hsq : ∀ U, (ind U) ^ 2 = ind U := fun U => by simp only [ind]; split_ifs <;> norm_num
      simp_rw [hsq]; exact hE1
    have hsum_le : ∑ T : Finset (Fin 2), (T.card : ℝ) * (biasedFourier (Fin 2) (1 / 2) ind T) ^ 2 ≤ 1 := by
      have hP := biasedExpect_sq_eq_sum_fourier_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) ind
      rw [hE2] at hP
      calc ∑ T : Finset (Fin 2), (T.card : ℝ) * (biasedFourier (Fin 2) (1 / 2) ind T) ^ 2
          ≤ ∑ T : Finset (Fin 2), (2 : ℝ) * (biasedFourier (Fin 2) (1 / 2) ind T) ^ 2 := by
            refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast (by simpa using Finset.card_le_univ T : T.card ≤ 2)
        _ = 2 * ∑ T : Finset (Fin 2), (biasedFourier (Fin 2) (1 / 2) ind T) ^ 2 := (Finset.mul_sum ..).symm
        _ = 1 := by linarith
    have hlogn : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))]
      exact (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 64)).le.trans (by exact_mod_cast hn64)
    have hcn : (16 : ℝ) ≤ c * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnc hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [hμ]
    have hge1 : (1 : ℝ) ≤ (c / 4) * (n : ℝ) * Real.log (n : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
      nlinarith
    exact hsum_le.trans hge1
  · intro S hS
    have hle : S.card ≤ 2 := by simpa using Finset.card_le_univ S
    have hsq : 8 ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; omega
    omega
  · have hempty : Finset.univ.filter (fun T : Finset (Fin 2) =>
        n / 16 < T.card ∧ T.card ≤ Nat.floor (c * (n : ℝ) * Real.log (n : ℝ))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ hT
      have hle : T.card ≤ 2 := by simpa using Finset.card_le_univ T
      omega
    rw [hempty, Finset.sum_empty, hμ]; norm_num

/-- **Reduction of `WreathBourgainKalaiHypothesis` to `LowDegreeShellDecayHypothesis`**:
    combines `copyGroup_generalized_influence_le_exp` and `shell_fourier_mass_ge_half_var`. -/
theorem wreathBourgainKalai_of_lowDegreeShellDecay (hL : LowDegreeShellDecayHypothesis) :
    WreathBourgainKalaiHypothesis := by
  classical
  obtain ⟨c, hc, hevL⟩ := hL
  refine ⟨c, hc, ?_⟩
  filter_upwards [hevL, copyGroup_generalized_influence_le_exp hc, shell_fourier_mass_ge_half_var hc]
    with n hLn hgen hshell
  intro r hr P hmono hinv u hu hPu
  by_contra hlt
  push Not at hlt
  let Λ := Fin r × NonzeroCube n
  set μ := finErasureProb Λ P u
  let ind : Finset Λ → ℝ := fun U => letI := Classical.decPred P; if P U then 1 else 0
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  have hu_prod_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hdeg_sum : ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 =
      u * (1 - u) * deriv (finErasureProb Λ P) u := by
    have hrusso := deriv_finErasureProb_eq_sum_deriv_sq P hmono hu0 hu1
    dsimp only at hrusso
    have h1 : ∀ i : Λ, biasedExpect Λ u (fun U => (biasedDeriv u i ind U) ^ 2) =
        ∑ S : Finset Λ, if i ∈ S then (biasedFourier Λ u ind S) ^ 2 else 0 := by
      intro i
      rw [biasedExpect_sq_eq_sum_fourier_sq hu0 hu1]
      simp_rw [biasedFourier_deriv hu0 hu1]
      symm; rw [← Finset.sum_filter]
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
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hne : u * (1 - u) ≠ 0 := by nlinarith [hu.1, hu.2]
    rw [hrusso, hsum]; field_simp
  have hDnn : 0 ≤ deriv (finErasureProb Λ P) u := by
    have hnn : 0 ≤ ∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [hdeg_sum] at hnn
    exact nonneg_of_mul_nonneg_right hnn (by nlinarith [hu.1, hu.2])
  have hI_le : (∑ T : Finset Λ, (T.card : ℝ) * (biasedFourier Λ u ind T) ^ 2) ≤
      (c / 4) * (n : ℝ) * Real.log (n : ℝ) * (μ * (1 - μ)) := by
    rw [hdeg_sum]
    have h1 : u * (1 - u) * deriv (finErasureProb Λ P) u ≤ (1 / 4) * deriv (finErasureProb Λ P) u :=
      mul_le_mul_of_nonneg_right hu_prod_le hDnn
    have h2 : (c / 4) * (n : ℝ) * Real.log (n : ℝ) * (μ * (1 - μ)) =
        (1 / 4 : ℝ) * (c * (n : ℝ) * Real.log (n : ℝ) * μ * (1 - μ)) := by ring
    linarith
  have hlt_shell := hLn Λ u hu P hPu hI_le (fun S hS => hgen r hr P hinv u hu S hS)
  have hge_shell := hshell r hr P hmono hinv u hu hPu hlt
  linarith

theorem upperHalfCeil_of_lowDegreeShellDecay (hL : LowDegreeShellDecayHypothesis) :
    ThresholdDegreeUpperHalfCeilHypothesis :=
  upperHalfCeil_of_wreathBourgainKalai (wreathBourgainKalai_of_lowDegreeShellDecay hL)

theorem cor_gap_of_lowDegreeShellDecay (hL : LowDegreeShellDecayHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  cor_gap_of_wreathBourgainKalai (wreathBourgainKalai_of_lowDegreeShellDecay hL) hε

end Anthony2026
