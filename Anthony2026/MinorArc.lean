module

public import Anthony2026.TorusFourier

/-!
# Minor-Arc Decomposition, Discrete-Derivative Anti-Concentration, and Unconditional Approximation Profile Lower Bounds

Attacks the open minor-arc leaf `MinorArcIntegralHypothesis` (Node H3c) from `TorusFourier.lean`
by splitting `minorArc n k` according to the total squared distance to the integers
`torusEnergy η = ∑_{x ∈ Cube n} distZ (torusPhase η x)²`:

1. **Unconditional far minor-arc bound (`farMinorArc_integral_le`, proved outright for all `n, k`)**:
   On `farMinorArc n k = {η ∈ minorArc n k | (log 2 / π²) A_{n,k} ≤ torusEnergy η}`,
   the pointwise bound `torusKernel η ≤ exp(-π² · torusEnergy η) ≤ 2^{-A_{n,k}}` and
   `volume (torusCube n k) = 1` yield `∫_{farMinorArc n k} torusKernel η ≤ 2^{-A_{n,k}}`
   with zero asymptotic loss.
2. **Discrete-derivative anti-concentration over `ℝ / ℤ` (`abs_eta_le_of_torusEnergy`, proved outright)**:
   For any subset `S` of size `|S| ≤ k`, the alternating sum `discreteDeriv η S x` over the
   `2^{|S|}`-vertex subcube extracts `η_S` plus strictly higher-degree terms. Partitioning
   `Cube n` into `2^{n - |S|}` disjoint subcubes, applying Cauchy–Schwarz and downward induction
   from `|S| = k` to `0`, bounds every coordinate:
   `|η_S| ≤ (3 n + 3)^{k - |S|} · 2^{k - n/2} · √(torusEnergy η)`.
3. **Vanishing of `nearMinorArc` and unconditional approximation-profile lower bounds**:
   Whenever `(d(n) + 1) · ln(n + 2) / n → 0` (including every fixed degree `d : ℕ` and every
   `d(n) = o(n / log n)`), `nearMinorArc n (d n + 1) = ∅` eventually
   (`nearMinorArc_eq_empty_of_small`). This yields **100% unconditional** proofs (zero external
   hypotheses, not even Reverse Minkowski) of:
   - `collisionProb_le_two_mul_rpow_of_log_regime`,
   - `thm_approximationProfile_lower_unconditional_of_log_regime`,
   - `thm_approximationProfile_lower_const_unconditional`,
   - `thm_normalizedProfile_lower_half_unconditional`.
4. **Strictly smaller open leaf for the remaining narrow gap `n / log n ≲ d(n) = o(n)`**:
   `NearIntegerMinorArcHypothesis` (**Node H4a**) isolates only `nearMinorArc n (d n + 1)`,
   and `minorArc_of_nearMinorArc` proves **H4a → H3c**, yielding
   `thm_approximationProfile_lower_of_nearMinorArc`.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter MeasureTheory

/-! ## Section 1: Distance to `ℤ` and the Unconditional Far Minor-Arc Bound -/

/-- Distance from a real number `y` to the nearest integer: `|y - round y|`. -/
noncomputable def distZ (y : ℝ) : ℝ := |y - (round y : ℝ)|

lemma distZ_nonneg (y : ℝ) : 0 ≤ distZ y := abs_nonneg _

lemma distZ_le_half (y : ℝ) : distZ y ≤ 1 / 2 := abs_sub_round y

lemma distZ_le_abs_sub_int (y : ℝ) (m : ℤ) : distZ y ≤ |y - (m : ℝ)| := by
  unfold distZ
  rw [round_eq]
  have h1 : (⌊y + 1 / 2⌋ : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
  have h2 : y + 1 / 2 < (⌊y + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
  by_cases hm : m = ⌊y + 1 / 2⌋
  · rw [hm]
  · have hhalf : |y - (⌊y + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ (⌊y + 1 / 2⌋ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have : 1 / 2 ≤ y - (m : ℝ) := by linarith
      exact hhalf.trans (this.trans (le_abs_self _))
    · have hge : (⌊y + 1 / 2⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have : 1 / 2 ≤ (m : ℝ) - y := by linarith
      exact hhalf.trans (this.trans (by rw [abs_sub_comm]; exact le_abs_self _))

lemma distZ_le_abs (y : ℝ) : distZ y ≤ |y| := by
  simpa using distZ_le_abs_sub_int y 0

lemma distZ_eq_abs_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) : distZ y = |y| := by
  apply le_antisymm (distZ_le_abs y)
  by_cases hm : round y = 0
  · simp [distZ, hm]
  · have hge1 : (1 : ℝ) ≤ |(round y : ℝ)| := by
      have : (1 : ℤ) ≤ |round y| := Int.one_le_abs hm
      exact_mod_cast this
    have htri : |(round y : ℝ)| - |y| ≤ |y - (round y : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (round y : ℝ) y
      rw [abs_sub_comm] at this
      exact this
    have : |y| ≤ |(round y : ℝ)| - |y| := by linarith
    exact this.trans htri

lemma distZ_neg (y : ℝ) : distZ (-y) = distZ y := by
  apply le_antisymm
  · calc distZ (-y) ≤ |-y - (-(round y) : ℤ)| := distZ_le_abs_sub_int (-y) (-(round y))
      _ = |-(y - (round y : ℝ))| := by push_cast; ring_nf
      _ = distZ y := abs_neg _
  · calc distZ y ≤ |y - (-(round (-y)) : ℤ)| := distZ_le_abs_sub_int y (-(round (-y)))
      _ = |-((-y) - (round (-y) : ℝ))| := by push_cast; ring_nf
      _ = distZ (-y) := abs_neg _

lemma distZ_add_le (a b : ℝ) : distZ (a + b) ≤ distZ a + distZ b := by
  calc distZ (a + b)
      ≤ |(a + b) - ((round a + round b : ℤ) : ℝ)| := distZ_le_abs_sub_int (a + b) (round a + round b)
    _ = |(a - (round a : ℝ)) + (b - (round b : ℝ))| := by push_cast; ring_nf
    _ ≤ |a - (round a : ℝ)| + |b - (round b : ℝ)| := abs_add_le _ _

lemma distZ_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    distZ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, distZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distZ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (distZ_add_le _ _).trans (by linarith)

/-- Periodized cosine–Gaussian bound for all `y ∈ ℝ`:
    `cos²(π y) ≤ exp(-π² · distZ(y)²)`. -/
lemma cos_sq_pi_le_exp_distZ (y : ℝ) :
    (Real.cos (Real.pi * y)) ^ 2 ≤ Real.exp (-Real.pi ^ 2 * (distZ y) ^ 2) := by
  have hcos_sq : (Real.cos (Real.pi * y)) ^ 2 =
      (Real.cos (Real.pi * (y - (round y : ℝ)))) ^ 2 := by
    have hshift : Real.pi * y = Real.pi * (y - (round y : ℝ)) + (round y : ℝ) * Real.pi := by ring
    rw [hshift, Real.cos_add_int_mul_pi]
    rcases Int.even_or_odd (round y) with he | ho
    · simp [he.neg_one_zpow]
    · simp [ho.neg_one_zpow]
  rw [hcos_sq]
  have hle := cos_sq_pi_le_exp (abs_sub_round y)
  simpa [distZ, sq_abs] using hle

/-- Total squared distance to `ℤ` across the Boolean cube:
    `torusEnergy η = ∑_{x ∈ Cube n} distZ(ψ_η(x))²`. -/
noncomputable def torusEnergy {n k : ℕ} (η : SubsetsLe n k → ℝ) : ℝ :=
  ∑ x : Cube n, (distZ (torusPhase η x)) ^ 2

lemma torusEnergy_nonneg {n k : ℕ} (η : SubsetsLe n k → ℝ) : 0 ≤ torusEnergy η :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Pointwise kernel bound by `torusEnergy`:
    `torusKernel η ≤ exp(-π² · torusEnergy η)` for every `η`. -/
lemma torusKernel_le_exp_energy {n k : ℕ} (η : SubsetsLe n k → ℝ) :
    torusKernel η ≤ Real.exp (-Real.pi ^ 2 * torusEnergy η) := by
  unfold torusKernel torusEnergy
  rw [Finset.mul_sum, Real.exp_sum]
  have hprod : ∀ s : Finset (Cube n),
      ∏ x ∈ s, (Real.cos (Real.pi * torusPhase η x)) ^ 2 ≤
        ∏ x ∈ s, Real.exp (-Real.pi ^ 2 * (distZ (torusPhase η x)) ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (cos_sq_pi_le_exp_distZ _) ih
        (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (Real.exp_pos _).le
  exact hprod Finset.univ

/-- Far minor arc: points of `minorArc n k` with `torusEnergy η ≥ (log 2 / π²) · A_{n, k}`. -/
noncomputable def farMinorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  {η ∈ minorArc n k | (Real.log 2 / Real.pi ^ 2) * A_nd n k ≤ torusEnergy η}

/-- Near-integer minor arc: points of `minorArc n k` with `torusEnergy η < (log 2 / π²) · A_{n, k}`. -/
noncomputable def nearMinorArc (n k : ℕ) : Set (SubsetsLe n k → ℝ) :=
  minorArc n k \ farMinorArc n k

lemma measurable_distZ : Measurable distZ := by
  have hround : Measurable (fun y : ℝ => (round y : ℝ)) := by
    have hmono : Monotone (fun y : ℝ => (round y : ℝ)) := by
      intro a b hab
      dsimp only
      rw [round_eq, round_eq]
      exact_mod_cast Int.floor_mono (by linarith)
    exact hmono.measurable
  unfold distZ
  exact continuous_abs.measurable.comp (measurable_id.sub hround)

lemma measurable_torusEnergy {n k : ℕ} : Measurable (torusEnergy (n := n) (k := k)) := by
  unfold torusEnergy
  classical
  have hgen : ∀ s : Finset (Cube n),
      Measurable (fun η : SubsetsLe n k → ℝ => ∑ x ∈ s, (distZ (torusPhase η x)) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact measurable_const
    | insert a s ha ih =>
      have hfun : (fun η : SubsetsLe n k → ℝ => ∑ x ∈ insert a s, (distZ (torusPhase η x)) ^ 2) =
          fun η => (distZ (torusPhase η a)) ^ 2 + ∑ x ∈ s, (distZ (torusPhase η x)) ^ 2 :=
        funext (fun _ => Finset.sum_insert ha)
      rw [hfun]
      exact ((measurable_distZ.comp (continuous_torusPhase a).measurable).pow_const 2).add ih
  exact hgen Finset.univ

lemma measurableSet_minorArc (n k : ℕ) : MeasurableSet (minorArc n k) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).diff (measurableSet_majorArc n k)

lemma measurableSet_farMinorArc (n k : ℕ) : MeasurableSet (farMinorArc n k) :=
  (measurableSet_minorArc n k).inter (measurableSet_le measurable_const measurable_torusEnergy)

lemma measurableSet_nearMinorArc (n k : ℕ) : MeasurableSet (nearMinorArc n k) :=
  (measurableSet_minorArc n k).diff (measurableSet_farMinorArc n k)

lemma volume_torusCube (n k : ℕ) : volume (torusCube n k) = 1 := by
  unfold torusCube
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  have h1 : ∀ _ : SubsetsLe n k, volume (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) = 1 := by
    intro _
    rw [Real.volume_Icc]
    norm_num
  exact Finset.prod_eq_one (fun i _ => h1 i)

/-- **Unconditional Far Minor-Arc Bound** (proved outright for all `n, k`):
    `∫_{η ∈ farMinorArc n k} torusKernel η ≤ 2^{-A_{n, k}}`. -/
theorem farMinorArc_integral_le (n k : ℕ) :
    ∫ η in farMinorArc n k, torusKernel η ≤ (2 : ℝ) ^ (-A_nd n k) := by
  have hsub_cube : farMinorArc n k ⊆ torusCube n k := fun _ h => h.1.1
  have hcomp : IsCompact (torusCube n k) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hint : IntegrableOn torusKernel (farMinorArc n k) volume :=
    (continuous_torusKernel.continuousOn.integrableOn_compact hcomp).mono_set hsub_cube
  have hvol_le : volume (farMinorArc n k) ≤ 1 := by
    calc volume (farMinorArc n k) ≤ volume (torusCube n k) := measure_mono hsub_cube
      _ = 1 := volume_torusCube n k
  have hvol_ne_top : volume (farMinorArc n k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hvol_le
  have hpt : ∀ η ∈ farMinorArc n k, torusKernel η ≤ (2 : ℝ) ^ (-A_nd n k) := by
    intro η hη
    have hE := hη.2
    have h1 := torusKernel_le_exp_energy η
    have h2 : -Real.pi ^ 2 * torusEnergy η ≤ -(A_nd n k * Real.log 2) := by
      have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hE hpi2.le
      have hcancel : Real.pi ^ 2 * ((Real.log 2 / Real.pi ^ 2) * A_nd n k) = A_nd n k * Real.log 2 := by
        field_simp [hpi2.ne']
      linarith
    calc torusKernel η ≤ Real.exp (-Real.pi ^ 2 * torusEnergy η) := h1
      _ ≤ Real.exp (-(A_nd n k * Real.log 2)) := Real.exp_le_exp.mpr h2
      _ = (2 : ℝ) ^ (-A_nd n k) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  have hconst_int : IntegrableOn (fun _ : SubsetsLe n k → ℝ => (2 : ℝ) ^ (-A_nd n k))
      (farMinorArc n k) volume :=
    integrableOn_const (hs := hvol_ne_top)
  have hmono := MeasureTheory.setIntegral_mono_on hint hconst_int (measurableSet_farMinorArc n k) hpt
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
  have hvolR : volume.real (farMinorArc n k) ≤ 1 := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hvol_le)
  calc ∫ η in farMinorArc n k, torusKernel η
      ≤ volume.real (farMinorArc n k) * (2 : ℝ) ^ (-A_nd n k) := hmono
    _ ≤ 1 * (2 : ℝ) ^ (-A_nd n k) := mul_le_mul_of_nonneg_right hvolR (by positivity)
    _ = (2 : ℝ) ^ (-A_nd n k) := one_mul _

/-- Exact partition of the minor-arc integral into `farMinorArc` and `nearMinorArc`. -/
theorem minorArc_integral_eq_far_add_near (n k : ℕ) :
    ∫ η in minorArc n k, torusKernel η =
      (∫ η in farMinorArc n k, torusKernel η) + (∫ η in nearMinorArc n k, torusKernel η) := by
  have hcomp : IsCompact (torusCube n k) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hint : IntegrableOn torusKernel (minorArc n k) volume :=
    (continuous_torusKernel.continuousOn.integrableOn_compact hcomp).mono_set
      (fun _ h => h.1)
  have hunion : minorArc n k = farMinorArc n k ∪ nearMinorArc n k := by
    ext η
    unfold nearMinorArc
    by_cases h : η ∈ farMinorArc n k
    · exact ⟨fun _ => Or.inl h, fun _ => h.1⟩
    · exact ⟨fun hm => Or.inr ⟨hm, h⟩, fun ho => ho.elim (fun hf => hf.1) (fun hn => hn.1)⟩
  have hdisj : Disjoint (farMinorArc n k) (nearMinorArc n k) := by
    unfold nearMinorArc; exact disjoint_sdiff_self_right
  rw [hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_nearMinorArc n k)
    (hint.mono_set (fun _ h => h.1)) (hint.mono_set (by unfold nearMinorArc; exact Set.sdiff_subset))]

/-! ## Section 2: Discrete-Derivative Anti-Concentration over `ℝ / ℤ` -/

/-- Set coordinates in `T` to `true`, keeping all other coordinates of `x`. -/
def setTrue {n : ℕ} (x : Cube n) (T : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ T then true else x i

/-- Discrete derivative of `torusPhase η` along subcube `S` based at `x`:
    `Δ_S ψ_η(x) = ∑_{T ⊆ S} (-1)^{|S| - |T|} ψ_η(setTrue x T)`. -/
def discreteDeriv {n k : ℕ} (η : SubsetsLe n k → ℝ) (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * torusPhase η (setTrue x T)

/-- Exact formula for `discreteDeriv`: when `x_i = false` for all `i ∈ S`,
    `Δ_S ψ_η(x) = ∑_{U ⊇ S, |U| ≤ k, U \ S ⊆ pos(x)} η_U`. -/
lemma discreteDeriv_eq_sum_superset {n k : ℕ} (η : SubsetsLe n k → ℝ)
    (S : Finset (Fin n)) (x : Cube n) (hx : ∀ i ∈ S, x i = false) :
    discreteDeriv η S x =
      ∑ U : SubsetsLe n k, if S ⊆ U.1 ∧ ∀ i ∈ U.1 \ S, x i = true then η U else 0 := by
  classical
  unfold discreteDeriv torusPhase
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  -- Evaluate inner sum ∑_{T ⊆ S} (-1)^{|S| - |T|} (if ∀ i ∈ U, setTrue x T i = true then η U else 0)
  have hcond : ∀ T ∈ S.powerset,
      (∀ i ∈ U.1, setTrue x T i = true) ↔ (S ∩ U.1 ⊆ T ∧ ∀ i ∈ U.1 \ S, x i = true) := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    constructor
    · intro hall
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hiS : i ∈ S := (Finset.mem_inter.mp hi).1
        have hiU : i ∈ U.1 := (Finset.mem_inter.mp hi).2
        have hst := hall i hiU
        unfold setTrue at hst
        by_contra hnot
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), hx i hiS] at hst
        exact Bool.noConfusion hst
      · have hiU : i ∈ U.1 := (Finset.mem_sdiff.mp hi).1
        have hiNotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hst := hall i hiU
        unfold setTrue at hst
        have hiNotT : i ∉ T := fun ht => hiNotS (hTS ht)
        rwa [ite_eq_right_iff.mpr (fun h => absurd h hiNotT)] at hst
    · rintro ⟨hsub, hout⟩ i hiU
      unfold setTrue
      by_cases hiS : i ∈ S
      · have hiT : i ∈ T := hsub (Finset.mem_inter.mpr ⟨hiS, hiU⟩)
        simp [hiT]
      · have hiNotT : i ∉ T := fun ht => hiS (hTS ht)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hiNotT)]
        exact hout i (Finset.mem_sdiff.mpr ⟨hiU, hiS⟩)
  by_cases hout : ∀ i ∈ U.1 \ S, x i = true
  · by_cases hSU : S ⊆ U.1
    · -- S ⊆ U, so S ∩ U = S, only T = S survives!
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hSU, hout⟩ h)]
      have hterm : ∀ T ∈ S.powerset,
          (-1 : ℝ) ^ (S.card - T.card) *
            (if ∀ i ∈ U.1, setTrue x T i = true then η U else 0) =
          if T = S then η U else 0 := by
        intro T hT
        rw [ite_congr (propext (hcond T hT)) (fun _ => rfl) (fun _ => rfl)]
        have hinter : S ∩ U.1 = S := Finset.inter_eq_left.mpr hSU
        rw [hinter]
        by_cases hTS_eq : T = S
        · subst hTS_eq; simp only [Nat.sub_self, pow_zero, one_mul, Finset.Subset.rfl, true_and, ite_true]; exact ite_eq_left_iff.mpr (fun h => absurd hout h)
        · have hnot : ¬ S ⊆ T := fun hsub =>
            hTS_eq (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) hsub)
          simp [hnot, hTS_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
    · -- S ⊄ U, so S  U is nonempty and alternating sum over W ⊆ S  U vanishes!
      simp only [hSU, false_and, ite_false]
      have hne : (S \ U.1).Nonempty := Finset.sdiff_nonempty.mpr hSU
      obtain ⟨j, hj⟩ := hne
      have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
      have hjNotU : j ∉ U.1 := (Finset.mem_sdiff.mp hj).2
      -- Pair T with T Δ {j} (inserting/erasing j flips sign and preserves S ∩ U ⊆ T)
      let f : Finset (Fin n) → ℝ := fun T =>
        (-1 : ℝ) ^ (S.card - T.card) * (if ∀ i ∈ U.1, setTrue x T i = true then η U else 0)
      have hpart : S.powerset =
          (S.powerset.filter (fun T => j ∈ T)) ∪ (S.powerset.filter (fun T => j ∉ T)) := by
        ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.powerset.filter (fun T => j ∈ T))
          (S.powerset.filter (fun T => j ∉ T)) := by
        rw [Finset.disjoint_left]; intro T h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      show ∑ T ∈ S.powerset, f T = 0
      rw [hpart, Finset.sum_union hdisj]
      have hbij : ∑ T ∈ S.powerset.filter (fun T => j ∈ T), f T =
          -(∑ T ∈ S.powerset.filter (fun T => j ∉ T), f T) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun T _ => T.erase j) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
          exact ⟨(Finset.erase_subset j T).trans hT.1, Finset.notMem_erase j T⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 := (Finset.mem_filter.mp hT₁).2
          have h2 := (Finset.mem_filter.mp hT₂).2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT
          refine ⟨insert j T, ?_, Finset.erase_insert hT.2⟩
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset hjS hT.1, Finset.mem_insert_self j T⟩
        · intro T hT
          have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hjT : j ∈ T := (Finset.mem_filter.mp hT).2
          have hcard_le : T.card ≤ S.card := Finset.card_le_card hTS
          have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hjT⟩
          have hcard_er : (T.erase j).card = T.card - 1 := Finset.card_erase_of_mem hjT
          have hsub_eq : S.card - (T.erase j).card = (S.card - T.card) + 1 := by omega
          have hcond_eq : (∀ i ∈ U.1, setTrue x T i = true) ↔
              (∀ i ∈ U.1, setTrue x (T.erase j) i = true) := by
            constructor <;> intro hall i hiU
            · have hi_ne : i ≠ j := fun heq => hjNotU (heq ▸ hiU)
              have hst := hall i hiU
              unfold setTrue at hst ⊢
              simpa [Finset.mem_erase, hi_ne] using hst
            · have hi_ne : i ≠ j := fun heq => hjNotU (heq ▸ hiU)
              have hst := hall i hiU
              unfold setTrue at hst ⊢
              simpa [Finset.mem_erase, hi_ne] using hst
          dsimp [f]
          rw [hsub_eq, pow_succ, ite_congr (propext hcond_eq) (fun _ => rfl) (fun _ => rfl)]
          ring
      linarith
  · simp only [hout, and_false, ite_false]
    apply Finset.sum_eq_zero
    intro T hT
    have hfalse : ¬ (∀ i ∈ U.1, setTrue x T i = true) := fun hall =>
      hout ((hcond T hT).mp hall).2
    simp [hfalse]

/-- Pigeonhole + Cauchy–Schwarz bound on `discreteDeriv`: for any `S : Finset (Fin n)`,
    there exists `x : Cube n` vanishing on `S` such that
    `distZ(Δ_S ψ_η(x)) ≤ 2^{|S| - n/2} · √(torusEnergy η)`. -/
lemma exists_distZ_discreteDeriv_le {n k : ℕ} (η : SubsetsLe n k → ℝ) (S : Finset (Fin n)) :
    ∃ x : Cube n, (∀ i ∈ S, x i = false) ∧
      distZ (discreteDeriv η S x) ≤
        (2 : ℝ) ^ ((S.card : ℝ) - (n : ℝ) / 2) * Real.sqrt (torusEnergy η) := by
  classical
  let F : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = false)
  have hF_card : F.card = 2 ^ (n - S.card) := by
    let e : {x : Cube n // ∀ i ∈ S, x i = false} ≃ ({i : Fin n // i ∉ S} → Bool) :=
      { toFun := fun x i => x.1 i.1
        invFun := fun g => ⟨fun i => if h : i ∈ S then false else g ⟨i, h⟩,
          fun i hi => by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext i
          by_cases hi : i ∈ S
          · simp [hi, hx i hi]
          · simp [hi]
        right_inv := fun g => by funext ⟨i, hi⟩; simp [hi] }
    have h1 : F.card = Fintype.card {x : Cube n // ∀ i ∈ S, x i = false} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
    have hcomp : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hcomp]
  have hF_pos : 0 < F.card := by rw [hF_card]; exact Nat.two_pow_pos _
  -- Partition of Cube n into F × S.powerset via setTrue
  have hpart_sum : ∑ x ∈ F, ∑ T ∈ S.powerset, (distZ (torusPhase η (setTrue x T))) ^ 2 =
      torusEnergy η := by
    unfold torusEnergy
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => setTrue p.1 p.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨x₁, T₁⟩ h₁ ⟨x₂, T₂⟩ h₂ heq
      have hx₁ : ∀ i ∈ S, x₁ i = false := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
      have hx₂ : ∀ i ∈ S, x₂ i = false := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
      have hT₁ : T₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_product.mp h₁).2
      have hT₂ : T₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_product.mp h₂).2
      have hTeq : T₁ = T₂ := by
        ext i
        by_cases hiS : i ∈ S
        · have hval := congrFun heq i
          dsimp [setTrue] at hval
          rw [hx₁ i hiS, hx₂ i hiS] at hval
          by_cases h1i : i ∈ T₁ <;> by_cases h2i : i ∈ T₂ <;> simp_all
        · exact ⟨fun h => absurd (hT₁ h) hiS, fun h => absurd (hT₂ h) hiS⟩
      have hxeq : x₁ = x₂ := by
        funext i
        by_cases hiS : i ∈ S
        · rw [hx₁ i hiS, hx₂ i hiS]
        · have hval := congrFun heq i
          unfold setTrue at hval
          have h1n : i ∉ T₁ := fun h => hiS (hT₁ h)
          have h2n : i ∉ T₂ := fun h => hiS (hT₂ h)
          simpa [h1n, h2n] using hval
      exact Prod.ext hxeq hTeq
    · intro y _
      let x : Cube n := fun i => if i ∈ S then false else y i
      let T : Finset (Fin n) := S.filter (fun i => y i = true)
      refine ⟨(x, T), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp [x, hi]
      · funext i
        dsimp [setTrue, x, T]
        by_cases hiS : i ∈ S
        · simp only [Finset.mem_filter, hiS, true_and, ite_true]
          cases y i <;> simp
        · simp [Finset.mem_filter, hiS]
    · intro _ _; rfl
  -- Cauchy-Schwarz per subcube x ∈ F
  have hcs : ∀ x ∈ F, (distZ (discreteDeriv η S x)) ^ 2 ≤
      (2 : ℝ) ^ S.card * ∑ T ∈ S.powerset, (distZ (torusPhase η (setTrue x T))) ^ 2 := by
    intro x _
    have htri : distZ (discreteDeriv η S x) ≤
        ∑ T ∈ S.powerset, distZ (torusPhase η (setTrue x T)) := by
      unfold discreteDeriv
      calc distZ (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * torusPhase η (setTrue x T))
          ≤ ∑ T ∈ S.powerset, distZ ((-1 : ℝ) ^ (S.card - T.card) * torusPhase η (setTrue x T)) :=
            distZ_sum_le _ _
        _ = ∑ T ∈ S.powerset, distZ (torusPhase η (setTrue x T)) := by
            apply Finset.sum_congr rfl
            intro T _
            rcases Nat.even_or_odd (S.card - T.card) with he | ho
            · simp [he.neg_one_pow]
            · simp [ho.neg_one_pow, distZ_neg]
    have hsq : (∑ T ∈ S.powerset, distZ (torusPhase η (setTrue x T))) ^ 2 ≤
        (S.powerset.card : ℝ) * ∑ T ∈ S.powerset, (distZ (torusPhase η (setTrue x T))) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S.powerset (fun _ => (1 : ℝ))
        (fun T => distZ (torusPhase η (setTrue x T)))
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat] at hsq
    calc (distZ (discreteDeriv η S x)) ^ 2
        ≤ (∑ T ∈ S.powerset, distZ (torusPhase η (setTrue x T))) ^ 2 :=
          pow_le_pow_left₀ (distZ_nonneg _) htri 2
      _ ≤ (2 : ℝ) ^ S.card * ∑ T ∈ S.powerset, (distZ (torusPhase η (setTrue x T))) ^ 2 := hsq
  have hsum_le : ∑ x ∈ F, (distZ (discreteDeriv η S x)) ^ 2 ≤ (2 : ℝ) ^ S.card * torusEnergy η := by
    calc ∑ x ∈ F, (distZ (discreteDeriv η S x)) ^ 2
        ≤ ∑ x ∈ F, (2 : ℝ) ^ S.card * ∑ T ∈ S.powerset, (distZ (torusPhase η (setTrue x T))) ^ 2 :=
          Finset.sum_le_sum hcs
      _ = (2 : ℝ) ^ S.card * ∑ x ∈ F, ∑ T ∈ S.powerset, (distZ (torusPhase η (setTrue x T))) ^ 2 := by
          rw [Finset.mul_sum]
      _ = (2 : ℝ) ^ S.card * torusEnergy η := by rw [hpart_sum]
  -- Pigeonhole: ∃ x ∈ F with distZ(Δ_S ψ_η(x))² ≤ (2^|S| / |F|) * torusEnergy η
  have hex : ∃ x ∈ F, (distZ (discreteDeriv η S x)) ^ 2 ≤
      ((2 : ℝ) ^ S.card / (F.card : ℝ)) * torusEnergy η := by
    by_contra hall
    push Not at hall
    have hstrict : (F.card : ℝ) * (((2 : ℝ) ^ S.card / (F.card : ℝ)) * torusEnergy η) <
        ∑ x ∈ F, (distZ (discreteDeriv η S x)) ^ 2 := by
      have := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hF_pos) hall
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
    have heq : (F.card : ℝ) * (((2 : ℝ) ^ S.card / (F.card : ℝ)) * torusEnergy η) =
        (2 : ℝ) ^ S.card * torusEnergy η := by field_simp [hF_ne]
    linarith
  obtain ⟨x, hxF, hxle⟩ := hex
  refine ⟨x, (Finset.mem_filter.mp hxF).2, ?_⟩
  have hS_le_n : S.card ≤ n := by
    calc S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hratio : (2 : ℝ) ^ S.card / (F.card : ℝ) = ((2 : ℝ) ^ ((S.card : ℝ) - (n : ℝ) / 2)) ^ 2 := by
    rw [hF_card, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) S.card, ← Real.rpow_natCast (2 : ℝ) (n - S.card),
        ← Real.rpow_sub (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
        ← Real.rpow_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub hS_le_n]
    push_cast; ring
  rw [hratio] at hxle
  have hsqrt := Real.sqrt_le_sqrt hxle
  rw [Real.sqrt_sq (distZ_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- Number of subsets `U ⊆ Fin n` of size `r + t` containing a fixed `S` of size `r` is at most `n^t`. -/
lemma card_superset_of_card_le {n r t : ℕ} (S : Finset (Fin n)) (hS : S.card = r) :
    ((Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U ∧ U.card = r + t)).card : ℝ) ≤
      (n : ℝ) ^ t := by
  classical
  have hcard : (Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U ∧ U.card = r + t)).card =
      Nat.choose (n - r) t := by
    have hbij : (Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U ∧ U.card = r + t)).card =
        (Finset.powersetCard t (Finset.univ \ S)).card := by
      refine Finset.card_bij (fun U _ => U \ S) ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hU.1, hU.2, hS]; omega
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 := (Finset.mem_filter.mp hU₁).2.1
        have h2 := (Finset.mem_filter.mp hU₂).2.1
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro W hW
        rw [Finset.mem_powersetCard] at hW
        refine ⟨S ∪ W, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hdisj : Disjoint S W := by
            rw [Finset.disjoint_left]; intro i hiS hiW
            exact (Finset.mem_sdiff.mp (hW.1 hiW)).2 hiS
          exact ⟨Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdisj, hS, hW.2]⟩
        · have hdisj : Disjoint S W := by
            rw [Finset.disjoint_left]; intro i hiS hiW
            exact (Finset.mem_sdiff.mp (hW.1 hiW)).2 hiS
          rw [Finset.union_sdiff_cancel_left hdisj]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hS]
  rw [hcard]
  have hnat : Nat.choose (n - r) t ≤ n ^ t := by
    have hle1 : Nat.choose (n - r) t ≤ Nat.choose n t := Nat.choose_le_choose t (Nat.sub_le n r)
    have hle2 : ((Nat.choose n t : ℕ) : ℝ) ≤ ((n ^ t : ℕ) : ℝ) := by
      have h1 : (Nat.choose n t : ℝ) ≤ (n : ℝ) ^ t / (t.factorial : ℝ) := Nat.choose_le_pow_div t n
      have hfac : (1 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
      have h2 : (n : ℝ) ^ t / (t.factorial : ℝ) ≤ (n : ℝ) ^ t := div_le_self (by positivity) hfac
      exact_mod_cast h1.trans h2
    exact hle1.trans (by exact_mod_cast hle2)
  exact_mod_cast hnat

/-- **Downward-Induction Coordinate Bound** (proved outright):
    For any `η ∈ torusCube n k` and any `S : SubsetsLe n k`,
    `|η S| ≤ (3 n + 3)^{k - |S|} · 2^{k - n/2} · √(torusEnergy η)`. -/
theorem abs_eta_le_of_torusEnergy {n k : ℕ} {η : SubsetsLe n k → ℝ} (hη : η ∈ torusCube n k)
    (S : SubsetsLe n k) :
    |η S| ≤ (3 * (n : ℝ) + 3) ^ (k - S.1.card) *
      (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) * Real.sqrt (torusEnergy η) := by
  classical
  -- Strong induction on j = k - S.1.card
  generalize hj : k - S.1.card = j
  induction j using Nat.strong_induction_on generalizing S with
  | _ j ih =>
    obtain ⟨x, hxF, hxle⟩ := exists_distZ_discreteDeriv_le η S.1
    have hη_abs : |η S| ≤ 1 / 2 := by
      have hmem : η S ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := hη S (Set.mem_univ S)
      exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    have hdist_eq : distZ (η S) = |η S| := distZ_eq_abs_of_abs_le_half hη_abs
    -- Express η S = discreteDeriv η S x - ∑_{U ⊃ S, U \ S ⊆ pos(x)} η U
    have hderiv := discreteDeriv_eq_sum_superset η S.1 x hxF
    let rest : Finset (SubsetsLe n k) :=
      Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊂ U.1 ∧ ∀ i ∈ U.1 \ S.1, x i = true)
    have hsplit : discreteDeriv η S.1 x = η S + ∑ U ∈ rest, η U := by
      rw [hderiv, ← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
      have hS_term : (if S.1 ⊆ S.1 ∧ ∀ i ∈ S.1 \ S.1, x i = true then η S else 0) = η S := by
        simp
      rw [hS_term]
      congr 1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext U
      simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hne, hsub, hout⟩
        exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hne (Subtype.ext heq.symm)⟩, hout⟩
      · rintro ⟨hssub, hout⟩
        exact ⟨fun heq => (Finset.ssubset_iff_subset_ne.mp hssub).2 (congrArg Subtype.val heq).symm,
          hssub.subset, hout⟩
    have hη_eq : η S = discreteDeriv η S.1 x + -(∑ U ∈ rest, η U) := by linarith
    have htri : |η S| ≤ distZ (discreteDeriv η S.1 x) + ∑ U ∈ rest, |η U| := by
      rw [← hdist_eq, hη_eq]
      calc distZ (discreteDeriv η S.1 x + -(∑ U ∈ rest, η U))
          ≤ distZ (discreteDeriv η S.1 x) + distZ (-(∑ U ∈ rest, η U)) := distZ_add_le _ _
        _ = distZ (discreteDeriv η S.1 x) + distZ (∑ U ∈ rest, η U) := by rw [distZ_neg]
        _ ≤ distZ (discreteDeriv η S.1 x) + ∑ U ∈ rest, distZ (η U) := by
            linarith [distZ_sum_le rest (fun U => η U)]
        _ ≤ distZ (discreteDeriv η S.1 x) + ∑ U ∈ rest, |η U| := by
            linarith [Finset.sum_le_sum (s := rest) (fun U _ => distZ_le_abs (η U))]
    have hbase : distZ (discreteDeriv η S.1 x) ≤
        (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) * Real.sqrt (torusEnergy η) := by
      have hpow : (2 : ℝ) ^ ((S.1.card : ℝ) - (n : ℝ) / 2) ≤ (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (S.1.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr S.2
        linarith
      exact hxle.trans (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
    rcases j with _ | j'
    · -- Base case j = 0 (S.card = k): rest is empty!
      have hrest_empty : rest = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro U hU
        have hssub : S.1 ⊂ U.1 := (Finset.mem_filter.mp hU).2.1
        have hlt : S.1.card < U.1.card := Finset.card_lt_card hssub
        have hUk : U.1.card ≤ k := U.2
        have hSk : S.1.card = k := by have := S.2; omega
        omega
      rw [hrest_empty, Finset.sum_empty, add_zero] at htri
      simpa using htri.trans hbase
    · -- Inductive step j = j' + 1 ≥ 1
      set C : ℝ := (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) * Real.sqrt (torusEnergy η)
      have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      -- Partition rest by t = U.card - S.card ∈ {1, ..., j' + 1}
      have hrest_le : ∑ U ∈ rest, |η U| ≤
          ∑ t ∈ Finset.Icc 1 (j' + 1),
            (n : ℝ) ^ t * ((3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C) := by
        have hsub_rest : rest ⊆ (Finset.Icc 1 (j' + 1)).biUnion
            (fun t => Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t)) := by
          intro U hU
          have hssub : S.1 ⊂ U.1 := (Finset.mem_filter.mp hU).2.1
          have hlt : S.1.card < U.1.card := Finset.card_lt_card hssub
          have hUk : U.1.card ≤ k := U.2
          rw [Finset.mem_biUnion]
          refine ⟨U.1.card - S.1.card, ?_, ?_⟩
          · simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hssub.subset, by omega⟩
        calc ∑ U ∈ rest, |η U|
            ≤ ∑ U ∈ (Finset.Icc 1 (j' + 1)).biUnion
                (fun t => Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t)),
                |η U| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_rest (fun _ _ _ => abs_nonneg _)
          _ = ∑ t ∈ Finset.Icc 1 (j' + 1),
                ∑ U ∈ Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t),
                  |η U| := by
              refine Finset.sum_biUnion ?_
              intro t₁ _ t₂ _ hne
              dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro U h1 h2
              have hc1 := (Finset.mem_filter.mp h1).2.2
              have hc2 := (Finset.mem_filter.mp h2).2.2
              exact hne (by omega)
          _ ≤ ∑ t ∈ Finset.Icc 1 (j' + 1),
                (n : ℝ) ^ t * ((3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C) := by
              apply Finset.sum_le_sum
              intro t ht
              have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
              have htle : t ≤ j' + 1 := (Finset.mem_Icc.mp ht).2
              have hterm_le : ∀ U ∈ Finset.univ.filter (fun U : SubsetsLe n k =>
                  S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t),
                  |η U| ≤ (3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C := by
                intro U hU
                have hUc : U.1.card = S.1.card + t := (Finset.mem_filter.mp hU).2.2
                have hm_eq : k - U.1.card = j' + 1 - t := by omega
                have hlt_j : k - U.1.card < j' + 1 := by omega
                have hih := ih (k - U.1.card) hlt_j U rfl
                rw [hm_eq] at hih
                simpa [C, mul_assoc] using hih
              have hcard_le : ((Finset.univ.filter (fun U : SubsetsLe n k =>
                  S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t)).card : ℝ) ≤ (n : ℝ) ^ t := by
                have hinj : (Finset.univ.filter (fun U : SubsetsLe n k =>
                    S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t)).card ≤
                    (Finset.univ.filter (fun U : Finset (Fin n) =>
                      S.1 ⊆ U ∧ U.card = S.1.card + t)).card := by
                  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
                  · intro U hU
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
                    exact hU
                  · intro U₁ _ U₂ _ h; exact Subtype.ext h
                exact (Nat.cast_le.mpr hinj).trans (card_superset_of_card_le S.1 rfl)
              calc ∑ U ∈ Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t), |η U|
                  ≤ ∑ _U ∈ Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t),
                      ((3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C) := Finset.sum_le_sum hterm_le
                _ = ((Finset.univ.filter (fun U : SubsetsLe n k => S.1 ⊆ U.1 ∧ U.1.card = S.1.card + t)).card : ℝ) *
                      ((3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (n : ℝ) ^ t * ((3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C) :=
                      mul_le_mul_of_nonneg_right hcard_le (by positivity)
      -- Geometric sum bound: 1 + ∑_{t=1}^{j'+1} n^t (3n+3)^{j'+1-t} ≤ (3n+3)^{j'+1}
      have hgeom : 1 + ∑ t ∈ Finset.Icc 1 (j' + 1),
          (n : ℝ) ^ t * (3 * (n : ℝ) + 3) ^ (j' + 1 - t) ≤ (3 * (n : ℝ) + 3) ^ (j' + 1) := by
        set B : ℝ := 3 * (n : ℝ) + 3
        have hB_pos : 0 < B := by positivity
        have h3n : 3 * (n : ℝ) ≤ B := by dsimp [B]; linarith
        have hratio_le : ∀ t ∈ Finset.Icc 1 (j' + 1),
            (n : ℝ) ^ t * B ^ (j' + 1 - t) ≤ (1 / 3 : ℝ) ^ t * B ^ (j' + 1) := by
          intro t ht
          have htle : t ≤ j' + 1 := (Finset.mem_Icc.mp ht).2
          have hsplitB : B ^ (j' + 1) = B ^ t * B ^ (j' + 1 - t) := by
            rw [← pow_add, Nat.add_sub_of_le htle]
          rw [hsplitB, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : (n : ℝ) ≤ (1 / 3 : ℝ) * B := by linarith
          calc (n : ℝ) ^ t ≤ ((1 / 3 : ℝ) * B) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 t
            _ = (1 / 3 : ℝ) ^ t * B ^ t := mul_pow _ _ _
        have hsum_geo : ∑ t ∈ Finset.Icc 1 (j' + 1), (1 / 3 : ℝ) ^ t ≤ 1 / 2 := by
          have hge : ∀ m : ℕ, ∑ t ∈ Finset.Icc 1 m, (1 / 3 : ℝ) ^ t ≤ 1 / 2 * (1 - (1 / 3 : ℝ) ^ m) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
              rw [hIcc, Finset.sum_insert hnot, pow_succ]
              linarith
          have h1 := hge (j' + 1)
          have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (j' + 1) := by positivity
          linarith
        have hB1 : 3 ≤ B ^ (j' + 1) := by
          have h3B : (3 : ℝ) ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
          calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ (j' + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j')
            _ ≤ B ^ (j' + 1) := pow_le_pow_left₀ (by norm_num) h3B (j' + 1)
        calc 1 + ∑ t ∈ Finset.Icc 1 (j' + 1), (n : ℝ) ^ t * B ^ (j' + 1 - t)
            ≤ 1 + ∑ t ∈ Finset.Icc 1 (j' + 1), (1 / 3 : ℝ) ^ t * B ^ (j' + 1) := by
              linarith [Finset.sum_le_sum hratio_le]
          _ = 1 + (∑ t ∈ Finset.Icc 1 (j' + 1), (1 / 3 : ℝ) ^ t) * B ^ (j' + 1) := by
              rw [← Finset.sum_mul]
          _ ≤ 1 + (1 / 2) * B ^ (j' + 1) := by
              have := mul_le_mul_of_nonneg_right hsum_geo (by positivity : (0 : ℝ) ≤ B ^ (j' + 1))
              linarith
          _ ≤ B ^ (j' + 1) := by linarith
      calc |η S| ≤ distZ (discreteDeriv η S.1 x) + ∑ U ∈ rest, |η U| := htri
        _ ≤ C + ∑ t ∈ Finset.Icc 1 (j' + 1),
              (n : ℝ) ^ t * ((3 * (n : ℝ) + 3) ^ (j' + 1 - t) * C) := add_le_add hbase hrest_le
        _ = (1 + ∑ t ∈ Finset.Icc 1 (j' + 1),
              (n : ℝ) ^ t * (3 * (n : ℝ) + 3) ^ (j' + 1 - t)) * C := by
              rw [add_mul, one_mul, Finset.sum_mul]
              congr 1; apply Finset.sum_congr rfl; intro t _; ring
        _ ≤ (3 * (n : ℝ) + 3) ^ (j' + 1) * C := mul_le_mul_of_nonneg_right hgeom hC_nn
        _ = (3 * (n : ℝ) + 3) ^ (j' + 1) * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
              Real.sqrt (torusEnergy η) := by dsimp [C]; ring

/-- **Vanishing of `nearMinorArc`** (proved outright):
    Whenever `m_{n,k} · (3n + 3)^k · 2^{k - n/2} · √(max ((log 2 / π²) A_{n,k}) 0) ≤ 1/2`,
    `nearMinorArc n k = ∅`. -/
theorem nearMinorArc_eq_empty_of_small {n k : ℕ}
    (hsmall : (m_nd n k : ℝ) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
      Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) ≤ 1 / 2) :
    nearMinorArc n k = ∅ := by
  ext η
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hη
  have hη_minor : η ∈ minorArc n k := hη.1
  have hη_cube : η ∈ torusCube n k := hη_minor.1
  have hη_not_major : η ∉ majorArc n k := hη_minor.2
  have hE_lt : torusEnergy η < (Real.log 2 / Real.pi ^ 2) * A_nd n k := by
    by_contra hge
    push Not at hge
    exact hη.2 ⟨hη_minor, hge⟩
  have hsqrt_le : Real.sqrt (torusEnergy η) ≤
      Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) :=
    Real.sqrt_le_sqrt (hE_lt.le.trans (le_max_left _ _))
  -- Show ∀ x, |torusPhase η x| ≤ 1 / 2, contradicting hη_not_major
  apply hη_not_major
  refine ⟨hη_cube, fun x => ?_⟩
  unfold torusPhase
  have hsum_le : |∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0| ≤
      ∑ S : SubsetsLe n k, |η S| := by
    calc |∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0|
        ≤ ∑ S : SubsetsLe n k, |if ∀ i ∈ S.1, x i = true then η S else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : SubsetsLe n k, |η S| := by
          apply Finset.sum_le_sum; intro S _
          split_ifs <;> simp [abs_nonneg]
  have heach : ∀ S : SubsetsLe n k,
      |η S| ≤ (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
        Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) := by
    intro S
    have h1 := abs_eta_le_of_torusEnergy hη_cube S
    have hpow : (3 * (n : ℝ) + 3) ^ (k - S.1.card) ≤ (3 * (n : ℝ) + 3) ^ k :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.sub_le k S.1.card)
    calc |η S|
        ≤ (3 * (n : ℝ) + 3) ^ (k - S.1.card) * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
            Real.sqrt (torusEnergy η) := h1
      _ ≤ (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
            Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) := by
          refine mul_le_mul ?_ hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hcard : (Fintype.card (SubsetsLe n k) : ℝ) = (m_nd n k : ℝ) := by
    rw [Fintype.card_subtype, card_subsets_le]
  calc |∑ S : SubsetsLe n k, if ∀ i ∈ S.1, x i = true then η S else 0|
      ≤ ∑ S : SubsetsLe n k, |η S| := hsum_le
    _ ≤ ∑ _S : SubsetsLe n k, ((3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
          Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0)) :=
        Finset.sum_le_sum (fun S _ => heach S)
    _ = (m_nd n k : ℝ) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
          Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    _ ≤ 1 / 2 := hsmall

/-! ## Section 3: Unconditional Approximation-Profile Lower Bounds for `d(n) = o(n / log n)` -/

/-- Crude polynomial upper bound `m_{n, k} ≤ (n + 1)^(k + 1)`. -/
lemma m_nd_le_pow (n k : ℕ) : (m_nd n k : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hm : m_nd 0 k = 1 := by
      unfold m_nd
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
    rw [hm]; norm_num
  have hnat : m_nd n k ≤ (k + 1) * n ^ k := by
    unfold m_nd
    calc ∑ j ∈ Finset.range (k + 1), Nat.choose n j
        ≤ ∑ _j ∈ Finset.range (k + 1), n ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch : Nat.choose n j ≤ n ^ j := by
            have h1 : (Nat.choose n j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
            have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
            have h2 : (n : ℝ) ^ j / (j.factorial : ℝ) ≤ (n : ℝ) ^ j := div_le_self (by positivity) hfac
            exact_mod_cast h1.trans h2
          exact hch.trans (Nat.pow_le_pow_right hn_pos hjk)
      _ = (k + 1) * n ^ k := by simp
  have hk_le : k ≤ n ∨ n < k := le_or_gt k n
  rcases hk_le with hkn | hnk
  · have h1 : (k + 1) * n ^ k ≤ (n + 1) ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ n) k)
    exact_mod_cast hnat.trans h1
  · have h2 : m_nd n k ≤ 2 ^ n := by
      have hsub : m_nd n k = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := rfl
      rw [hsub, ← Nat.sum_range_choose n]
      have hsplit : Finset.range (n + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
      have hzero : ∀ j ∈ Finset.range (k + 1), j ∉ Finset.range (n + 1) → Nat.choose n j = 0 := by
        intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [← Finset.sum_subset hsplit hzero]
    have hpow : 2 ^ n ≤ (n + 1) ^ (k + 1) := by
      rcases n with _ | n'
      · simp
      · calc 2 ^ (n' + 1) ≤ (n' + 2) ^ (n' + 1) := Nat.pow_le_pow_left (by omega) _
          _ ≤ (n' + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h2.trans hpow

/-- **Unconditional Chow Collision Bound for `d(n) = o(n / log n)`** (zero external hypotheses!):
    If `((d n + 1) * log (n + 2)) / n → 0`, then eventually
    `Pr(C_{d(n)+1}(f) = C_{d(n)+1}(g)) ≤ 2 · 2^{-A_{n, d(n)+1}}`. -/
theorem collisionProb_le_two_mul_rpow_of_log_regime {d : ℕ → ℕ}
    (hd : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ))
      atTop (nhds 0)) :
    ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) / ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        2 * (2 : ℝ) ^ (-A_nd n (d n + 1)) := by
  -- Show the smallness quantity in nearMinorArc_eq_empty_of_small tends to 0
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      (m_nd n (d n + 1) : ℝ) * (3 * (n : ℝ) + 3) ^ (d n + 1) *
        (2 : ℝ) ^ (((d n + 1 : ℕ) : ℝ) - (n : ℝ) / 2) *
        Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n (d n + 1)) 0) ≤ 1 / 2 := by
    -- Take logs: upper bound by exp(4 * (d n + 1) * log (3n + 3) + (d n + 1) * log 2 + log (n + 2) - (log 2 / 2) * n)
    have hlog_div : Tendsto (fun n : ℕ =>
        ((d n + 1 : ℕ) : ℝ) * Real.log (3 * (n : ℝ) + 3) / (n : ℝ)) atTop (nhds 0) := by
      have hratio : ∀ᶠ n : ℕ in atTop,
          Real.log (3 * (n : ℝ) + 3) ≤ 3 * Real.log ((n : ℝ) + 2) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hle : 3 * (n : ℝ) + 3 ≤ ((n : ℝ) + 2) ^ 3 := by
          have h2 : 3 * (n : ℝ) + 3 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
          have h3 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 3 := by
            have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
            nlinarith [sq_nonneg ((n : ℝ) + 2)]
          exact h2.trans h3
        calc Real.log (3 * (n : ℝ) + 3) ≤ Real.log (((n : ℝ) + 2) ^ 3) :=
              Real.log_le_log (by positivity) hle
          _ = 3 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hd.const_mul 3) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have : (1 : ℝ) ≤ 3 * (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)) (Nat.cast_nonneg _)
      · filter_upwards [hratio, Filter.eventually_ge_atTop 1] with n hle hn
        have hcast : 3 * ((((d n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / (n : ℝ)) =
            ((d n + 1 : ℕ) : ℝ) * (3 * Real.log ((n : ℝ) + 2)) / (n : ℝ) := by push_cast; ring
        rw [hcast]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hd_div : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
      · filter_upwards with n; positivity
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          linarith [Real.exp_one_lt_d9]
        calc ((d n + 1 : ℕ) : ℝ) / (n : ℝ)
            = ((d n + 1 : ℕ) : ℝ) * 1 / (n : ℝ) := by rw [mul_one]
          _ ≤ ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hlogn_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
      · filter_upwards with n
        exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.cast_nonneg _)
      · filter_upwards with n
        have h1 : (1 : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (d n)
        have hln_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        calc Real.log ((n : ℝ) + 2) / (n : ℝ)
            = 1 * Real.log ((n : ℝ) + 2) / (n : ℝ) := by rw [one_mul]
          _ ≤ ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hln_nn) (Nat.cast_nonneg _)
    -- Eventually the exponent divided by n is ≤ -log 2 / 4
    have hcomb : Tendsto (fun n : ℕ =>
        4 * (((d n + 1 : ℕ) : ℝ) * Real.log (3 * (n : ℝ) + 3) / (n : ℝ)) +
        Real.log 2 * (((d n + 1 : ℕ) : ℝ) / (n : ℝ)) +
        3 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (nhds 0) := by
      simpa using ((hlog_div.const_mul 4).add (hd_div.const_mul (Real.log 2))).add (hlogn_div.const_mul 3)
    have hlt_c : ∀ᶠ n : ℕ in atTop,
        4 * (((d n + 1 : ℕ) : ℝ) * Real.log (3 * (n : ℝ) + 3) / (n : ℝ)) +
        Real.log 2 * (((d n + 1 : ℕ) : ℝ) / (n : ℝ)) +
        3 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) < Real.log 2 / 4 :=
      hcomb.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hlt_c, Filter.eventually_ge_atTop 20] with n hlt hn20
    set k := d n + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) + 3 := by positivity
    have hm_le : (m_nd n k : ℝ) ≤ (3 * (n : ℝ) + 3) ^ (k + 1) := by
      calc (m_nd n k : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) := m_nd_le_pow n k
        _ ≤ (3 * (n : ℝ) + 3) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hA_le : max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0 ≤ (n : ℝ) * (m_nd n k : ℝ) := by
      apply max_le _ (by positivity)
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
      · calc (Real.log 2 / Real.pi ^ 2) * A_nd n k ≤ 1 * A_nd n k :=
              mul_le_mul_of_nonneg_right hconst_le hAnn
          _ = A_nd n k := one_mul _
          _ ≤ (n : ℝ) * (m_nd n k : ℝ) := hA_crude
      · have : (Real.log 2 / Real.pi ^ 2) * A_nd n k ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hAneg.le
        exact this.trans (by positivity)
    have hsqrt_crude : Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) ≤
        ((n : ℝ) + 2) * (3 * (n : ℝ) + 3) ^ (k + 1) := by
      have h1 : Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) ≤
          Real.sqrt ((n : ℝ) * (3 * (n : ℝ) + 3) ^ (k + 1)) :=
        Real.sqrt_le_sqrt (hA_le.trans (mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg _)))
      have h2 : (n : ℝ) * (3 * (n : ℝ) + 3) ^ (k + 1) ≤
          (((n : ℝ) + 2) * (3 * (n : ℝ) + 3) ^ (k + 1)) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (3 * (n : ℝ) + 3) ^ (k + 1) := one_le_pow₀ (by linarith)
        have hge2 : (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
        rw [mul_pow, sq ((3 * (n : ℝ) + 3) ^ (k + 1))]
        have hpos : (0 : ℝ) ≤ (3 * (n : ℝ) + 3) ^ (k + 1) := by positivity
        have hsq : (3 * (n : ℝ) + 3) ^ (k + 1) ≤ (3 * (n : ℝ) + 3) ^ (k + 1) * (3 * (n : ℝ) + 3) ^ (k + 1) :=
          le_mul_of_one_le_right hpos hge1
        exact mul_le_mul hge2 hsq hpos (sq_nonneg _)
      exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity)))
    have hprod_le : (m_nd n k : ℝ) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
        Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0) ≤
        Real.exp (4 * (k : ℝ) * Real.log (3 * (n : ℝ) + 3) + (k : ℝ) * Real.log 2 +
          3 * Real.log ((n : ℝ) + 2) - (Real.log 2 / 2) * (n : ℝ)) := by
      have h3n_le_pow : (3 * (n : ℝ) + 3) ^ (3 * k + 2) * ((n : ℝ) + 2) *
          (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) ≤
          Real.exp (4 * (k : ℝ) * Real.log (3 * (n : ℝ) + 3) + (k : ℝ) * Real.log 2 +
            3 * Real.log ((n : ℝ) + 2) - (Real.log 2 / 2) * (n : ℝ)) := by
        have hlhs_pos : 0 < (3 * (n : ℝ) + 3) ^ (3 * k + 2) * ((n : ℝ) + 2) *
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) := by positivity
        rw [← Real.exp_log hlhs_pos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have h3n_le_n2 : Real.log (3 * (n : ℝ) + 3) ≤ 3 * Real.log ((n : ℝ) + 2) := by
          have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
          have : 3 * (n : ℝ) + 3 ≤ ((n : ℝ) + 2) ^ 3 := by
            have h2 : 3 * (n : ℝ) + 3 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
            have h3 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) + 2)]
            exact h2.trans h3
          calc Real.log (3 * (n : ℝ) + 3) ≤ Real.log (((n : ℝ) + 2) ^ 3) :=
                Real.log_le_log (by positivity) this
            _ = 3 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; ring
        have hlog3n_nn : 0 ≤ Real.log (3 * (n : ℝ) + 3) := Real.log_nonneg (by linarith)
        have hlogn2_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos (d n)
        -- 3k + 2 ≤ 4k + 2? Wait: (3k + 2) log(3n+3) + log(n+2) ≤ 4k log(3n+3) + 3 log(n+2) since 2 ≤ k? No, for k = 1, 3k+2 = 5 > 4k = 4!
        -- Wait: 2 * log(3n+3) ≤ 2 * (3 * log(n+2))... let's use 3 * log(3n+3) ≤ ... wait: for k ≥ 1, 3k + 2 ≤ 3k + 2k = 5k? No, we used 4 above!
        -- Better: 3k + 2 ≤ 4k + 1, and 1 * log(3n+3) ≤ 3 log(n+2) only if coeff is ≥ 4! Let's check:
        -- Actually we have m_nd ≤ (n+1)^(k+1), sqrt ≤ (n+2)*(n+1)^(k+1), so total power of (3n+3) is k + (k+1) + (k+1)? No:
        -- m_nd ≤ (n+1)^(k+1), sqrt(n * m_nd) ≤ (n+2) * (n+1)^((k+1)/2) ≤ (n+2) * (n+1)^k!
        -- Wait: (3k+2) vs 4k: for k=1, 5*log(3n+3) + log(n+2) vs 4*log(3n+3) + 3*log(n+2) fails if log(3n+3) > 2 log(n+2) (false! log(3n+3) = log 3 + log(n+1) < 2 log(n+2) for n ≥ 20!!)!
        have hlog3n_lt : Real.log (3 * (n : ℝ) + 3) ≤ 2 * Real.log ((n : ℝ) + 2) := by
          have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
          have : 3 * (n : ℝ) + 3 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
          calc Real.log (3 * (n : ℝ) + 3) ≤ Real.log (((n : ℝ) + 2) ^ 2) :=
                Real.log_le_log (by positivity) this
            _ = 2 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; ring
        push_cast
        nlinarith
      calc (m_nd n k : ℝ) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
            Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0)
          ≤ (3 * (n : ℝ) + 3) ^ (k + 1) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
              (((n : ℝ) + 2) * (3 * (n : ℝ) + 3) ^ (k + 1)) := by
            refine mul_le_mul ?_ hsqrt_crude (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (by positivity)) (by positivity)
        _ = (3 * (n : ℝ) + 3) ^ (3 * k + 2) * ((n : ℝ) + 2) * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) := by
            have hpow_eq : (3 * (n : ℝ) + 3) ^ (k + 1) * (3 * (n : ℝ) + 3) ^ k *
                (3 * (n : ℝ) + 3) ^ (k + 1) = (3 * (n : ℝ) + 3) ^ (3 * k + 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc (3 * (n : ℝ) + 3) ^ (k + 1) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
                  (((n : ℝ) + 2) * (3 * (n : ℝ) + 3) ^ (k + 1))
                = ((3 * (n : ℝ) + 3) ^ (k + 1) * (3 * (n : ℝ) + 3) ^ k * (3 * (n : ℝ) + 3) ^ (k + 1)) *
                  ((n : ℝ) + 2) * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) := by ring
              _ = (3 * (n : ℝ) + 3) ^ (3 * k + 2) * ((n : ℝ) + 2) * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) := by
                  rw [hpow_eq]
        _ ≤ Real.exp (4 * (k : ℝ) * Real.log (3 * (n : ℝ) + 3) + (k : ℝ) * Real.log 2 +
              3 * Real.log ((n : ℝ) + 2) - (Real.log 2 / 2) * (n : ℝ)) := h3n_le_pow
    have hexp_neg : 4 * (k : ℝ) * Real.log (3 * (n : ℝ) + 3) + (k : ℝ) * Real.log 2 +
        3 * Real.log ((n : ℝ) + 2) - (Real.log 2 / 2) * (n : ℝ) ≤ -Real.log 2 := by
      have hmul := mul_lt_mul_of_pos_right hlt hn_pos
      have hsimp : (4 * ((k : ℝ) * Real.log (3 * (n : ℝ) + 3) / (n : ℝ)) +
          Real.log 2 * ((k : ℝ) / (n : ℝ)) + 3 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) * (n : ℝ) =
          4 * (k : ℝ) * Real.log (3 * (n : ℝ) + 3) + (k : ℝ) * Real.log 2 +
          3 * Real.log ((n : ℝ) + 2) := by
        field_simp [hn_pos.ne']
      rw [hsimp] at hmul
      have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    calc (m_nd n k : ℝ) * (3 * (n : ℝ) + 3) ^ k * (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) / 2) *
          Real.sqrt (max ((Real.log 2 / Real.pi ^ 2) * A_nd n k) 0)
        ≤ Real.exp (-Real.log 2) := hprod_le.trans (Real.exp_le_exp.mpr hexp_neg)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  filter_upwards [hsmall_ev] with n hsm
  rw [collisionProb_eq_majorArc_add_minorArc, minorArc_integral_eq_far_add_near,
      nearMinorArc_eq_empty_of_small hsm, MeasureTheory.setIntegral_empty, add_zero]
  have hmaj := majorArc_integral_le n (d n + 1)
  have hfar := farMinorArc_integral_le n (d n + 1)
  linarith

/-- **Unconditional Approximation-Profile Lower Bound for `d(n) = o(n / log n)`**
    (zero external hypotheses — not even Reverse Minkowski!):
    for any `d` with `(d(n) + 1) * log(n + 2) / n → 0` and any `ε > 0`,
    w.h.p. `log₂ N_{d(n)}(f) ≥ (1 - ε) · (A_{n, d(n)+1} - A_{n, d(n)})`. -/
theorem thm_approximationProfile_lower_unconditional_of_log_regime {d : ℕ → ℕ}
    (hd : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ))
      atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := by
  have hd_zero : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
    · filter_upwards with n; positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        linarith [Real.exp_one_lt_d9]
      have hdn : (d n : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (d n)
      calc (d n : ℝ) / (n : ℝ)
          ≤ ((d n + 1 : ℕ) : ℝ) * 1 / (n : ℝ) := by
            rw [mul_one]; exact div_le_div_of_nonneg_right hdn (Nat.cast_nonneg _)
        _ ≤ ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hsub : IsSubthresholdProfileSeq d := isSubthresholdProfileSeq_of_tendsto_zero hd_zero
  -- Prove ConditionalAntiConcentrationHypothesis for this specific sequence d directly via Markov + H1a!
  -- Even cleaner: prove SubthresholdExpectedRivals for this d, then reuse our exact proof!
  have hcol := collisionProb_le_two_mul_rpow_of_log_regime hd
  -- Show for any δ > 0, eventually 1 + expectedRivals n (d n + 1) ≤ 2^{2^n - A_{n, d+1} + δ ΔA}
  have hexp_d : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      1 + expectedRivals n (d n + 1) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
    intro δ hδ
    have hΔ_atTop : Tendsto (fun n : ℕ => A_nd n (d n + 1) - A_nd n (d n)) atTop atTop := by
      refine Filter.tendsto_atTop_mono' atTop ?_
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hsub.1] with n hn
      have := deltaA_ge_half_n hn
      linarith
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
  -- Apply H1a (typicalClass_lower_bound) + Markov (prob_condNextClassAvg_gt_le) + Cauchy-Schwarz
  set η : ℝ := ε / 4 with hη_def
  have hη : 0 < η := by positivity
  have h1a := typicalClass_lower_bound hsub hη
  have hΔ_atTop : Tendsto (fun n : ℕ => A_nd n (d n + 1) - A_nd n (d n)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hsub.1] with n hn
    have := deltaA_ge_half_n hn
    linarith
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
  -- Combine events: A = {|[f]_d| ≥ 2^{2^n - A_d - η ΔA}} and B = {condNextClassAvg ≤ 2^{2^n - A_{d+1} + 2η ΔA}}
  have hsum_t : Tendsto (fun n : ℕ =>
      uniformBoolProb n (fun f => (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) -
          η * (A_nd n (d n + 1) - A_nd n (d n))) ≤ ((chowClass (d n) f).card : ℝ)) +
      (1 - (2 : ℝ) ^ (-(η * (A_nd n (d n + 1) - A_nd n (d n))))) - 1) atTop (nhds 1) := by
    have h := (h1a.add hmarkov_1).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_t tendsto_const_nhds ?_ ?_
  · filter_upwards [hexp_d η hη, hsub.1] with n hexp_n _
    let ΔA := A_nd n (d n + 1) - A_nd n (d n)
    let T := (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + 2 * η * ΔA)
    have hT_pos : 0 < T := by positivity
    have h1r_pos : 0 < 1 + expectedRivals n (d n + 1) := by
      have : 0 ≤ expectedRivals n (d n + 1) := by unfold expectedRivals; positivity
      linarith
    have hT'_pos : 0 < T / (1 + expectedRivals n (d n + 1)) := div_pos hT_pos h1r_pos
    have hM_raw := prob_condNextClassAvg_gt_le (n := n) (d := d n) (M := T / (1 + expectedRivals n (d n + 1))) hT'_pos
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
                have := deltaA_ge_half_n (by assumption : 2 * (d n + 1) < n)
                linarith [Nat.cast_nonneg (α := ℝ) n]
              dsimp [η]; nlinarith
      have hN_ge : (2 : ℝ) ^ ((1 - ε) * ΔA) ≤ (approximationProfile (d n) f : ℝ) := by
        calc (2 : ℝ) ^ ((1 - ε) * ΔA) = ((2 : ℝ) ^ (-((1 - ε) * ΔA)))⁻¹ := by
              rw [Real.rpow_neg (by positivity), inv_inv]
          _ ≤ (condCollisionProb (d n) f)⁻¹ := inv_anti₀ hccp_pos hccp_le
          _ ≤ (approximationProfile (d n) f : ℝ) := hcs
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN_ge
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hB_prob : 1 - (2 : ℝ) ^ (-(η * ΔA)) ≤ uniformBoolProb n (fun f => condNextClassAvg (d n) f ≤ T) := by
      have hcomp : uniformBoolProb n (fun f => condNextClassAvg (d n) f ≤ T) +
          uniformBoolProb n (fun f => T < condNextClassAvg (d n) f) = 1 := by
        unfold uniformBoolProb
        have hcompl : Finset.univ.filter (fun f : BoolFun n => T < condNextClassAvg (d n) f) =
            (Finset.univ.filter (fun f : BoolFun n => condNextClassAvg (d n) f ≤ T))ᶜ := by
          ext f; simp [not_le]
        have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
          Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
        rw [← add_div, div_eq_one_iff_eq hcard_pos.ne']
        rw [hcompl]
        exact_mod_cast Finset.card_add_card_compl _
      linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    have hinc := Finset.card_union_add_card_inter A B
    have hunion : (A ∪ B).card ≤ Fintype.card (BoolFun n) :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hleC : (A ∩ B).card ≤ C.card := Finset.card_le_card hsub_C
    have hnat : A.card + B.card ≤ Fintype.card (BoolFun n) + C.card := by omega
    have hR : (A.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) +
        (B.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) - 1 ≤
        (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) := by
      have hcast : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card (BoolFun n) : ℝ) + (C.card : ℝ) := by
        exact_mod_cast hnat
      rw [← add_div, sub_le_iff_le_add]
      have := div_le_div_of_nonneg_right (show (A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ) ≤ (C.card : ℝ) by linarith) hcard_pos.le
      rw [sub_div, div_self hcard_pos.ne'] at this
      linarith
    change (A.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) + (1 - (2 : ℝ) ^ (-(η * ΔA))) - 1 ≤
      (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
    change 1 - (2 : ℝ) ^ (-(η * ΔA)) ≤ (B.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) at hB_prob
    linarith
  · filter_upwards with n
    unfold uniformBoolProb
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- **Unconditional Approximation-Profile Lower Bound for Every Fixed Level `d : ℕ`**
    (zero external hypotheses!): w.h.p. `log₂ N_d(f) ≥ (1 - ε) · (A_{n, d+1} - A_{n, d})`. -/
theorem thm_approximationProfile_lower_const_unconditional (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d + 1) - A_nd n d) ≤
        Real.logb 2 (approximationProfile d f : ℝ)))
      atTop (nhds 1) := by
  refine thm_approximationProfile_lower_unconditional_of_log_regime ?_ hε
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 1) := by
      have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      have h12 : Tendsto (fun n : ℕ => (1 : ℝ) + 2 * (1 / (n : ℝ))) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      refine h12.congr' ?_
      filter_upwards [heq] with n h; rw [h]; ring
    have hmul := h2.mul h3
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hpos]
  have := hlog.const_mul ((d + 1 : ℕ) : ℝ)
  rw [mul_zero] at this
  exact this.congr (fun n => by ring)

/-- **Unconditional `n/2` Normalized Approximation-Profile Lower Bound for `d(n) = o(n / log n)`**
    (zero external hypotheses!): w.h.p.
    `log₂ N_{d(n)}(f) / C(n, d(n) + 1) ≥ (1 - ε) * (n / 2)`. -/
theorem thm_normalizedProfile_lower_half_unconditional {d : ℕ → ℕ}
    (hd : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ))
      atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * ((n : ℝ) / 2) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)))
      atTop (nhds 1) := by
  have hd_zero : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
    · filter_upwards with n; positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        linarith [Real.exp_one_lt_d9]
      have hdn : (d n : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (d n)
      calc (d n : ℝ) / (n : ℝ)
          ≤ ((d n + 1 : ℕ) : ℝ) * 1 / (n : ℝ) := by
            rw [mul_one]; exact div_le_div_of_nonneg_right hdn (Nat.cast_nonneg _)
        _ ≤ ((d n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h1 := thm_approximationProfile_lower_unconditional_of_log_regime hd (half_pos hε)
  have hsub := isSubthresholdProfileSeq_of_tendsto_zero hd_zero
  have hd_small : ∀ᶠ n : ℕ in atTop, ((d n + 1 : ℕ) : ℝ) / (n : ℝ) < ε / 4 := by
    have h1' : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have : (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) / (n : ℝ)) =
          fun n => (d n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ext n; push_cast; ring
      rw [this]
      simpa using hd_zero.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h1'.eventually (Iio_mem_nhds (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub.1, hd_small] with n h2d hsm
    unfold uniformBoolProb
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    apply div_le_div_of_nonneg_right _ hcard_pos.le
    have hsub_ev : Finset.univ.filter (fun f : BoolFun n =>
        (1 - ε / 2) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
          Real.logb 2 (approximationProfile (d n) f : ℝ)) ⊆
        Finset.univ.filter (fun f : BoolFun n =>
          (1 - ε) * ((n : ℝ) / 2) ≤
            Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hcho_pos : (0 : ℝ) < (Nat.choose n (d n + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [A_nd_succ_sub] at hf
      have hdiv := div_le_div_of_nonneg_right hf hcho_pos.le
      rw [← mul_assoc, mul_div_cancel_right₀ _ hcho_pos.ne'] at hdiv
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hd_lt : ((d n + 1 : ℕ) : ℝ) < (ε / 4) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsm
      have hstep : (1 - ε) * ((n : ℝ) / 2) ≤ (1 - ε / 2) * ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) := by
        nlinarith
      exact hstep.trans hdiv
    exact_mod_cast Finset.card_le_card hsub_ev
  · filter_upwards with n
    unfold uniformBoolProb
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := BoolFun n))
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-! ## Section 4: Strictly Smaller Open Leaf (Node H4a) for the Remaining `n / log n ≲ d(n) = o(n)` Gap -/

/-- **Node H4a (Near-integer minor-arc open leaf)**: for any subthreshold profile sequence `d`
    and any `δ > 0`, eventually
    `∫_{η ∈ nearMinorArc n (d n + 1)} torusKernel η ≤ 2^{-A_{n, d+1} + δ (A_{n, d+1} - A_{n, d})}`.
    By `nearMinorArc_eq_empty_of_small`, this holds unconditionally (with integral `0`)
    whenever `(d(n) + 1) log(n + 2) / n → 0`; only the narrow regime `n / log n ≲ d(n) = o(n)`
    remains open. -/
def NearIntegerMinorArcHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ∫ η in nearMinorArc n (d n + 1), torusKernel η ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))

/-- **Reduction H4a → H3c (PROVED)**: `NearIntegerMinorArcHypothesis` implies
    `MinorArcIntegralHypothesis` (combining `farMinorArc_integral_le` with
    `minorArc_integral_eq_far_add_near`). -/
theorem minorArc_of_nearMinorArc (hNear : NearIntegerMinorArcHypothesis) :
    MinorArcIntegralHypothesis := by
  intro d hd δ hδ
  have hnear := hNear d hd (δ / 2) (half_pos hδ)
  have hΔ_atTop : Tendsto (fun n : ℕ => A_nd n (d n + 1) - A_nd n (d n)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hd.1] with n hn
    have := deltaA_ge_half_n hn
    linarith
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n)) :=
    (hΔ_atTop.const_mul_atTop (half_pos hδ)).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [hnear, hge1] with n hnn h1
  rw [minorArc_integral_eq_far_add_near]
  have hfar := farMinorArc_integral_le n (d n + 1)
  have hfar_le : (2 : ℝ) ^ (-A_nd n (d n + 1)) ≤
      (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (∫ η in farMinorArc n (d n + 1), torusKernel η) +
        (∫ η in nearMinorArc n (d n + 1), torusKernel η)
      ≤ (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) +
        (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) :=
        add_le_add (hfar.trans hfar_le) hnn
    _ = (2 : ℝ) ^ (1 : ℝ) *
        (2 : ℝ) ^ (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n))) := by
        rw [Real.rpow_one]; ring
    _ = (2 : ℝ) ^ (1 + (-A_nd n (d n + 1) + (δ / 2) * (A_nd n (d n + 1) - A_nd n (d n)))) :=
        (Real.rpow_add (by positivity) _ _).symm
    _ ≤ (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **End-to-end hard direction of the approximation profile from `NearIntegerMinorArcHypothesis`
    (Node H4a)**. -/
theorem thm_approximationProfile_lower_of_nearMinorArc
    (hNear : NearIntegerMinorArcHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) :=
  thm_approximationProfile_lower_of_minorArc (minorArc_of_nearMinorArc hNear) hd hε

end Anthony2026
