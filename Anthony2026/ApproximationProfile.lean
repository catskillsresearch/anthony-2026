module

public import Anthony2026.Bridge

/-!
# Upper Bounds, Conditional Lower Bounds, and Hypothesis Tree for the Approximation Profile

This module develops both directions for the approximation profile
`approximationProfile d f = N_d(f)` (the number of distinct degree-`(d + 1)` Chow vectors
among functions `g ∈ [f]_d`):

1. **Easy direction (proved outright, zero hypotheses)**:
   - `approximationProfile_le_card_chowClass`: `N_d(f) ≤ |[f]_d|`.
   - `approximationProfile_le_range`: `N_d(f) ≤ (2^n + 1)^{C(n, d+1)}` (using that every
     unnormalized Chow coefficient lies in `[-2^n, 2^n]` and has the same parity as `2^n`).
   - `approximationProfile_le_min`: `N_d(f) ≤ min ((2^n + 1)^{C(n, d+1)}) |[f]_d|`.
   - `approximationProfile_le_congruence`: for `d + 1 ≤ n`, using `chow_congruence`
     (Anthony Eq. 2.1), `N_d(f) ≤ (2^{n - d - 1} + 1)^{C(n, d+1)}`.

2. **Exact identities and reductions (proved outright, zero hypotheses)**:
   - `approximationProfile_eq_sum_inv_card`: `N_d(f) = ∑_{g ∈ [f]_d} |[g]_{d+1}|⁻¹`.
   - `approximationProfile_ge_inv_condCollisionProb`: by Cauchy–Schwarz,
     `N_d(f) ≥ 1 / condCollisionProb d f`, where `condCollisionProb d f` is the probability
     that two independent uniform functions in `[f]_d` share the same degree-`(d+1)` Chow vector.
   - `avg_condNextClassAvg_eq` and `prob_condNextClassAvg_gt_le`: exact Law of Total
     Expectation and Markov bound for the conditional average next-level class size.
   - `typicalClass_lower_bound` (**Node H1a, proved outright** from `prob_small_chowClass_le`
     in `ChowCounting.lean`): for any subthreshold profile sequence `d`, w.h.p.
     `|[f]_d| ≥ 2^{2^n - A_{n, d} - η (A_{n, d+1} - A_{n, d})}`.
   - `vanishChow_semistable` (**Node H2a, proved outright** from `thm_lattice_vanishChow`
     in `LatticeTheorem.lean`): every positive-rank sublattice of `Λ_{d+1}` satisfies the
     semistability determinant bound with scale `Δ = 2^{A_{n, d+1} / (2^n - m_{n, d+1})}`.

3. **Hard direction and recursive hypothesis tree (explicit named `Prop` hypotheses)**:
   - `ConditionalAntiConcentrationHypothesis` (**H0**) implies `thm_approximationProfile_lower`,
     `thm_normalizedProfile_lower`, and `thm_normalizedProfile_lower_half`.
   - `SubthresholdExpectedRivalsHypothesis` (**H1b**) + proved **H1a** + proved Markov
     implies **H0** (`conditionalAntiConcentration_of_expectedRivals`).
   - `SubthresholdLatticeThetaHypothesis` (**H2b**, open leaf) + proved **H2a** + proved
     `expectedRivals_eq` implies **H1b** (`subthresholdExpectedRivals_of_latticeTheta`).
   - `ChowCollisionHypothesis` (**H2c**, equivalent probabilistic open leaf) is proved
     equivalent to **H1b** (`subthresholdExpectedRivals_iff_chowCollision`).
   - **Attempted derivation of H2b from `ReverseMinkowskiHypothesis`**:
     `ReverseMinkowskiHypothesis` (**H3a**, the same assumption used in Theorem 1) unconditionally
     controls the short-vector sum `rmShortVectors` (`rmShortVectors_sum_le_of_reverseMinkowski`),
     and above threshold the complementary tail `rmLargeWeightTail` is empty
     (`rmLargeWeightTail_eq_empty_of_superthreshold`). Below threshold (`d(n) / n → 0`), however,
     the Reverse Minkowski Gaussian decay parameter `rmDecayParam` diverges to `+∞`
     (`tendsto_rmDecayParam_atTop_subthreshold`) and the controlled weight cutoff shrinks to
     `o(2^n)` (`tendsto_rmWeightCutoff_div_two_pow_zero`), leaving typical-weight change functions
     (`w(φ) ~ 2^{n-1}`) outside its reach. Isolating that tail gives the smaller open leaf
     `SubthresholdLargeWeightTailHypothesis` (**H3b**), and
     `subthresholdLatticeTheta_of_reverseMinkowski_and_tail` proves **H2b** from **H3a + H3b**,
     yielding the end-to-end theorem `thm_approximationProfile_lower_of_reverseMinkowski_and_tail`.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter

/-! ## 1. Easy direction: deterministic upper bounds (proved outright) -/

/-- The approximation profile is at most the cardinality of the degree-`d` Chow class. -/
theorem approximationProfile_le_card_chowClass {n : ℕ} (d : ℕ) (f : BoolFun n) :
    approximationProfile d f ≤ (chowClass d f).card :=
  Finset.card_image_le

/-- Every unnormalized Chow coefficient lies in `[-2^n, 2^n]`. -/
lemma chowCoeff_bounds {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) :
    -((2 : ℤ) ^ n) ≤ chowCoeff f S ∧ chowCoeff f S ≤ (2 : ℤ) ^ n := by
  unfold chowCoeff fourierCoeffZ
  have hterm : ∀ x : Cube n, -1 ≤ boolValZ f x * chiZ S x ∧ boolValZ f x * chiZ S x ≤ 1 := by
    intro x
    have hf : boolValZ f x = 1 ∨ boolValZ f x = -1 := by
      unfold boolValZ signInt; cases f x <;> simp
    have hchi : chiZ S x = 1 ∨ chiZ S x = -1 := by
      have hsq := chiZ_mul_self S x
      have : (chiZ S x - 1) * (chiZ S x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; omega
      · right; omega
    rcases hf with hf | hf <;> rcases hchi with hchi | hchi <;> simp [hf, hchi]
  constructor
  · calc -((2 : ℤ) ^ n)
        = ∑ _x : Cube n, (-1 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, card_cube]; simp
      _ ≤ ∑ x : Cube n, boolValZ f x * chiZ S x :=
          Finset.sum_le_sum (fun x _ => (hterm x).1)
  · calc ∑ x : Cube n, boolValZ f x * chiZ S x
        ≤ ∑ _x : Cube n, (1 : ℤ) :=
          Finset.sum_le_sum (fun x _ => (hterm x).2)
      _ = (2 : ℤ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, card_cube]; simp

/-- Parity refinement: `chowCoeff f S + 2^n` is always an even integer. -/
lemma chowCoeff_add_two_pow_even {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) :
    (2 : ℤ) ∣ chowCoeff f S + (2 : ℤ) ^ n := by
  have heq : chowCoeff f S + (2 : ℤ) ^ n =
      ∑ x : Cube n, (boolValZ f x * chiZ S x + 1) := by
    unfold chowCoeff fourierCoeffZ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_cube]
    simp
  rw [heq]
  apply Finset.dvd_sum
  intro x _
  have hf : boolValZ f x = 1 ∨ boolValZ f x = -1 := by
    unfold boolValZ signInt; cases f x <;> simp
  have hchi : chiZ S x = 1 ∨ chiZ S x = -1 := by
    have hsq := chiZ_mul_self S x
    have : (chiZ S x - 1) * (chiZ S x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h2
    · left; omega
    · right; omega
  rcases hf with hf | hf <;> rcases hchi with hchi | hchi <;> simp [hf, hchi]

/-- On `chowClass d f`, `chowVector (d + 1)` is determined by its level-`(d + 1)` entries. -/
lemma approximationProfile_eq_card_level_image {n : ℕ} (d : ℕ) (f : BoolFun n) :
    approximationProfile d f =
      ((chowClass d f).image
        (fun g (S : {S : Finset (Fin n) // S.card = d + 1}) => chowCoeff g S.1)).card := by
  classical
  unfold approximationProfile
  refine Finset.card_bij
    (fun v _ => fun (S : {S : Finset (Fin n) // S.card = d + 1}) => v ⟨S.1, by omega⟩)
    ?_ ?_ ?_
  · intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp hv₂
    funext ⟨S, hS⟩
    by_cases hle : S.card ≤ d
    · have h1 := (Finset.mem_filter.mp hg₁).2 S hle
      have h2 := (Finset.mem_filter.mp hg₂).2 S hle
      exact h1.symm.trans h2
    · have heqS : S.card = d + 1 := by omega
      exact congrFun heq ⟨S, heqS⟩
  · intro w hw
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨chowVector (d + 1) g, Finset.mem_image.mpr ⟨g, hg, rfl⟩, rfl⟩

/-- The cardinality of `{S : Finset (Fin n) // S.card = k}` is `Nat.choose n k`. -/
lemma card_subsets_eq (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = k} = Nat.choose n k := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Easy direction (range + parity bound)**:
    `N_d(f) ≤ (2^n + 1)^{C(n, d+1)}`, using that each unnormalized level-`(d+1)` Chow
    coefficient lies in `[-2^n, 2^n]` and has the same parity as `2^n`. -/
theorem approximationProfile_le_range {n : ℕ} (d : ℕ) (f : BoolFun n) :
    approximationProfile d f ≤ (2 ^ n + 1) ^ (Nat.choose n (d + 1)) := by
  classical
  rw [approximationProfile_eq_card_level_image]
  let idx := {S : Finset (Fin n) // S.card = d + 1}
  let enc : (idx → ℤ) → (idx → Fin (2 ^ n + 1)) := fun w S =>
    if h : ((w S + (2 : ℤ) ^ n) / 2).toNat < 2 ^ n + 1 then ⟨_, h⟩ else ⟨0, Nat.zero_lt_succ _⟩
  have hbound : ∀ g : BoolFun n, ∀ S : idx,
      0 ≤ (chowCoeff g S.1 + (2 : ℤ) ^ n) / 2 ∧
      (chowCoeff g S.1 + (2 : ℤ) ^ n) / 2 ≤ ((2 ^ n : ℕ) : ℤ) := by
    intro g S
    obtain ⟨hlo, hhi⟩ := chowCoeff_bounds g S.1
    push_cast; omega
  have hinj : Set.InjOn enc
      ((chowClass d f).image (fun g (S : idx) => chowCoeff g S.1) : Set (idx → ℤ)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
    funext S
    have h1 := hbound g₁ S
    have h2 := hbound g₂ S
    have h1lt : ((chowCoeff g₁ S.1 + (2 : ℤ) ^ n) / 2).toNat < 2 ^ n + 1 := by omega
    have h2lt : ((chowCoeff g₂ S.1 + (2 : ℤ) ^ n) / 2).toNat < 2 ^ n + 1 := by omega
    have hval := congrArg Fin.val (congrFun heq S)
    dsimp [enc] at hval
    simp only [h1lt, h2lt, ↓reduceDIte] at hval
    have hdiv : (chowCoeff g₁ S.1 + (2 : ℤ) ^ n) / 2 = (chowCoeff g₂ S.1 + (2 : ℤ) ^ n) / 2 := by
      omega
    obtain ⟨k₁, hk₁⟩ := chowCoeff_add_two_pow_even g₁ S.1
    obtain ⟨k₂, hk₂⟩ := chowCoeff_add_two_pow_even g₂ S.1
    omega
  calc ((chowClass d f).image (fun g (S : idx) => chowCoeff g S.1)).card
      = (((chowClass d f).image (fun g (S : idx) => chowCoeff g S.1)).image enc).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (idx → Fin (2 ^ n + 1)) := Finset.card_le_univ _
    _ = (2 ^ n + 1) ^ (Nat.choose n (d + 1)) := by
        rw [Fintype.card_fun, Fintype.card_fin, card_subsets_eq]

/-- **Easy direction (combined cap)**:
    `N_d(f) ≤ min ((2^n + 1)^{C(n, d+1)}) |[f]_d|`. -/
theorem approximationProfile_le_min {n : ℕ} (d : ℕ) (f : BoolFun n) :
    approximationProfile d f ≤ min ((2 ^ n + 1) ^ (Nat.choose n (d + 1))) (chowClass d f).card :=
  le_min (approximationProfile_le_range d f) (approximationProfile_le_card_chowClass d f)

/-- Congruence (2.1) refinement: for `g ∈ [f]_d` and `|S| = d + 1`,
    `chowCoeff g S ≡ chowCoeff f S [ZMOD 2^{d+2}]`. -/
lemma chowCoeff_sub_dvd_of_mem_chowClass {n d : ℕ} {f g : BoolFun n}
    (hg : g ∈ chowClass d f) {S : Finset (Fin n)} (hS : S.card = d + 1) :
    ((2 : ℤ) ^ (d + 2)) ∣ (chowCoeff g S - chowCoeff f S) := by
  have hcf := chow_congruence f S
  have hcg := chow_congruence g S
  rw [hS] at hcf hcg
  have hmod : (∑ T ∈ S.powerset, chowCoeff g T) ≡ (∑ T ∈ S.powerset, chowCoeff f T)
      [ZMOD (2 ^ (d + 2) : ℤ)] := hcg.trans hcf.symm
  have hsplit : ∀ h : BoolFun n,
      ∑ T ∈ S.powerset, chowCoeff h T =
        chowCoeff h S + ∑ T ∈ S.powerset.erase S, chowCoeff h T := by
    intro h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)]
  rw [hsplit g, hsplit f] at hmod
  have hproper : ∑ T ∈ S.powerset.erase S, chowCoeff g T =
      ∑ T ∈ S.powerset.erase S, chowCoeff f T := by
    apply Finset.sum_congr rfl
    intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hTne : T ≠ S := Finset.ne_of_mem_erase hT
    have hTlt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
    exact ((Finset.mem_filter.mp hg).2 T (by omega)).symm
  rw [hproper] at hmod
  have hdvd : ((2 : ℤ) ^ (d + 2)) ∣
      ((chowCoeff g S + ∑ T ∈ S.powerset.erase S, chowCoeff f T) -
       (chowCoeff f S + ∑ T ∈ S.powerset.erase S, chowCoeff f T)) :=
    Int.ModEq.dvd hmod.symm
  have hring : (chowCoeff g S + ∑ T ∈ S.powerset.erase S, chowCoeff f T) -
      (chowCoeff f S + ∑ T ∈ S.powerset.erase S, chowCoeff f T) =
      chowCoeff g S - chowCoeff f S := by ring
  rwa [hring] at hdvd

/-- **Easy direction (congruence refinement)**: for `d + 1 ≤ n`, using Anthony Eq. 2.1,
    `N_d(f) ≤ (2^{n - d - 1} + 1)^{C(n, d+1)}`. -/
theorem approximationProfile_le_congruence {n d : ℕ} (hd : d + 1 ≤ n) (f : BoolFun n) :
    approximationProfile d f ≤ (2 ^ (n - d - 1) + 1) ^ (Nat.choose n (d + 1)) := by
  classical
  rw [approximationProfile_eq_card_level_image]
  let idx := {S : Finset (Fin n) // S.card = d + 1}
  let Q : ℤ := (2 : ℤ) ^ (d + 2)
  have hQ_pos : 0 < Q := by positivity
  let base : idx → ℤ := fun S => (-(2 : ℤ) ^ n) + ((chowCoeff f S.1 + (2 : ℤ) ^ n) % Q)
  have hbase_mod : ∀ S : idx, Q ∣ (chowCoeff f S.1 - base S) := by
    intro S
    dsimp [base]
    have h := Int.emod_add_mul_ediv (chowCoeff f S.1 + (2 : ℤ) ^ n) Q
    refine ⟨(chowCoeff f S.1 + (2 : ℤ) ^ n) / Q, ?_⟩
    linarith
  have hquot : ∀ g ∈ chowClass d f, ∀ S : idx,
      Q ∣ (chowCoeff g S.1 - base S) ∧
      0 ≤ (chowCoeff g S.1 - base S) / Q ∧
      (chowCoeff g S.1 - base S) / Q ≤ ((2 ^ (n - d - 1) : ℕ) : ℤ) := by
    intro g hg S
    have hd1 : Q ∣ (chowCoeff g S.1 - chowCoeff f S.1) :=
      chowCoeff_sub_dvd_of_mem_chowClass hg S.2
    have hd2 : Q ∣ (chowCoeff g S.1 - base S) := by
      have : chowCoeff g S.1 - base S =
          (chowCoeff g S.1 - chowCoeff f S.1) + (chowCoeff f S.1 - base S) := by ring
      rw [this]
      exact dvd_add hd1 (hbase_mod S)
    obtain ⟨k, hk⟩ := hd2
    have hrem0 : 0 ≤ (chowCoeff f S.1 + (2 : ℤ) ^ n) % Q := Int.emod_nonneg _ hQ_pos.ne'
    have hremQ : (chowCoeff f S.1 + (2 : ℤ) ^ n) % Q < Q := Int.emod_lt_of_pos _ hQ_pos
    obtain ⟨hlo, hhi⟩ := chowCoeff_bounds g S.1
    have h2n : (2 : ℤ) * (2 : ℤ) ^ n = Q * (2 : ℤ) ^ (n - d - 1) := by
      dsimp [Q]
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    have hk_ge : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have : Q * k ≤ -Q := by nlinarith
      dsimp [base] at hk
      linarith
    have hk_le : k ≤ (2 : ℤ) ^ (n - d - 1) := by
      have : Q * k ≤ (2 : ℤ) * (2 : ℤ) ^ n := by dsimp [base] at hk; linarith
      rw [h2n] at this
      exact le_of_mul_le_mul_left this hQ_pos
    have hdiv : (chowCoeff g S.1 - base S) / Q = k := by
      rw [hk, Int.mul_ediv_cancel_left _ hQ_pos.ne']
    exact ⟨⟨k, hk⟩, hdiv ▸ hk_ge, by push_cast; exact hdiv ▸ hk_le⟩
  let enc : (idx → ℤ) → (idx → Fin (2 ^ (n - d - 1) + 1)) := fun w S =>
    if h : ((w S - base S) / Q).toNat < 2 ^ (n - d - 1) + 1 then ⟨_, h⟩ else ⟨0, Nat.zero_lt_succ _⟩
  have hinj : Set.InjOn enc
      ((chowClass d f).image (fun g (S : idx) => chowCoeff g S.1) : Set (idx → ℤ)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
    funext S
    obtain ⟨⟨k₁, hk₁⟩, h1ge, h1le⟩ := hquot g₁ hg₁ S
    obtain ⟨⟨k₂, hk₂⟩, h2ge, h2le⟩ := hquot g₂ hg₂ S
    have h1lt : ((chowCoeff g₁ S.1 - base S) / Q).toNat < 2 ^ (n - d - 1) + 1 := by omega
    have h2lt : ((chowCoeff g₂ S.1 - base S) / Q).toNat < 2 ^ (n - d - 1) + 1 := by omega
    have hval := congrArg Fin.val (congrFun heq S)
    dsimp [enc] at hval
    simp only [h1lt, h2lt, ↓reduceDIte] at hval
    have hdiv : (chowCoeff g₁ S.1 - base S) / Q = (chowCoeff g₂ S.1 - base S) / Q := by omega
    rw [hk₁, hk₂, Int.mul_ediv_cancel_left _ hQ_pos.ne', Int.mul_ediv_cancel_left _ hQ_pos.ne'] at hdiv
    rw [hdiv] at hk₁
    linarith
  calc ((chowClass d f).image (fun g (S : idx) => chowCoeff g S.1)).card
      = (((chowClass d f).image (fun g (S : idx) => chowCoeff g S.1)).image enc).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (idx → Fin (2 ^ (n - d - 1) + 1)) := Finset.card_le_univ _
    _ = (2 ^ (n - d - 1) + 1) ^ (Nat.choose n (d + 1)) := by
        rw [Fintype.card_fun, Fintype.card_fin, card_subsets_eq]

/-! ## 2. Exact harmonic identity, Cauchy–Schwarz bound, and Markov inequality -/

/-- Exact increment identity: `A_{n, d+1} - A_{n, d} = (n/2 - (d+1)) * C(n, d+1)`. -/
lemma A_nd_succ_sub (n d : ℕ) :
    A_nd n (d + 1) - A_nd n d =
      ((n : ℝ) / 2 - ((d + 1 : ℕ) : ℝ)) * (Nat.choose n (d + 1) : ℝ) := by
  unfold A_nd
  rw [Finset.sum_range_succ]
  ring

lemma chowClass_mem_self {n : ℕ} (d : ℕ) (f : BoolFun n) : f ∈ chowClass d f :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩

lemma chowClass_card_pos {n : ℕ} (d : ℕ) (f : BoolFun n) : 0 < (chowClass d f).card :=
  Finset.card_pos.mpr ⟨f, chowClass_mem_self d f⟩

lemma chowClass_eq_of_mem {n d : ℕ} {f g : BoolFun n} (hg : g ∈ chowClass d f) :
    chowClass d g = chowClass d f := by
  ext h
  simp only [chowClass, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  constructor
  · intro hh S hS; exact (hg S hS).trans (hh S hS)
  · intro hh S hS; exact (hg S hS).symm.trans (hh S hS)

lemma chowClass_succ_subset {n d : ℕ} {f g : BoolFun n} (hg : g ∈ chowClass d f) :
    chowClass (d + 1) g ⊆ chowClass d f := by
  intro h hh
  have h1 := (Finset.mem_filter.mp hg).2
  have h2 := (Finset.mem_filter.mp hh).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun S hS => (h1 S hS).trans (h2 S (by omega))⟩

/-- **Exact harmonic identity**: `N_d(f) = ∑_{g ∈ [f]_d} |[g]_{d+1}|⁻¹`. -/
theorem approximationProfile_eq_sum_inv_card {n : ℕ} (d : ℕ) (f : BoolFun n) :
    (approximationProfile d f : ℝ) =
      ∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)⁻¹ := by
  classical
  unfold approximationProfile
  rw [← Finset.sum_fiberwise_of_maps_to (g := chowVector (d + 1))
        (t := (chowClass d f).image (chowVector (d + 1)))
        (fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hv
  have hfib : (chowClass d f).filter (fun g => chowVector (d + 1) g = chowVector (d + 1) g₀) =
      chowClass (d + 1) g₀ := by
    ext g
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨_, hvec⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, chowVector_eq_iff.mp hvec.symm⟩
    · intro hg
      refine ⟨chowClass_succ_subset hg₀ hg, ?_⟩
      exact (chowVector_eq_iff.mpr (Finset.mem_filter.mp hg).2).symm
  rw [hfib]
  have hconst : ∀ g ∈ chowClass (d + 1) g₀,
      ((chowClass (d + 1) g).card : ℝ)⁻¹ = ((chowClass (d + 1) g₀).card : ℝ)⁻¹ := by
    intro g hg; rw [chowClass_eq_of_mem hg]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((chowClass (d + 1) g₀).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (chowClass_card_pos (d + 1) g₀).ne'
  exact (mul_inv_cancel₀ hpos).symm

/-- Conditional average size of `[g]_{d+1}` for a uniformly random `g ∈ [f]_d`. -/
noncomputable def condNextClassAvg {n : ℕ} (d : ℕ) (f : BoolFun n) : ℝ :=
  (∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)) / ((chowClass d f).card : ℝ)

/-- Conditional collision probability of the level-`(d+1)` Chow vector inside `[f]_d`:
    the probability that two independent uniform draws `g₁, g₂ ∈ [f]_d` share the same
    degree-`(d+1)` Chow vector. -/
noncomputable def condCollisionProb {n : ℕ} (d : ℕ) (f : BoolFun n) : ℝ :=
  (∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)) / (((chowClass d f).card : ℝ) ^ 2)

lemma condCollisionProb_eq_div {n : ℕ} (d : ℕ) (f : BoolFun n) :
    condCollisionProb d f = condNextClassAvg d f / ((chowClass d f).card : ℝ) := by
  unfold condCollisionProb condNextClassAvg
  rw [div_div, sq]

lemma condNextClassAvg_pos {n : ℕ} (d : ℕ) (f : BoolFun n) :
    0 < condNextClassAvg d f := by
  unfold condNextClassAvg
  apply div_pos
  · exact Finset.sum_pos (fun g _ => Nat.cast_pos.mpr (chowClass_card_pos (d + 1) g))
      ⟨f, chowClass_mem_self d f⟩
  · exact Nat.cast_pos.mpr (chowClass_card_pos d f)

lemma condCollisionProb_pos {n : ℕ} (d : ℕ) (f : BoolFun n) :
    0 < condCollisionProb d f := by
  rw [condCollisionProb_eq_div]
  exact div_pos (condNextClassAvg_pos d f) (Nat.cast_pos.mpr (chowClass_card_pos d f))

/-- **Cauchy–Schwarz lower bound**: `N_d(f) ≥ 1 / condCollisionProb d f`. -/
theorem approximationProfile_ge_inv_condCollisionProb {n : ℕ} (d : ℕ) (f : BoolFun n) :
    (condCollisionProb d f)⁻¹ ≤ (approximationProfile d f : ℝ) := by
  rw [approximationProfile_eq_sum_inv_card]
  unfold condCollisionProb
  have hsum_pos : 0 < ∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ) :=
    Finset.sum_pos (fun g _ => Nat.cast_pos.mpr (chowClass_card_pos (d + 1) g))
      ⟨f, chowClass_mem_self d f⟩
  have hcs : (((chowClass d f).card : ℝ) ^ 2) ≤
      (∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)) *
      (∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)⁻¹) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (chowClass d f)
      (fun g => Real.sqrt ((chowClass (d + 1) g).card : ℝ))
      (fun g => (Real.sqrt ((chowClass (d + 1) g).card : ℝ))⁻¹)
    have hlhs : ∑ g ∈ chowClass d f,
        Real.sqrt ((chowClass (d + 1) g).card : ℝ) *
        (Real.sqrt ((chowClass (d + 1) g).card : ℝ))⁻¹ = ((chowClass d f).card : ℝ) := by
      have hterm : ∀ g ∈ chowClass d f,
          Real.sqrt ((chowClass (d + 1) g).card : ℝ) *
          (Real.sqrt ((chowClass (d + 1) g).card : ℝ))⁻¹ = 1 := by
        intro g _
        exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (chowClass_card_pos (d + 1) g)))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs1 : ∑ g ∈ chowClass d f, (Real.sqrt ((chowClass (d + 1) g).card : ℝ)) ^ 2 =
        ∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ) :=
      Finset.sum_congr rfl (fun g _ => Real.sq_sqrt (Nat.cast_nonneg _))
    have hrhs2 : ∑ g ∈ chowClass d f, ((Real.sqrt ((chowClass (d + 1) g).card : ℝ))⁻¹) ^ 2 =
        ∑ g ∈ chowClass d f, ((chowClass (d + 1) g).card : ℝ)⁻¹ :=
      Finset.sum_congr rfl (fun g _ => by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
    rw [hlhs, hrhs1, hrhs2] at h1
    exact h1
  rw [inv_div]
  exact (div_le_iff₀ hsum_pos).mpr (by linarith)

/-- **Exact Law of Total Expectation**: averaging `condNextClassAvg d f` over uniform
    `f : BoolFun n` equals `1 + expectedRivals n (d + 1)`. -/
theorem avg_condNextClassAvg_eq (n d : ℕ) :
    (∑ f : BoolFun n, condNextClassAvg d f) / (Fintype.card (BoolFun n) : ℝ) =
      1 + expectedRivals n (d + 1) := by
  classical
  have hsum : ∑ f : BoolFun n, condNextClassAvg d f =
      ∑ f : BoolFun n, ((chowClass (d + 1) f).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := chowVector d)
          (t := (Finset.univ : Finset (BoolFun n)).image (chowVector d))
          (fun f _ => Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)]
    conv_rhs =>
      rw [← Finset.sum_fiberwise_of_maps_to (g := chowVector d)
            (t := (Finset.univ : Finset (BoolFun n)).image (chowVector d))
            (fun f _ => Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp hv
    have hfib : (Finset.univ.filter (fun f : BoolFun n => chowVector d f = chowVector d f₀)) =
        chowClass d f₀ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chowClass]
      exact ⟨fun h => chowVector_eq_iff.mp h.symm, fun h => (chowVector_eq_iff.mpr h).symm⟩
    rw [hfib]
    have hconst : ∀ f ∈ chowClass d f₀, condNextClassAvg d f = condNextClassAvg d f₀ := by
      intro f hf
      unfold condNextClassAvg
      rw [chowClass_eq_of_mem hf]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    unfold condNextClassAvg
    have hne : ((chowClass d f₀).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (chowClass_card_pos d f₀).ne'
    exact mul_div_cancel₀ _ hne
  rw [hsum]
  unfold expectedRivals
  have hcard : (Fintype.card (BoolFun n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α := BoolFun n)).ne'
  have hsub : ∑ f : BoolFun n, (((chowClass (d + 1) f).card - 1 : ℕ) : ℝ) =
      (∑ f : BoolFun n, ((chowClass (d + 1) f).card : ℝ)) - (Fintype.card (BoolFun n) : ℝ) := by
    have h1 : ∀ f : BoolFun n, (((chowClass (d + 1) f).card - 1 : ℕ) : ℝ) =
        ((chowClass (d + 1) f).card : ℝ) - 1 := fun f => by
      rw [Nat.cast_sub (chowClass_card_pos (d + 1) f), Nat.cast_one]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsub]
  field_simp [hcard]
  ring

/-- **Markov inequality** for `condNextClassAvg d f`. -/
theorem prob_condNextClassAvg_gt_le (n d : ℕ) {M : ℝ} (hM : 0 < M) :
    uniformBoolProb n (fun f => M * (1 + expectedRivals n (d + 1)) < condNextClassAvg d f) ≤
      1 / M := by
  classical
  unfold uniformBoolProb
  have hE_pos : 0 < 1 + expectedRivals n (d + 1) := by
    rw [← avg_condNextClassAvg_eq n d]
    apply div_pos
    · exact Finset.sum_pos (fun f _ => condNextClassAvg_pos d f)
        ⟨fun _ => false, Finset.mem_univ _⟩
    · exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let S := Finset.univ.filter (fun f : BoolFun n =>
    M * (1 + expectedRivals n (d + 1)) < condNextClassAvg d f)
  have hmarkov : (S.card : ℝ) * (M * (1 + expectedRivals n (d + 1))) ≤
      ∑ f : BoolFun n, condNextClassAvg d f := by
    calc (S.card : ℝ) * (M * (1 + expectedRivals n (d + 1)))
        = ∑ _f ∈ S, (M * (1 + expectedRivals n (d + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, condNextClassAvg d f :=
          Finset.sum_le_sum (fun f hf => le_of_lt (Finset.mem_filter.mp hf).2)
      _ ≤ ∑ f : BoolFun n, condNextClassAvg d f :=
          Finset.sum_le_univ_sum_of_nonneg (fun f => le_of_lt (condNextClassAvg_pos d f))
  have havg := avg_condNextClassAvg_eq n d
  have hsum_eq : ∑ f : BoolFun n, condNextClassAvg d f =
      (1 + expectedRivals n (d + 1)) * (Fintype.card (BoolFun n) : ℝ) := by
    rw [← havg, div_mul_cancel₀ _ hcard_pos.ne']
  rw [hsum_eq] at hmarkov
  rw [div_le_div_iff₀ hcard_pos hM]
  nlinarith

/-! ## 3. Subthreshold regime and Node H1a (proved outright from `ChowCounting.lean`) -/

lemma choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (by omega) (by omega)).trans ?_
      have h1 : Nat.choose n k * (n - k) = Nat.choose n (k + 1) * (k + 1) := by
        have := Nat.choose_succ_right_eq n k
        linarith
      have h2 : k + 1 ≤ n - k := by omega
      have h3 : Nat.choose n k * (k + 1) ≤ Nat.choose n k * (n - k) :=
        Nat.mul_le_mul_left _ h2
      rw [h1] at h3
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k)

lemma tendsto_log_add_two_div_n :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (nhds 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    refine hbase.congr (fun n => ?_)
    simp
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 1) := by
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) + 2 * (1 / (n : ℝ))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  have hmul := h1.mul h2
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hpos]

/-- A sequence of Fourier levels `d(n)` is a *subthreshold profile sequence* if eventually
    `2 (d(n) + 1) < n`, `n / 2 - (d(n) + 1) → ∞`, and
    `m_{n, d(n)} / (A_{n, d(n)+1} - A_{n, d(n)}) → 0`. -/
def IsSubthresholdProfileSeq (d : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, 2 * (d n + 1) < n) ∧
  Tendsto (fun n : ℕ => (n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) atTop atTop ∧
  Tendsto (fun n : ℕ => (m_nd n (d n) : ℝ) / (A_nd n (d n + 1) - A_nd n (d n))) atTop (nhds 0)

/-- Any sequence `d(n) = o(n)` is a subthreshold profile sequence (in particular any constant `d`). -/
theorem isSubthresholdProfileSeq_of_tendsto_zero {d : ℕ → ℕ}
    (hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    IsSubthresholdProfileSeq d := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (d n : ℝ) / (n : ℝ) < 1 / 4 :=
    hd0.eventually (Iio_mem_nhds (by norm_num))
  have h2d : ∀ᶠ n : ℕ in atTop, 2 * (d n + 1) < n := by
    filter_upwards [hsmall, Filter.eventually_ge_atTop 5] with n hn hn5
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (d n : ℝ) < (n : ℝ) / 4 := by
      have := (div_lt_iff₀ hn_pos).mp hn; linarith
    have : (2 * (d n + 1) : ℝ) < (n : ℝ) := by
      have hn5R : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith
    exact_mod_cast this
  have hgap : Tendsto (fun n : ℕ => (n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [hsmall, Filter.eventually_ge_atTop 9] with n hn hn9
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (d n : ℝ) < (n : ℝ) / 4 := by
      have := (div_lt_iff₀ hn_pos).mp hn; linarith
    have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    push_cast; linarith
  have hm_div : Tendsto (fun n : ℕ => (m_nd n (d n) : ℝ) / (A_nd n (d n + 1) - A_nd n (d n)))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ => 8 * (((d n : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((d n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
        have : (fun n : ℕ => ((d n : ℝ) + 1) / (n : ℝ)) =
            fun n => (d n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ext n; ring
        rw [this]
        simpa using hd0.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h1.const_mul 8
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [h2d] with n hn
      rw [A_nd_succ_sub]
      apply div_nonneg (Nat.cast_nonneg _)
      apply mul_nonneg
      · have : ((d n + 1 : ℕ) : ℝ) < (n : ℝ) / 2 := by
          have : (2 * (d n + 1) : ℝ) < (n : ℝ) := by exact_mod_cast hn
          push_cast at this ⊢; linarith
        linarith
      · exact Nat.cast_nonneg _
    · filter_upwards [h2d, hsmall, Filter.eventually_ge_atTop 9] with n hn hsm hn9
      rw [A_nd_succ_sub]
      have hcho_pos : (0 : ℝ) < (Nat.choose n (d n + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hm_le : (m_nd n (d n) : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) * (Nat.choose n (d n + 1) : ℝ) := by
        unfold m_nd
        rw [Nat.cast_add, Nat.cast_one]
        push_cast
        calc ∑ j ∈ Finset.range (d n + 1), (Nat.choose n j : ℝ)
            ≤ ∑ _j ∈ Finset.range (d n + 1), (Nat.choose n (d n + 1) : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hjlt : j < d n + 1 := Finset.mem_range.mp hj
              exact_mod_cast choose_mono_le_half (by omega) (by omega)
          _ = ((d n : ℝ) + 1) * (Nat.choose n (d n + 1) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hdn_lt : (d n : ℝ) < (n : ℝ) / 4 := by
        have := (div_lt_iff₀ hn_pos).mp hsm; linarith
      have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
      have hgap_ge : (n : ℝ) / 8 ≤ (n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hgap_pos : 0 < (n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ) := by linarith
      calc (m_nd n (d n) : ℝ) / (((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) * (Nat.choose n (d n + 1) : ℝ))
          ≤ (((d n + 1 : ℕ) : ℝ) * (Nat.choose n (d n + 1) : ℝ)) /
              (((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) * (Nat.choose n (d n + 1) : ℝ)) :=
            div_le_div_of_nonneg_right hm_le (mul_nonneg hgap_pos.le hcho_pos.le)
        _ = ((d n + 1 : ℕ) : ℝ) / ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) :=
            mul_div_mul_right _ _ hcho_pos.ne'
        _ ≤ ((d n + 1 : ℕ) : ℝ) / ((n : ℝ) / 8) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hgap_ge
        _ = 8 * (((d n : ℝ) + 1) / (n : ℝ)) := by
            push_cast; ring
  exact ⟨h2d, hgap, hm_div⟩

lemma deltaA_ge_half_n {n d : ℕ} (hd : 2 * (d + 1) < n) :
    (n : ℝ) / 2 ≤ A_nd n (d + 1) - A_nd n d := by
  rw [A_nd_succ_sub]
  have hgap : (1 / 2 : ℝ) ≤ (n : ℝ) / 2 - ((d + 1 : ℕ) : ℝ) := by
    have : (2 * (d + 1) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    push_cast at this ⊢; linarith
  have hcho : (n : ℝ) ≤ (Nat.choose n (d + 1) : ℝ) := by
    have h2 : Nat.choose n 1 ≤ Nat.choose n (d + 1) :=
      choose_mono_le_half (by omega) (by omega)
    rw [Nat.choose_one_right] at h2
    exact_mod_cast h2
  nlinarith

/-- **Node H1a (proved outright from `prob_small_chowClass_le`)**:
    For any subthreshold profile sequence `d` and any `η > 0`, a uniformly random Boolean
    function satisfies `|[f]_{d(n)}| ≥ 2^{2^n - A_{n, d(n)} - η (A_{n, d(n)+1} - A_{n, d(n)})}`
    with probability tending to `1`. -/
theorem typicalClass_lower_bound {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * (A_nd n (d n + 1) - A_nd n (d n))) ≤
        ((chowClass (d n) f).card : ℝ)))
      atTop (nhds 1) := by
  classical
  obtain ⟨h2d, _, hm_div⟩ := hd
  let ΔA : ℕ → ℝ := fun n => A_nd n (d n + 1) - A_nd n (d n)
  let M : ℕ → ℝ := fun n => (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - η * ΔA n)
  have hprob_compl : ∀ n : ℕ,
      uniformBoolProb n (fun f => M n ≤ ((chowClass (d n) f).card : ℝ)) =
        1 - uniformBoolProb n (fun f => ((chowClass (d n) f).card : ℝ) < M n) := by
    intro n
    unfold uniformBoolProb
    have hcard : (Finset.univ.filter (fun f : BoolFun n => M n ≤ ((chowClass (d n) f).card : ℝ))).card +
        (Finset.univ.filter (fun f : BoolFun n => ((chowClass (d n) f).card : ℝ) < M n)).card =
        Fintype.card (BoolFun n) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun f : BoolFun n => M n ≤ ((chowClass (d n) f).card : ℝ)))
          (Finset.univ.filter (fun f : BoolFun n => ((chowClass (d n) f).card : ℝ) < M n)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => not_lt.mpr h1 h2)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : Finset.univ.filter (fun f : BoolFun n => M n ≤ ((chowClass (d n) f).card : ℝ)) ∪
          Finset.univ.filter (fun f : BoolFun n => ((chowClass (d n) f).card : ℝ) < M n) =
          Finset.univ := by
        ext f; simp [le_or_gt]
      rw [hunion, Finset.card_univ]
    have hpos : (Fintype.card (BoolFun n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos (α := BoolFun n)).ne'
    have hcast : ((Finset.univ.filter (fun f : BoolFun n => M n ≤ ((chowClass (d n) f).card : ℝ))).card : ℝ) +
        ((Finset.univ.filter (fun f : BoolFun n => ((chowClass (d n) f).card : ℝ) < M n)).card : ℝ) =
        (Fintype.card (BoolFun n) : ℝ) := by exact_mod_cast hcard
    field_simp [hpos]; linarith
  change Tendsto (fun n : ℕ => uniformBoolProb n (fun f => M n ≤ ((chowClass (d n) f).card : ℝ))) atTop (nhds 1)
  simp_rw [hprob_compl]
  suffices hzero : Tendsto (fun n : ℕ =>
      uniformBoolProb n (fun f => ((chowClass (d n) f).card : ℝ) < M n)) atTop (nhds 0) by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
    rwa [sub_zero] at h
  have hlog_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / ΔA n) atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ => 2 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_log_add_two_div_n.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [h2d] with n hn
      have hΔ : (n : ℝ) / 2 ≤ ΔA n := deltaA_ge_half_n hn
      have hpos : (0 : ℝ) < ΔA n := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have : (0 : ℝ) < (n : ℝ) / 2 := by linarith
        linarith
      exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) hpos.le
    · filter_upwards [h2d, Filter.eventually_ge_atTop 1] with n hn hn1
      have hΔ : (n : ℝ) / 2 ≤ ΔA n := deltaA_ge_half_n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      calc Real.log ((n : ℝ) + 2) / ΔA n
          ≤ Real.log ((n : ℝ) + 2) / ((n : ℝ) / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hΔ
        _ = 2 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) := by ring
  have hcomb : Tendsto (fun n : ℕ =>
      (Real.log 3 + 2) * ((m_nd n (d n) : ℝ) / ΔA n) + 2 * (Real.log ((n : ℝ) + 2) / ΔA n))
      atTop (nhds 0) := by
    simpa using (hm_div.const_mul (Real.log 3 + 2)).add (hlog_div.const_mul 2)
  have hsmall_exp : ∀ᶠ n : ℕ in atTop,
      (Real.log 3 + 2) * ((m_nd n (d n) : ℝ) / ΔA n) + 2 * (Real.log ((n : ℝ) + 2) / ΔA n) ≤
        η * Real.log 2 / 2 :=
    hcomb.eventually (Iic_mem_nhds (by positivity))
  have hupper_tendsto : Tendsto (fun n : ℕ =>
      Real.exp (-(η * Real.log 2 / 4) * (n : ℝ)) + 1 / ((n : ℝ) + 2) ^ 2) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ => Real.exp (-(η * Real.log 2 / 4) * (n : ℝ))) atTop (nhds 0) := by
      have hneg : Tendsto (fun n : ℕ => -(η * Real.log 2 / 4) * (n : ℝ)) atTop atBot := by
        have : Tendsto (fun n : ℕ => (η * Real.log 2 / 4) * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
        exact (tendsto_neg_atTop_atBot.comp this).congr (fun n => by dsimp; ring)
      exact Real.tendsto_exp_atBot.comp hneg
    have ht2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) atTop (nhds 0) := by
      have hsq : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hsq
    simpa using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards with n
    unfold uniformBoolProb
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [h2d, hsmall_exp, Filter.eventually_ge_atTop 2] with n hn hse hn2
    set m := m_nd n (d n)
    set R : ℝ := (m : ℝ) + Real.log ((n : ℝ) + 2)
    have hR_pos : 0 < R := by
      have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    have hM_nn : 0 ≤ M n := by dsimp [M]; positivity
    have hbound := prob_small_chowClass_le (n := n) (d := d n) (by omega) R (M n) hR_pos hM_nn
    change uniformBoolProb n (fun f => ((chowClass (d n) f).card : ℝ) < M n) ≤ _
    refine le_trans hbound (add_le_add ?_ ?_)
    · -- First term: 3^m * 2^{A_{n,d}} * exp(2 √(R m)) * M / 2^{2^n} ≤ exp(-(η log 2 / 4) n)
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
      have hcancel : (2 : ℝ) ^ (A_nd n (d n)) * M n / (2 : ℝ) ^ (2 ^ n) =
          (2 : ℝ) ^ (-(η * ΔA n)) := by
        dsimp [M]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2),
            ← Real.rpow_natCast (2 : ℝ) (2 ^ n),
            ← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      have hlhs : ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n (d n)) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) * M n) /
          (2 : ℝ) ^ (2 ^ n) =
          Real.exp ((m : ℝ) * Real.log 3 + 2 * Real.sqrt (R * (m : ℝ)) - η * ΔA n * Real.log 2) := by
        have h1 : ((3 : ℝ) ^ m * (2 : ℝ) ^ (A_nd n (d n)) * Real.exp (2 * Real.sqrt (R * (m : ℝ))) * M n) /
            (2 : ℝ) ^ (2 ^ n) =
            (3 : ℝ) ^ m * Real.exp (2 * Real.sqrt (R * (m : ℝ))) *
              ((2 : ℝ) ^ (A_nd n (d n)) * M n / (2 : ℝ) ^ (2 ^ n)) := by ring
        rw [h1, hcancel, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
        have h3m : (3 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 3) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 3), mul_comm]
        rw [h3m, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hlhs]
      apply Real.exp_le_exp.mpr
      have hsqrt_le : Real.sqrt (R * (m : ℝ)) ≤ R := by
        have hm_le_R : (m : ℝ) ≤ R := by
          dsimp [R]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
        calc Real.sqrt (R * (m : ℝ)) ≤ Real.sqrt (R * R) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm_le_R hR_pos.le)
          _ = R := Real.sqrt_mul_self hR_pos.le
      have hΔ_pos : 0 < ΔA n := by
        have hΔ := deltaA_ge_half_n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have : (0 : ℝ) < (n : ℝ) / 2 := by linarith
        linarith
      have hmul : (Real.log 3 + 2) * (m : ℝ) + 2 * Real.log ((n : ℝ) + 2) ≤
          (η * Real.log 2 / 2) * ΔA n := by
        have := mul_le_mul_of_nonneg_right hse hΔ_pos.le
        have heq : ((Real.log 3 + 2) * ((m : ℝ) / ΔA n) + 2 * (Real.log ((n : ℝ) + 2) / ΔA n)) * ΔA n =
            (Real.log 3 + 2) * (m : ℝ) + 2 * Real.log ((n : ℝ) + 2) := by
          field_simp [hΔ_pos.ne']
        linarith
      have hΔ_ge : (n : ℝ) / 2 ≤ ΔA n := deltaA_ge_half_n hn
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hR_eq : R = (m : ℝ) + Real.log ((n : ℝ) + 2) := rfl
      have hηlog : (η * Real.log 2 / 2) * ((n : ℝ) / 2) ≤ (η * Real.log 2 / 2) * ΔA n :=
        mul_le_mul_of_nonneg_left hΔ_ge (by positivity)
      linarith
    · -- Second term: 2^m * exp(-2 R) ≤ 1 / (n + 2)^2
      have h2_le_e2 : (2 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have h2m : (2 : ℝ) ^ m * Real.exp (-2 * (m : ℝ)) ≤ 1 := by
        calc (2 : ℝ) ^ m * Real.exp (-2 * (m : ℝ))
            ≤ (Real.exp 2) ^ m * Real.exp (-2 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2_le_e2 m) (by positivity)
          _ = Real.exp (2 * (m : ℝ)) * Real.exp (-2 * (m : ℝ)) := by
              rw [← Real.exp_natCast_mul]; congr 2; ring
          _ = 1 := by rw [← Real.exp_add]; simp
      have hexpR : Real.exp (-2 * R) = Real.exp (-2 * (m : ℝ)) * (1 / ((n : ℝ) + 2) ^ 2) := by
        dsimp [R]
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [mul_add, Real.exp_add]
        congr 1
        have : -2 * Real.log ((n : ℝ) + 2) = Real.log (((n : ℝ) + 2) ^ (-2 : ℤ)) := by
          rw [Real.log_zpow]; push_cast; ring
        rw [this, Real.exp_log (by positivity), zpow_neg, zpow_two, one_div, sq]
      rw [hexpR, ← mul_assoc]
      calc (2 : ℝ) ^ m * Real.exp (-2 * (m : ℝ)) * (1 / ((n : ℝ) + 2) ^ 2)
          ≤ 1 * (1 / ((n : ℝ) + 2) ^ 2) := mul_le_mul_of_nonneg_right h2m (by positivity)
        _ = 1 / ((n : ℝ) + 2) ^ 2 := one_mul _

/-! ## 4. Hard direction and recursive hypothesis tree -/

/-- **Node H0 (Level 1 open hypothesis — conditional anti-concentration)**:
    For every subthreshold profile sequence `d` and every `ε > 0`, the conditional collision
    probability of the level-`(d+1)` Chow vector inside `[f]_d` is w.h.p. at most
    `2^{-(1 - ε)(A_{n, d+1} - A_{n, d})}`. -/
def ConditionalAntiConcentrationHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      condCollisionProb (d n) f ≤
        (2 : ℝ) ^ (-(1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)))))
      atTop (nhds 1)

/-- **Hard direction (proved from H0)**:
    Under `ConditionalAntiConcentrationHypothesis`, for every subthreshold profile sequence `d`
    and every `ε > 0`, w.h.p. `log₂ N_{d(n)}(f) ≥ (1 - ε)(A_{n, d(n)+1} - A_{n, d(n)})`. -/
theorem thm_approximationProfile_lower (hH0 : ConditionalAntiConcentrationHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hH0 d hd ε hε) tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    unfold uniformBoolProb
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (fun f hf => by
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcp_pos : 0 < condCollisionProb (d n) f := condCollisionProb_pos (d n) f
    have hcs := approximationProfile_ge_inv_condCollisionProb (d n) f
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - ε) * (A_nd n (d n + 1) - A_nd n (d n))) := by positivity
    have hge : (2 : ℝ) ^ ((1 - ε) * (A_nd n (d n + 1) - A_nd n (d n))) ≤
        (approximationProfile (d n) f : ℝ) := by
      calc (2 : ℝ) ^ ((1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)))
          = ((2 : ℝ) ^ (-(1 - ε) * (A_nd n (d n + 1) - A_nd n (d n))))⁻¹ := by
            rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ ≤ (condCollisionProb (d n) f)⁻¹ := inv_anti₀ hcp_pos hf.2
        _ ≤ (approximationProfile (d n) f : ℝ) := hcs
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2pos hge
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    exact hlog)
  · filter_upwards with n
    unfold uniformBoolProb
    have hle : (Finset.univ.filter (fun f : BoolFun n =>
        (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
          Real.logb 2 (approximationProfile (d n) f : ℝ))).card ≤ Fintype.card (BoolFun n) :=
      Finset.card_le_univ _
    exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by exact_mod_cast hle)

/-- **Normalized profile lower bound (proved from H0)**:
    w.h.p. `log₂ N_{d(n)}(f) / C(n, d(n)+1) ≥ (1 - ε)(n/2 - (d(n)+1))`. -/
theorem thm_normalizedProfile_lower (hH0 : ConditionalAntiConcentrationHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)))
      atTop (nhds 1) := by
  classical
  refine (thm_approximationProfile_lower hH0 hd hε).congr' ?_
  filter_upwards [hd.1] with n hn
  have hcho_pos : (0 : ℝ) < (Nat.choose n (d n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold uniformBoolProb
  have hset : Finset.univ.filter (fun f : BoolFun n =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)) =
      Finset.univ.filter (fun f : BoolFun n =>
        (1 - ε) * ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) ≤
          Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_nd_succ_sub]
    rw [le_div_iff₀ hcho_pos, mul_assoc]
  rw [hset]

/-- **Gaussian-scale `n/2` regime (proved from H0)**:
    When `d(n) / n → 0`, w.h.p. `log₂ N_{d(n)}(f) / C(n, d(n)+1) ≥ (1 - ε)(n/2)`. -/
theorem thm_normalizedProfile_lower_half (hH0 : ConditionalAntiConcentrationHypothesis)
    {d : ℕ → ℕ} (hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * ((n : ℝ) / 2) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)))
      atTop (nhds 1) := by
  classical
  have hsub := isSubthresholdProfileSeq_of_tendsto_zero hd0
  have hε2 : 0 < ε / 2 := half_pos hε
  by_cases hε1 : ε ≤ 1
  · have hlim : Tendsto (fun n : ℕ => ((d n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have hsum : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) atTop (nhds 0) := by
        simpa using hd0.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hsum.congr (fun n => by push_cast; ring)
    have hsmall : ∀ᶠ n : ℕ in atTop, ((d n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ε / 4 :=
      hlim.eventually (Iic_mem_nhds (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (thm_normalizedProfile_lower hH0 hsub hε2) tendsto_const_nhds ?_ ?_
    · filter_upwards [hsmall, Filter.eventually_ge_atTop 1] with n hsm hn1
      unfold uniformBoolProb
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card (fun f hf => by
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, le_trans ?_ hf.2⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hd1 : ((d n + 1 : ℕ) : ℝ) ≤ (ε / 4) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hsm
        nlinarith)
    · filter_upwards with n
      unfold uniformBoolProb
      exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (by exact_mod_cast Finset.card_le_univ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards with n
    unfold uniformBoolProb
    have hall : Finset.univ.filter (fun f : BoolFun n =>
        (1 - ε) * ((n : ℝ) / 2) ≤
          Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ)) =
        Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hneg : (1 - ε) * ((n : ℝ) / 2) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hnonneg : 0 ≤ Real.logb 2 (approximationProfile (d n) f : ℝ) / (Nat.choose n (d n + 1) : ℝ) := by
        apply div_nonneg _ (Nat.cast_nonneg _)
        apply Real.logb_nonneg (by norm_num)
        have h1 : 1 ≤ approximationProfile (d n) f := by
          unfold approximationProfile
          exact Finset.card_pos.mpr ⟨chowVector (d n + 1) f,
            Finset.mem_image.mpr ⟨f, chowClass_mem_self (d n) f, rfl⟩⟩
        exact_mod_cast h1
      exact iff_true_intro (hneg.trans hnonneg)
    rw [hall, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := BoolFun n)).ne')]

/-- **Node H1b (Level 2 open hypothesis — subthreshold expected rivals)**:
    For every subthreshold profile sequence `d` and every `δ > 0`, eventually
    `1 + expectedRivals n (d n + 1) ≤ 2^{2^n - A_{n, d n + 1} + δ (A_{n, d n + 1} - A_{n, d n})}`. -/
def SubthresholdExpectedRivalsHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      1 + expectedRivals n (d n + 1) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))

/-- **Recursive refinement step 1 (PROVED)**:
    `SubthresholdExpectedRivalsHypothesis` (H1b) + proved `typicalClass_lower_bound` (H1a)
    + proved Markov bound (`prob_condNextClassAvg_gt_le`) implies
    `ConditionalAntiConcentrationHypothesis` (H0). -/
theorem conditionalAntiConcentration_of_expectedRivals
    (hH1b : SubthresholdExpectedRivalsHypothesis) :
    ConditionalAntiConcentrationHypothesis := by
  classical
  intro d hd ε hε
  let ΔA : ℕ → ℝ := fun n => A_nd n (d n + 1) - A_nd n (d n)
  have hH1a := typicalClass_lower_bound hd (show 0 < ε / 3 by positivity)
  have hE := hH1b d hd (ε / 3) (by positivity)
  have hlog_small : ∀ᶠ n : ℕ in atTop, Real.logb 2 ((n : ℝ) + 2) ≤ (ε / 3) * ΔA n := by
    have hlim : Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
      have h := tendsto_log_add_two_div_n.div_const (Real.log 2)
      rw [zero_div] at h
      refine h.congr (fun n => by unfold Real.logb; ring)
    filter_upwards [hd.1, hlim.eventually (Iic_mem_nhds (show 0 < ε / 6 by positivity)),
        Filter.eventually_ge_atTop 1] with n hn hsm hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle : Real.logb 2 ((n : ℝ) + 2) ≤ (ε / 6) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hsm
    have hΔ := deltaA_ge_half_n hn
    nlinarith
  have hlower : Tendsto (fun n : ℕ =>
      uniformBoolProb n (fun f =>
        (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - (ε / 3) * ΔA n) ≤ ((chowClass (d n) f).card : ℝ)) -
      1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hH1a.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hE, hlog_small] with n hEn hln
    let G₁ := Finset.univ.filter (fun f : BoolFun n =>
      (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - (ε / 3) * ΔA n) ≤ ((chowClass (d n) f).card : ℝ))
    let B₂ := Finset.univ.filter (fun f : BoolFun n =>
      ((n : ℝ) + 2) * (1 + expectedRivals n (d n + 1)) < condNextClassAvg (d n) f)
    let G := Finset.univ.filter (fun f : BoolFun n =>
      condCollisionProb (d n) f ≤ (2 : ℝ) ^ (-(1 - ε) * ΔA n))
    have hsub : G₁ \ B₂ ⊆ G := by
      intro f hf
      rw [Finset.mem_sdiff] at hf
      have hf1 : (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - (ε / 3) * ΔA n) ≤ ((chowClass (d n) f).card : ℝ) :=
        (Finset.mem_filter.mp hf.1).2
      have hf2 : condNextClassAvg (d n) f ≤ ((n : ℝ) + 2) * (1 + expectedRivals n (d n + 1)) := by
        by_contra hlt; push Not at hlt
        exact hf.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [condCollisionProb_eq_div]
      have hnum : condNextClassAvg (d n) f ≤
          (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + (2 * ε / 3) * ΔA n) := by
        have hn2_eq : ((n : ℝ) + 2) = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 2)) :=
          (Real.rpow_logb (by positivity) (by norm_num) (by positivity)).symm
        calc condNextClassAvg (d n) f
            ≤ ((n : ℝ) + 2) * (1 + expectedRivals n (d n + 1)) := hf2
          _ ≤ (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 2)) *
              (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + (ε / 3) * ΔA n) := by
              rw [← hn2_eq]
              exact mul_le_mul_of_nonneg_left hEn (by positivity)
          _ = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 2) +
              ((2 : ℝ) ^ n - A_nd n (d n + 1) + (ε / 3) * ΔA n)) :=
              (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + (2 * ε / 3) * ΔA n) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc condNextClassAvg (d n) f / ((chowClass (d n) f).card : ℝ)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + (2 * ε / 3) * ΔA n) /
            (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n) - (ε / 3) * ΔA n) :=
            div_le_div₀ (by positivity) hnum (by positivity) hf1
        _ = (2 : ℝ) ^ (-(1 - ε) * ΔA n) := by
            rw [← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
            congr 1; dsimp [ΔA]; ring
    have hcard_sdiff : (G₁.card : ℝ) - (B₂.card : ℝ) ≤ (G.card : ℝ) := by
      have h1 : G₁.card ≤ (G₁ \ B₂).card + B₂.card := by
        calc G₁.card ≤ (G₁ \ B₂ ∪ B₂).card := Finset.card_le_card (fun x hx => by
              by_cases h : x ∈ B₂
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
          _ ≤ (G₁ \ B₂).card + B₂.card := Finset.card_union_le _ _
      have h2 : (G₁ \ B₂).card ≤ G.card := Finset.card_le_card hsub
      have h3 : G₁.card ≤ G.card + B₂.card := h1.trans (Nat.add_le_add_right h2 _)
      have h4 : (G₁.card : ℝ) ≤ (G.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast h3
      linarith
    have hmarkov := prob_condNextClassAvg_gt_le n (d n) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)
    unfold uniformBoolProb at hmarkov ⊢
    have hpos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : (G₁.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) -
        (B₂.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) ≤
        (G.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hcard_sdiff hpos.le
    linarith
  · filter_upwards with n
    unfold uniformBoolProb
    exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (by exact_mod_cast Finset.card_le_univ _)

/-- **Node H2a (proved outright from Appendix A `thm_lattice_vanishChow`)**:
    For `k < n`, `vanishChowLattice n k` is semistable at scale
    `Δ = 2^{A_{n, k} / (2^n - m_{n, k})}`. -/
theorem vanishChow_semistable {n k : ℕ} (hk : k < n) :
    let Δ : ℝ := (2 : ℝ) ^ (A_nd n k / ((2 ^ n - m_nd n k : ℕ) : ℝ))
    ∀ P : Submodule ℤ (IntFun n), P ≤ vanishChowLattice n k → 0 < latticeRank P →
      Δ ^ (latticeRank P) ≤ latticeDet P := by
  intro Δ P hPL hrP
  have hthm := thm_lattice_vanishChow hk hPL hrP
  have hrP_pos : (0 : ℝ) < (latticeRank P : ℝ) := by exact_mod_cast hrP
  have hmul : (latticeRank P : ℝ) * (A_nd n k / ((2 ^ n - m_nd n k : ℕ) : ℝ)) ≤
      Real.logb 2 (latticeDet P) := by
    have := (le_div_iff₀ hrP_pos).mp hthm
    linarith
  calc Δ ^ (latticeRank P)
      = (2 : ℝ) ^ ((latticeRank P : ℝ) * (A_nd n k / ((2 ^ n - m_nd n k : ℕ) : ℝ))) := by
        dsimp [Δ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), mul_comm]
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (latticeDet P)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hmul
    _ = latticeDet P := Real.rpow_logb (by positivity) (by norm_num) (latticeDet_pos P)

/-- **Node H2b (Level 3 open leaf — subthreshold lattice theta bound)**:
    Subthreshold counterpart to `ReverseMinkowskiHypothesis`. For any sequence of semistable
    integer sublattices `Λ_n ≤ IntFun n` at scales `Δ_n = 2^{A_n / (2^n - m_n)}` and finite
    sets `F_n` of nonzero `{-1, 0, 1}`-valued change functions in `Λ_n`, if `m_n / s_n → 0`
    for a positive slack scale `s_n`, then for every `δ > 0`, eventually
    `1 + ∑_{φ ∈ F_n} 2^{-‖φ‖²} ≤ 2^{2^n - A_n + δ s_n}`. -/
def SubthresholdLatticeThetaHypothesis : Prop :=
  ∀ (Λ : ∀ n : ℕ, Submodule ℤ (IntFun n)) (A s : ℕ → ℝ) (m : ℕ → ℕ)
    (F : ∀ n : ℕ, Finset (IntFun n)),
    (∀ᶠ n in atTop, m n < 2 ^ n ∧ 0 < s n) →
    Tendsto (fun n : ℕ => (m n : ℝ) / s n) atTop (nhds 0) →
    (∀ᶠ n in atTop, ∀ P : Submodule ℤ (IntFun n), P ≤ Λ n → 0 < latticeRank P →
      ((2 : ℝ) ^ (A n / ((2 ^ n - m n : ℕ) : ℝ))) ^ (latticeRank P) ≤ latticeDet P) →
    (∀ᶠ n in atTop, ∀ φ ∈ F n, isChangeFun φ ∧ φ ≠ 0 ∧ φ ∈ Λ n) →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop,
        1 + ∑ φ ∈ F n, (2 : ℝ) ^ (-normSqR (intToReal n φ)) ≤
          (2 : ℝ) ^ ((2 : ℝ) ^ n - A n + δ * s n)

/-- **Recursive refinement step 2 (PROVED)**:
    `SubthresholdLatticeThetaHypothesis` (H2b) + proved `vanishChow_semistable` (H2a)
    + proved `expectedRivals_eq` implies `SubthresholdExpectedRivalsHypothesis` (H1b). -/
theorem subthresholdExpectedRivals_of_latticeTheta
    (hTheta : SubthresholdLatticeThetaHypothesis) :
    SubthresholdExpectedRivalsHypothesis := by
  intro d hd δ hδ
  obtain ⟨h2d, hgap, hm_div⟩ := hd
  let ΔA : ℕ → ℝ := fun n => A_nd n (d n + 1) - A_nd n (d n)
  have hm_lt : ∀ᶠ n in atTop, m_nd n (d n + 1) < 2 ^ n ∧ 0 < ΔA n := by
    filter_upwards [h2d] with n hn
    constructor
    · have hlt : m_nd n (d n + 1) < m_nd n n := by
        unfold m_nd
        have hmem : n ∈ Finset.range (n + 1) \ Finset.range (d n + 1 + 1) := by
          simp only [Finset.mem_sdiff, Finset.mem_range]; omega
        have hdiff : ∑ j ∈ Finset.range (n + 1) \ Finset.range (d n + 1 + 1), Nat.choose n j +
            ∑ j ∈ Finset.range (d n + 1 + 1), Nat.choose n j =
            ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
          Finset.sum_sdiff (Finset.range_mono (by omega))
        have hpos : 0 < ∑ j ∈ Finset.range (n + 1) \ Finset.range (d n + 1 + 1), Nat.choose n j :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨n, hmem, by simp⟩
        omega
      have htot : m_nd n n = 2 ^ n := by
        unfold m_nd; exact Nat.sum_range_choose n
      omega
    · have hΔ := deltaA_ge_half_n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith
  have hm_succ_div : Tendsto (fun n : ℕ => (m_nd n (d n + 1) : ℝ) / ΔA n) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hgap
    have hsum := hm_div.add hinv
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [h2d] with n hn
    have hm_step : (m_nd n (d n + 1) : ℝ) = (m_nd n (d n) : ℝ) + (Nat.choose n (d n + 1) : ℝ) := by
      unfold m_nd; rw [Finset.sum_range_succ]; push_cast; rfl
    have hcho_pos : (0 : ℝ) < (Nat.choose n (d n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hΔ_eq : ΔA n = ((n : ℝ) / 2 - ((d n + 1 : ℕ) : ℝ)) * (Nat.choose n (d n + 1) : ℝ) :=
      A_nd_succ_sub n (d n)
    rw [hm_step, add_div]
    congr 1
    rw [hΔ_eq]; field_simp [hcho_pos.ne']
  have hsemi : ∀ᶠ n in atTop, ∀ P : Submodule ℤ (IntFun n),
      P ≤ vanishChowLattice n (d n + 1) → 0 < latticeRank P →
      ((2 : ℝ) ^ (A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ))) ^ (latticeRank P) ≤
        latticeDet P := by
    filter_upwards [h2d] with n hn
    exact vanishChow_semistable (by omega)
  have hF : ∀ᶠ n in atTop, ∀ φ ∈ T_d n (d n + 1),
      isChangeFun φ ∧ φ ≠ 0 ∧ φ ∈ vanishChowLattice n (d n + 1) := by
    filter_upwards with n φ hφ
    exact mem_T_d.mp hφ
  have hres := hTheta (fun n => vanishChowLattice n (d n + 1)) (fun n => A_nd n (d n + 1))
    ΔA (fun n => m_nd n (d n + 1)) (fun n => T_d n (d n + 1)) hm_lt hm_succ_div hsemi hF δ hδ
  filter_upwards [hres] with n hn
  rw [expectedRivals_eq]
  have hsum_eq : ∑ φ ∈ T_d n (d n + 1), (2 : ℝ) ^ (-(supportWeight φ : ℝ)) =
      ∑ φ ∈ T_d n (d n + 1), (2 : ℝ) ^ (-normSqR (intToReal n φ)) := by
    apply Finset.sum_congr rfl
    intro φ hφ
    rw [normSqR_of_isChangeFun (mem_T_d.mp hφ).1]
  rw [hsum_eq]
  exact hn

/-- **End-to-end hard direction from the single open leaf `SubthresholdLatticeThetaHypothesis`**. -/
theorem thm_approximationProfile_lower_of_latticeTheta
    (hTheta : SubthresholdLatticeThetaHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) :=
  thm_approximationProfile_lower
    (conditionalAntiConcentration_of_expectedRivals
      (subthresholdExpectedRivals_of_latticeTheta hTheta)) hd hε

/-- **Node H2c (Equivalent probabilistic open leaf — global Chow-vector collision bound)**:
    For independent uniformly random `f, g ∈ BoolFun n`,
    `Pr(C_{d+1}(f) = C_{d+1}(g)) ≤ 2^{-A_{n, d+1} + δ (A_{n, d+1} - A_{n, d})}`. -/
def ChowCollisionHypothesis : Prop :=
  ∀ (d : ℕ → ℕ), IsSubthresholdProfileSeq d → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
          SameChowUpTo (d n + 1) p.1 p.2)).card : ℝ) / ((Fintype.card (BoolFun n) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n)))

/-- Exact identity relating global Chow collision probability to `expectedRivals`. -/
lemma collisionProb_eq_expectedRivals (n k : ℕ) :
    ((Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
        SameChowUpTo k p.1 p.2)).card : ℝ) / ((Fintype.card (BoolFun n) : ℝ) ^ 2) =
      (1 + expectedRivals n k) / (2 : ℝ) ^ (2 ^ n) := by
  classical
  have hcard_pairs : (Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
      SameChowUpTo k p.1 p.2)).card =
      ∑ f : BoolFun n, (chowClass k f).card := by
    rw [show (Finset.univ : Finset (BoolFun n × BoolFun n)) =
        (Finset.univ : Finset (BoolFun n)) ×ˢ (Finset.univ : Finset (BoolFun n)) from rfl]
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.card_filter]
    rfl
  have hsum : (∑ f : BoolFun n, ((chowClass k f).card : ℝ)) =
      (1 + expectedRivals n k) * (Fintype.card (BoolFun n) : ℝ) := by
    unfold expectedRivals
    have hpos : (Fintype.card (BoolFun n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos (α := BoolFun n)).ne'
    have hsub : ∑ f : BoolFun n, (((chowClass k f).card - 1 : ℕ) : ℝ) =
        (∑ f : BoolFun n, ((chowClass k f).card : ℝ)) - (Fintype.card (BoolFun n) : ℝ) := by
      have h1 : ∀ f : BoolFun n, (((chowClass k f).card - 1 : ℕ) : ℝ) =
          ((chowClass k f).card : ℝ) - 1 := fun f => by
        rw [Nat.cast_sub (chowClass_card_pos k f), Nat.cast_one]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsub]; field_simp [hpos]; ring
  have hcard_bf : (Fintype.card (BoolFun n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [card_boolFun]; push_cast; rfl
  rw [hcard_pairs, Nat.cast_sum, hsum, sq, mul_div_mul_right _ _ (by rw [hcard_bf]; positivity),
      hcard_bf]

/-- **Exact equivalence (PROVED)**: `SubthresholdExpectedRivalsHypothesis` (H1b) is
    equivalent to `ChowCollisionHypothesis` (H2c). -/
theorem subthresholdExpectedRivals_iff_chowCollision :
    SubthresholdExpectedRivalsHypothesis ↔ ChowCollisionHypothesis := by
  constructor <;> intro h d hd δ hδ
  · filter_upwards [h d hd δ hδ] with n hn
    rw [collisionProb_eq_expectedRivals]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    rw [div_le_iff₀ hpos]
    calc 1 + expectedRivals n (d n + 1)
        ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := hn
      _ = (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) *
          (2 : ℝ) ^ (2 ^ n) := by
          rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n), ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
  · filter_upwards [h d hd δ hδ] with n hn
    rw [collisionProb_eq_expectedRivals] at hn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hmul := (div_le_iff₀ hpos).mp hn
    calc 1 + expectedRivals n (d n + 1)
        ≤ (2 : ℝ) ^ (-A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) *
          (2 : ℝ) ^ (2 ^ n) := hmul
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ n - A_nd n (d n + 1) + δ * (A_nd n (d n + 1) - A_nd n (d n))) := by
          rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n), ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
          congr 1; push_cast; ring


/-! ## 5. Attempted derivation of H2b from ReverseMinkowskiHypothesis and the large-weight tail -/

/-- The Reverse Minkowski Gaussian decay parameter `α = π τ² / Δ²` for a lattice `Λ ≤ IntFun n`
    at scale `Δ = 2^{A / (2^n - m)}`, where `τ = 10 (log (rank Λ) + 2)`. -/
noncomputable def rmDecayParam {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ) : ℝ :=
  Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 /
    ((2 : ℝ) ^ (A / ((2 ^ n - m : ℕ) : ℝ))) ^ 2

/-- Short-vector subset of `F` controlled by `ReverseMinkowskiHypothesis`: vectors whose
    weight ratio `exp ((α - log 2) ‖v‖²)` is at most `2^{2^n - A}`. -/
noncomputable def rmShortVectors {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (F : Finset (IntFun n)) : Finset (IntFun n) := by
  classical
  exact F.filter (fun v =>
    (rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v) ≤
      ((2 : ℝ) ^ n - A) * Real.log 2)

/-- Large-weight tail of `F` outside the `ReverseMinkowskiHypothesis` weight budget:
    vectors with `(α - log 2) ‖v‖² > (2^n - A) log 2`. -/
noncomputable def rmLargeWeightTail {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (F : Finset (IntFun n)) : Finset (IntFun n) := by
  classical
  exact F.filter (fun v =>
    ((2 : ℝ) ^ n - A) * Real.log 2 <
      (rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v))

/-- Exact partition of `∑_{v ∈ F} 2^{-‖v‖²}` into short vectors and the large-weight tail. -/
lemma rmShortVectors_add_rmLargeWeightTail {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (F : Finset (IntFun n)) :
    ∑ v ∈ F, (2 : ℝ) ^ (-normSqR (intToReal n v)) =
      (∑ v ∈ rmShortVectors Λ A m F, (2 : ℝ) ^ (-normSqR (intToReal n v))) +
      (∑ v ∈ rmLargeWeightTail Λ A m F, (2 : ℝ) ^ (-normSqR (intToReal n v))) := by
  classical
  unfold rmShortVectors rmLargeWeightTail
  have hnot : F.filter (fun v =>
      ((2 : ℝ) ^ n - A) * Real.log 2 <
        (rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v)) =
      F.filter (fun v => ¬ ((rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v) ≤
        ((2 : ℝ) ^ n - A) * Real.log 2)) := by
    ext v; simp [not_le]
  rw [hnot]
  exact (Finset.sum_filter_add_sum_filter_not F _ _).symm

/-- **Above-threshold vanishing of the large-weight tail (PROVED OUTRIGHT)**:
    Whenever `rmDecayParam Λ A m ≤ log 2` and `A ≤ 2^n`, `rmLargeWeightTail Λ A m F = ∅`. -/
theorem rmLargeWeightTail_eq_empty_of_superthreshold {n : ℕ} (Λ : Submodule ℤ (IntFun n))
    (A : ℝ) (m : ℕ) (F : Finset (IntFun n))
    (hα : rmDecayParam Λ A m ≤ Real.log 2) (hA : A ≤ (2 : ℝ) ^ n) :
    rmLargeWeightTail Λ A m F = ∅ := by
  classical
  unfold rmLargeWeightTail
  rw [Finset.filter_eq_empty_iff]
  intro v _
  rw [not_lt]
  have hnorm_nn : 0 ≤ normSqR (intToReal n v) := by
    unfold normSqR dotR; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hlhs : (rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) hnorm_nn
  have hrhs : 0 ≤ ((2 : ℝ) ^ n - A) * Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr hA) (Real.log_pos (by norm_num)).le
  linarith

/-- **Short-vector bound from `ReverseMinkowskiHypothesis` (PROVED)**:
    For any lattice `Λ ≤ IntFun n` semistable at `Δ = 2^{A / (2^n - m)}` and any finite
    set `F ⊆ Λ \ {0}`, `ReverseMinkowskiHypothesis` bounds the short-vector sum by
    `(1/2) * 2^{2^n - A}`. -/
theorem rmShortVectors_sum_le_of_reverseMinkowski
    (hRM : ReverseMinkowskiHypothesis) {n : ℕ} (Λ : Submodule ℤ (IntFun n)) (A : ℝ) (m : ℕ)
    (hsemi : ∀ P : Submodule ℤ (IntFun n), P ≤ Λ → 0 < latticeRank P →
      ((2 : ℝ) ^ (A / ((2 ^ n - m : ℕ) : ℝ))) ^ (latticeRank P) ≤ latticeDet P)
    (F : Finset (IntFun n)) (hF : ∀ v ∈ F, v ∈ Λ ∧ v ≠ 0) :
    ∑ v ∈ rmShortVectors Λ A m F, (2 : ℝ) ^ (-normSqR (intToReal n v)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ n - A) := by
  classical
  let Δ : ℝ := (2 : ℝ) ^ (A / ((2 ^ n - m : ℕ) : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hRM_short := hRM n Λ Δ hΔ_pos hsemi (rmShortVectors Λ A m F)
    (fun v hv => hF v (Finset.mem_filter.mp hv).1)
  calc ∑ v ∈ rmShortVectors Λ A m F, (2 : ℝ) ^ (-normSqR (intToReal n v))
      = ∑ v ∈ rmShortVectors Λ A m F,
          Real.exp ((rmDecayParam Λ A m - Real.log 2) * normSqR (intToReal n v)) *
          Real.exp (-Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 *
            (normSqR (intToReal n v) / Δ ^ 2)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Real.exp_add, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
        congr 1
        dsimp [rmDecayParam, Δ]
        ring
    _ ≤ ∑ v ∈ rmShortVectors Λ A m F,
          (2 : ℝ) ^ ((2 : ℝ) ^ n - A) *
          Real.exp (-Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 *
            (normSqR (intToReal n v) / Δ ^ 2)) := by
        apply Finset.sum_le_sum
        intro v hv
        have hcond := (Finset.mem_filter.mp hv).2
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        linarith
    _ = (2 : ℝ) ^ ((2 : ℝ) ^ n - A) *
          ∑ v ∈ rmShortVectors Λ A m F,
            Real.exp (-Real.pi * (10 * (Real.log (latticeRank Λ : ℝ) + 2)) ^ 2 *
              (normSqR (intToReal n v) / Δ ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hRM_short (by positivity)
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ n - A) := by ring

/-- Lower bound on the rank of `vanishChowLattice n k`: the `2^n - m_{n, k}` Fourier
    characters `chiZ T` with `|T| > k` are linearly independent elements of `Λ_k`. -/
lemma vanishChowLattice_rank_ge (n k : ℕ) :
    2 ^ n - m_nd n k ≤ latticeRank (vanishChowLattice n k) := by
  classical
  let H : Finset (Finset (Fin n)) := Finset.univ.filter (fun T : Finset (Fin n) => k < T.card)
  let v : {T : Finset (Fin n) // T ∈ H} → vanishChowLattice n k := fun T =>
    ⟨chiZ T.1, by
      intro S hS
      have hne : T.1 ≠ S := by
        intro hEq; subst hEq
        exact absurd hS (not_le.mpr (Finset.mem_filter.mp T.2).2)
      rw [orthogonalityZ]; simp [hne]⟩
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc T
    have hval : ∑ x : Cube n, ((∑ U : {T // T ∈ H}, c U • (v U : IntFun n)) x) * chiZ T.1 x = 0 := by
      have h0 : (∑ U : {T // T ∈ H}, c U • (v U : IntFun n)) = 0 := by
        have := congrArg (fun u : vanishChowLattice n k => (u : IntFun n)) hc
        simpa using this
      rw [h0]; simp
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hval
    rw [Finset.sum_comm] at hval
    have hterm : ∀ U : {T // T ∈ H},
        ∑ x : Cube n, c U * chiZ U.1 x * chiZ T.1 x =
          if U = T then c T * (2 ^ n : ℤ) else 0 := by
      intro U
      simp_rw [mul_assoc, ← Finset.mul_sum, orthogonalityZ]
      by_cases hUT : U = T
      · subst hUT; simp
      · have hne : U.1 ≠ T.1 := fun h => hUT (Subtype.ext h)
        simp [hUT, hne]
    dsimp only [v] at hval
    simp_rw [hterm] at hval; simpa using hval
  have hcard_le : Fintype.card {T : Finset (Fin n) // T ∈ H} ≤
      latticeRank (vanishChowLattice n k) := by
    unfold latticeRank
    exact hli.fintype_card_le_finrank
  have hcard_H : Fintype.card {T : Finset (Fin n) // T ∈ H} = 2 ^ n - m_nd n k := by
    rw [Fintype.card_coe]
    have hpart : (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card + H.card =
        (Finset.univ : Finset (Finset (Fin n))).card := by
      have hnot : H = Finset.univ.filter (fun T : Finset (Fin n) => ¬ T.card ≤ k) := by
        ext T; simp [H, not_le]
      rw [hnot, Finset.card_filter_add_card_filter_not]
    have hle_card : (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card = m_nd n k :=
      card_subsets_le n k
    have huniv : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
      simp [Fintype.card_finset]
    omega
  omega

/-- Elementary binomial tail bound: for `4 * k ≤ n`, `C(n, k) / 2^n ≤ ((3/4) * 2^{1/4})^n`. -/
lemma choose_div_two_pow_le {n k : ℕ} (hk : 4 * k ≤ n) :
    (Nat.choose n k : ℝ) / (2 : ℝ) ^ n ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
  have hbin : (Nat.choose n k : ℝ) * (1 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ n := by
    have h1 : (1 / 2 : ℝ) ^ k * (Nat.choose n k : ℝ) ≤
        ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) := by
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun j => (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ))
        (fun j _ => by positivity) hmem
      simpa using hle
    have h2 : ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) =
        ((1 / 2 : ℝ) + 1) ^ n := (add_pow (1 / 2 : ℝ) 1 n).symm
    have h3 : ((1 / 2 : ℝ) + 1) ^ n = (3 / 2 : ℝ) ^ n := by norm_num
    linarith
  have hC : (Nat.choose n k : ℝ) ≤ (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbin (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
    have hcancel : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linarith [show (Nat.choose n k : ℝ) * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = (Nat.choose n k : ℝ) by
      rw [mul_assoc, hcancel, mul_one]]
  have h2k : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) n,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hkR : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    linarith
  calc (Nat.choose n k : ℝ) / (2 : ℝ) ^ n
      ≤ ((3 / 2 : ℝ) ^ n * (2 : ℝ) ^ k) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ ((3 / 2 : ℝ) ^ n * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2k (by positivity)) (by positivity)
    _ = ((3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
        rw [← mul_pow, ← div_pow]; congr 1; ring

lemma three_quarters_mul_two_rpow_quarter_lt_one :
    (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) < 1 := by
  have hpos : 0 < (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hpow : ((3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 1 ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hge; push Not at hge
  have : 1 ^ 4 ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
  linarith

/-- For `d(n) / n → 0`, `m_{n, d(n)+1} / 2^n → 0` and `A_{n, d(n)+1} / 2^n → 0`. -/
lemma tendsto_m_nd_and_A_nd_div_two_pow_zero {d : ℕ → ℕ}
    (hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (m_nd n (d n + 1) : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => A_nd n (d n + 1) / (2 : ℝ) ^ n) atTop (nhds 0) := by
  let r : ℝ := (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := three_quarters_mul_two_rpow_quarter_lt_one
  have hsmall : ∀ᶠ n : ℕ in atTop, 4 * (d n + 1) + 4 ≤ n := by
    have hlim : Tendsto (fun n : ℕ => ((d n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
      have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [add_div] using hd0.add h2
    filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (d n : ℝ) + 2 < (1 / 4 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hn
    have h4 : (4 * (d n + 1) + 4 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h4.le
  have hnr : Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) atTop (nhds 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt
    simpa [pow_one] using h
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnr ?_ ?_
    · filter_upwards with n; positivity
    · filter_upwards [hsmall] with n hn
      have hm_le : m_nd n (d n + 1) ≤ (d n + 2) * Nat.choose n (d n + 1) := by
        unfold m_nd
        calc ∑ j ∈ Finset.range (d n + 1 + 1), Nat.choose n j
            ≤ ∑ _j ∈ Finset.range (d n + 1 + 1), Nat.choose n (d n + 1) :=
              Finset.sum_le_sum (fun j hj =>
                choose_mono_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by omega))
          _ = (d n + 2) * Nat.choose n (d n + 1) := by simp
      have hcho := choose_div_two_pow_le (n := n) (k := d n + 1) (by omega)
      have hd2 : ((d n + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d n + 2 ≤ n)
      calc (m_nd n (d n + 1) : ℝ) / (2 : ℝ) ^ n
          ≤ ((d n + 2 : ℕ) : ℝ) * ((Nat.choose n (d n + 1) : ℝ) / (2 : ℝ) ^ n) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast hm_le) (by positivity)
        _ ≤ (n : ℝ) * r ^ n := by gcongr
  · have hnr2 : Tendsto (fun n : ℕ => ((n : ℝ) / (4 * r)) * r ^ n) atTop (nhds 0) := by
      have h := hnr.const_mul (1 / (4 * r))
      rw [mul_zero] at h
      refine h.congr (fun n => by ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnr2 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [A_nd_eq hn]; positivity
    · filter_upwards [hsmall] with n hn
      have hn1 : 1 ≤ n := by omega
      rw [A_nd_eq hn1]
      have hcho := choose_div_two_pow_le (n := n - 1) (k := d n + 1) (by omega)
      have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      have hrpow : r ^ (n - 1) = r ^ n / r := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        field_simp [hr_pos.ne']
      calc ((n : ℝ) / 2 * (Nat.choose (n - 1) (d n + 1) : ℝ)) / (2 : ℝ) ^ n
          = ((n : ℝ) / 4) * ((Nat.choose (n - 1) (d n + 1) : ℝ) / (2 : ℝ) ^ (n - 1)) := by
            rw [h2pow]; ring
        _ ≤ ((n : ℝ) / 4) * r ^ (n - 1) := by gcongr
        _ = ((n : ℝ) / (4 * r)) * r ^ n := by rw [hrpow]; ring

/-- **Quantitative breakdown of Reverse Minkowski below threshold (PROVED OUTRIGHT)**:
    When `d(n) / n → 0`, the Reverse Minkowski decay parameter `α_n = π τ_n² / Δ_n²` for
    `vanishChowLattice n (d n + 1)` diverges to `+∞` (in particular, eventually `α_n > log 2`,
    reversing the sign of `α_n - log 2` relative to Section 3's Lemma 3.1). -/
theorem tendsto_rmDecayParam_atTop_subthreshold {d : ℕ → ℕ}
    (hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      rmDecayParam (vanishChowLattice n (d n + 1)) (A_nd n (d n + 1)) (m_nd n (d n + 1)))
      atTop atTop := by
  obtain ⟨hm0, hA0⟩ := tendsto_m_nd_and_A_nd_div_two_pow_zero hd0
  have hmlt : ∀ᶠ n : ℕ in atTop, (m_nd n (d n + 1) : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 :=
    hm0.eventually (Iic_mem_nhds (by norm_num))
  have hAlt : ∀ᶠ n : ℕ in atTop, A_nd n (d n + 1) / (2 : ℝ) ^ n ≤ 1 / 2 :=
    hA0.eventually (Iic_mem_nhds (by norm_num))
  have hlow : Tendsto (fun n : ℕ => Real.pi * (10 * ((n - 1 : ℝ) * Real.log 2 + 2)) ^ 2 / 4)
      atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => 10 * (((n : ℝ) - 1) * Real.log 2 + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (Real.log_pos (by norm_num))).atTop_add tendsto_const_nhds)
    have hsq : Tendsto (fun n : ℕ => (10 * (((n : ℝ) - 1) * Real.log 2 + 2)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact (Tendsto.const_mul_atTop Real.pi_pos hsq).atTop_div_const (by norm_num : (0 : ℝ) < 4)
  refine Filter.tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [hmlt, hAlt, Filter.eventually_ge_atTop 2] with n hmn hAn hn2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hm_le : (m_nd n (d n + 1) : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := (div_le_iff₀ h2pos).mp hmn
  have hA_le : A_nd n (d n + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := (div_le_iff₀ h2pos).mp hAn
  have hM_ge : (2 : ℝ) ^ (n - 1) ≤ ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ) := by
    have hm_nat : m_nd n (d n + 1) ≤ 2 ^ n := by
      have : (m_nd n (d n + 1) : ℝ) ≤ (2 : ℝ) ^ n := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hm_nat]
    have h2split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    push_cast; linarith
  have hM_pos : (0 : ℝ) < ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hΔ_le : (2 : ℝ) ^ (A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ)) ≤ 2 := by
    have hexp : A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]
      have h2split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      linarith
    calc (2 : ℝ) ^ (A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 := Real.rpow_one 2
  have hΔ_sq_le : ((2 : ℝ) ^ (A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ))) ^ 2 ≤ 4 := by
    have hΔ_nn : 0 ≤ (2 : ℝ) ^ (A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ)) := by positivity
    nlinarith
  have hrank_ge : (2 : ℝ) ^ (n - 1) ≤ (latticeRank (vanishChowLattice n (d n + 1)) : ℝ) :=
    hM_ge.trans (by exact_mod_cast vanishChowLattice_rank_ge n (d n + 1))
  have hlog_ge : ((n : ℝ) - 1) * Real.log 2 ≤ Real.log (latticeRank (vanishChowLattice n (d n + 1)) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hrank_ge
    rw [Real.log_pow] at h1
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast] at h1; exact h1
  have hτ_ge : 10 * (((n : ℝ) - 1) * Real.log 2 + 2) ≤
      10 * (Real.log (latticeRank (vanishChowLattice n (d n + 1)) : ℝ) + 2) := by linarith
  have hτ_nn : 0 ≤ 10 * (((n : ℝ) - 1) * Real.log 2 + 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  unfold rmDecayParam
  calc Real.pi * (10 * (((n : ℝ) - 1) * Real.log 2 + 2)) ^ 2 / 4
      ≤ Real.pi * (10 * (Real.log (latticeRank (vanishChowLattice n (d n + 1)) : ℝ) + 2)) ^ 2 / 4 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        nlinarith
    _ ≤ Real.pi * (10 * (Real.log (latticeRank (vanishChowLattice n (d n + 1)) : ℝ) + 2)) ^ 2 /
          ((2 : ℝ) ^ (A_nd n (d n + 1) / ((2 ^ n - m_nd n (d n + 1) : ℕ) : ℝ))) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_sq_le

/-- **Reverse Minkowski weight cutoff shrinks to `o(2^n)` below threshold (PROVED OUTRIGHT)**:
    When `d(n) / n → 0`, the maximum support weight
    `R_n = (2^n - A_{n, d(n)+1}) log 2 / (α_n - log 2)` covered by `ReverseMinkowskiHypothesis`
    satisfies `R_n / 2^n → 0`, leaving typical-weight change functions (`w(φ) ~ 2^{n-1}`)
    in `rmLargeWeightTail`. -/
theorem tendsto_rmWeightCutoff_div_two_pow_zero {d : ℕ → ℕ}
    (hd0 : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      ((((2 : ℝ) ^ n - A_nd n (d n + 1)) * Real.log 2) /
        (rmDecayParam (vanishChowLattice n (d n + 1)) (A_nd n (d n + 1)) (m_nd n (d n + 1)) -
          Real.log 2)) / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have hα := tendsto_rmDecayParam_atTop_subthreshold hd0
  have hA0 := (tendsto_m_nd_and_A_nd_div_two_pow_zero hd0).2
  have hnum : Tendsto (fun n : ℕ => (1 - A_nd n (d n + 1) / (2 : ℝ) ^ n) * Real.log 2)
      atTop (nhds (Real.log 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hA0).mul_const (Real.log 2)
    simpa using h
  have hden : Tendsto (fun n : ℕ =>
      rmDecayParam (vanishChowLattice n (d n + 1)) (A_nd n (d n + 1)) (m_nd n (d n + 1)) -
        Real.log 2) atTop atTop :=
    hα.atTop_add tendsto_const_nhds
  have hdiv := hnum.div_atTop hden
  refine hdiv.congr' ?_
  filter_upwards with n
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]

/-- **Node H3b (Level 4 open leaf — subthreshold large-weight tail bound)**:
    Controls only the large-weight tail `rmLargeWeightTail Λ_n A_n m_n F_n` outside the
    weight budget already bounded by `ReverseMinkowskiHypothesis`. Above threshold
    (`α_n ≤ log 2` and `A_n ≤ 2^n`), this tail is empty; below threshold, it contains the
    typical-weight change functions (`w(φ) ~ 2^{n-1} >> R_n = o(2^n)`). -/
def SubthresholdLargeWeightTailHypothesis : Prop :=
  ∀ (Λ : ∀ n : ℕ, Submodule ℤ (IntFun n)) (A s : ℕ → ℝ) (m : ℕ → ℕ)
    (F : ∀ n : ℕ, Finset (IntFun n)),
    (∀ᶠ n in atTop, m n < 2 ^ n ∧ 0 < s n) →
    Tendsto (fun n : ℕ => (m n : ℝ) / s n) atTop (nhds 0) →
    (∀ᶠ n in atTop, ∀ P : Submodule ℤ (IntFun n), P ≤ Λ n → 0 < latticeRank P →
      ((2 : ℝ) ^ (A n / ((2 ^ n - m n : ℕ) : ℝ))) ^ (latticeRank P) ≤ latticeDet P) →
    (∀ᶠ n in atTop, ∀ φ ∈ F n, isChangeFun φ ∧ φ ≠ 0 ∧ φ ∈ Λ n) →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop,
        1 + ∑ φ ∈ rmLargeWeightTail (Λ n) (A n) (m n) (F n),
            (2 : ℝ) ^ (-normSqR (intToReal n φ)) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ n - A n + δ * s n)

/-- **Recursive refinement step 3 (PROVED)**:
    `ReverseMinkowskiHypothesis` (**H3a**, the same assumption used in Theorem 1)
    + `SubthresholdLargeWeightTailHypothesis` (**H3b**) implies
    `SubthresholdLatticeThetaHypothesis` (**H2b**). -/
theorem subthresholdLatticeTheta_of_reverseMinkowski_and_tail
    (hRM : ReverseMinkowskiHypothesis)
    (hTail : SubthresholdLargeWeightTailHypothesis) :
    SubthresholdLatticeThetaHypothesis := by
  intro Λ A s m F hm_lt hm_div hsemi hF δ hδ
  have ht := hTail Λ A s m F hm_lt hm_div hsemi hF δ hδ
  filter_upwards [hm_lt, hsemi, hF, ht] with n ⟨_, hs_pos⟩ hsemi_n hF_n ht_n
  rw [rmShortVectors_add_rmLargeWeightTail (Λ n) (A n) (m n) (F n)]
  have hshort := rmShortVectors_sum_le_of_reverseMinkowski hRM (Λ n) (A n) (m n) hsemi_n (F n)
    (fun v hv => let ⟨_, hne, hmem⟩ := hF_n v hv; ⟨hmem, hne⟩)
  have hmono : (2 : ℝ) ^ ((2 : ℝ) ^ n - A n) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n - A n + δ * s n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  linarith

/-- **End-to-end hard direction from `ReverseMinkowskiHypothesis` (Theorem 1's assumption)
    plus the isolated large-weight tail hypothesis `SubthresholdLargeWeightTailHypothesis`**. -/
theorem thm_approximationProfile_lower_of_reverseMinkowski_and_tail
    (hRM : ReverseMinkowskiHypothesis)
    (hTail : SubthresholdLargeWeightTailHypothesis)
    {d : ℕ → ℕ} (hd : IsSubthresholdProfileSeq d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
      (1 - ε) * (A_nd n (d n + 1) - A_nd n (d n)) ≤
        Real.logb 2 (approximationProfile (d n) f : ℝ)))
      atTop (nhds 1) :=
  thm_approximationProfile_lower_of_latticeTheta
    (subthresholdLatticeTheta_of_reverseMinkowski_and_tail hRM hTail) hd hε

end Anthony2026
