module

public import Anthony2026.Bridge
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Cantor-Space Walsh-Chow Metric: Characterizations, Counterexamples and the Remaining Question

This file explores the natural `n → ∞` Cantor-space analogue of the finite-`n` Chow
ultrametric from `Anthony2026/Bridge.lean`, working on cylinder Boolean functions on
`ℕ → Bool` (equivalently, finite-junta Boolean functions with exact Walsh–Fourier
coefficients).

## Findings (proved outright)

The naive infinite-dimensional Cantor-space Chow ultrametric fails **both** hypotheses of
Zhao–Xu's quasicontinuity theorem (arXiv:2612.40920v1):

1. **Failure of completeness** (`walshParitySeq_cauchy_no_pm1_limit`): the parity functions
   `f_k = χ_{0, …, k}` form a Cauchy sequence for the Walsh–Chow ultrametric (all degree-`≤ d`
   Walsh coefficients vanish for `k ≥ d`), yet any limit must have all Walsh coefficients
   equal to `0`, which is impossible for a `±1`-valued function (by Parseval).
2. **Failure of admissible-sphere compactness** (`walshSingletons_infinite_separated_on_sphere`):
   on the admissible sphere of radius `1 = 2^0` around `χ_{0}`, the dictator functions
   `g_k = χ_{k+1}` (`k ∈ ℕ`) form an infinite `1`-separated set (`dist g_j g_k = 1` for
   `j ≠ k`), so the sphere is not totally bounded and hence not compact — even after passing
   to the `[-1, 1]`-valued completion.

## Characterizations (proved outright)

On exact-support spectra (`WalshPoint`, a genuine metric space under `walshDist`):

* (a) `totallyBounded_iff_levelData_finite`: a class is totally bounded iff at every level `d`
  the degree-`≤ d` Walsh data takes finitely many values.
* (b) `sphere_totallyBounded_iff`: an admissible sphere of radius `2^(-d)` is totally bounded
  iff at every level its data takes finitely many values. Finiteness of the degree-`(d+1)` data
  on the ball is necessary (`nextLevel_finite_of_sphere_totallyBounded`) but not sufficient
  (`nextLevel_finite_not_sufficient`).
* (c) `cauchySeq_iff_stabilizes` and `isComplete_iff_profiles_realized`: Cauchy sequences are
  exactly those whose data stabilizes at each level, and a class is complete iff every such
  stabilizing profile is realized in the class.
* `sphere_isCompact_iff`, `sphere_isComplete_of_ball_isComplete`,
  `sphere_isCompact_iff_of_ball_isComplete`: compact spheres are totally bounded complete
  spheres, and when the ball is complete, compactness of the sphere is equivalent to (b).

## Negative and positive cases

* `not_compact_sphere_of_infinite_dictators`: any class containing infinitely many dictators has
  a non-compact admissible sphere. The bounded-influence classes (`boundedInfluence_not_compact_sphere`)
  and bounded spectral-norm classes (`boundedSpectralNorm_not_compact_sphere`) contain all
  dictators, so both fail.
* `juntaSpace_formalBall_isQuasicontinuous`: Boolean spectra depending only on a fixed finite
  coordinate set form a finite (hence compact and complete) class with compact admissible
  spheres, so under `ZhaoXuQuasicontinuousHypothesis` its formal-ball poset is quasicontinuous.

The remaining question is stated as `CantorInfiniteNonJuntaCompactSphereQuestion`.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real

/-- A finite-support Walsh–Fourier spectrum representing a cylinder function on `ℕ → Bool`.
    We store the exact Walsh–Fourier coefficient `coeff S` for each finite subset `S ⊂ ℕ`,
    together with a finite support `supp` of nonzero coefficients and the Parseval condition
    `∑ S ∈ supp, (coeff S)^2 = 1` satisfied by every `±1`-valued function. -/
structure WalshUnitSpectrum where
  coeff : Finset ℕ → ℝ
  supp : Finset (Finset ℕ)
  coeff_zero_of_notMem : ∀ S, S ∉ supp → coeff S = 0
  parseval : ∑ S ∈ supp, (coeff S) ^ 2 = 1

/-- Two `WalshUnitSpectrum` values agree through degree `d` if all Walsh coefficients
    of cardinality `≤ d` coincide. -/
def walshAgreeLe (f g : WalshUnitSpectrum) (d : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ d → f.coeff S = g.coeff S

/-- The Walsh–Chow ultrametric on `WalshUnitSpectrum`:
    `0` if all Walsh coefficients coincide, `2` if degree-0 coefficients differ, and
    `2^(-d)` where `d` is the largest degree through which `f` and `g` agree. -/
noncomputable def walshDist (f g : WalshUnitSpectrum) : ℝ := by
  classical
  exact if h : ∀ S, f.coeff S = g.coeff S then 0
    else if h0 : walshAgreeLe f g 0 then
      (2 : ℝ) ^ (-((Nat.find (show ∃ d, ¬ walshAgreeLe f g d from by
        push Not at h
        obtain ⟨S, hS⟩ := h
        exact ⟨S.card, fun hal => hS (hal S (le_refl _))⟩) - 1 : ℕ) : ℤ))
    else 2

/-- The pure Walsh character `χ_T`: its only nonzero Walsh coefficient is `coeff T = 1`. -/
def walshCharSpec (T : Finset ℕ) : WalshUnitSpectrum where
  coeff S := if S = T then 1 else 0
  supp := {T}
  coeff_zero_of_notMem S hS := by simp at hS; simp [hS]
  parseval := by simp

/-- The parity sequence `f_k = χ_{0, …, k}`. -/
def walshParitySeq (k : ℕ) : WalshUnitSpectrum :=
  walshCharSpec (Finset.range (k + 1))

/-- **Counterexample 1a**: `walshParitySeq` is Cauchy in the Walsh–Chow ultrametric:
    for every `d`, all `j, k ≥ d` agree through degree `d`, so `walshDist (f_j) (f_k) ≤ 2^(-d)`. -/
theorem walshParitySeq_agreeLe (d : ℕ) {j k : ℕ} (hj : d ≤ j) (hk : d ≤ k) :
    walshAgreeLe (walshParitySeq j) (walshParitySeq k) d := by
  intro S hS
  have h1 : S ≠ Finset.range (j + 1) := by
    intro heq; subst heq; rw [Finset.card_range] at hS; omega
  have h2 : S ≠ Finset.range (k + 1) := by
    intro heq; subst heq; rw [Finset.card_range] at hS; omega
  simp [walshParitySeq, walshCharSpec, h1, h2]

theorem walshParitySeq_dist_le (d : ℕ) {j k : ℕ} (hj : d ≤ j) (hk : d ≤ k) :
    walshDist (walshParitySeq j) (walshParitySeq k) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
  classical
  unfold walshDist
  split_ifs with hall h0
  · positivity
  · have hex : ∃ r, ¬ walshAgreeLe (walshParitySeq j) (walshParitySeq k) r := by
      push Not at hall; obtain ⟨S, hS⟩ := hall; exact ⟨S.card, fun hal => hS (hal S (le_refl _))⟩
    set m := Nat.find hex
    have hm_gt : d < m := by
      by_contra hle
      push Not at hle
      have hnot : ¬ walshAgreeLe (walshParitySeq j) (walshParitySeq k) m := Nat.find_spec hex
      exact hnot (fun S hS => walshParitySeq_agreeLe d hj hk S (hS.trans hle))
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  · exfalso
    exact h0 (fun S hS => walshParitySeq_agreeLe d hj hk S (hS.trans (Nat.zero_le d)))

/-- **Counterexample 1b (Failure of completeness)**: no `WalshUnitSpectrum` (hence no
    `±1`-valued function) can be the Walsh–Chow limit of `walshParitySeq`, because
    convergence through every degree `d` forces all Walsh coefficients to vanish,
    contradicting Parseval `∑ (coeff S)^2 = 1`. -/
theorem walshParitySeq_no_unit_limit :
    ¬ ∃ L : WalshUnitSpectrum, ∀ d : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      walshAgreeLe (walshParitySeq k) L d := by
  rintro ⟨L, hL⟩
  have hzero : ∀ S : Finset ℕ, L.coeff S = 0 := by
    intro S
    obtain ⟨N, hN⟩ := hL S.card
    let k := max N S.card
    have hagree := hN k (le_max_left N S.card) S (le_refl S.card)
    have hne : S ≠ Finset.range (k + 1) := by
      intro heq
      have hcard : S.card = k + 1 := by rw [heq, Finset.card_range]
      have : S.card ≤ k := le_max_right N S.card
      omega
    rw [← hagree]
    simp [walshParitySeq, walshCharSpec, hne]
  have hp := L.parseval
  have hsum0 : ∑ S ∈ L.supp, (L.coeff S) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro S _; rw [hzero S]; norm_num
  linarith

/-- **Counterexample 2 (Failure of admissible-sphere compactness)**:
    for every `k : ℕ`, the dictator `χ_{k+1}` lies on the radius-`1` sphere around `χ_{0}`,
    and distinct dictators `χ_{j+1}`, `χ_{k+1}` (`j ≠ k`) are at distance `1` from each other.
    Hence the radius-`1` sphere contains an infinite `1`-separated set and is not compact. -/
lemma walshDist_distinct_singletons {a b : ℕ} (hab : a ≠ b) :
    walshDist (walshCharSpec {a}) (walshCharSpec {b}) = 1 := by
  classical
  unfold walshDist
  have hne : ¬ ∀ S, (walshCharSpec {a}).coeff S = (walshCharSpec {b}).coeff S := by
    intro hall
    have h := hall {a}
    have hab' : ({a} : Finset ℕ) ≠ {b} := by
      intro heq; exact hab (Finset.singleton_injective heq)
    simp [walshCharSpec, hab'] at h
  have h0 : walshAgreeLe (walshCharSpec {a}) (walshCharSpec {b}) 0 := by
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hSe
    simp [walshCharSpec, (Finset.singleton_nonempty _).ne_empty.symm]
  have hnot1 : ¬ walshAgreeLe (walshCharSpec {a}) (walshCharSpec {b}) 1 := by
    intro hal
    have h := hal {a} (by simp)
    have hab' : ({a} : Finset ℕ) ≠ {b} := by
      intro heq; exact hab (Finset.singleton_injective heq)
    simp [walshCharSpec, hab'] at h
  simp only [hne, h0, ↓reduceDIte]
  have hfind : Nat.find (show ∃ d, ¬ walshAgreeLe (walshCharSpec {a}) (walshCharSpec {b}) d from
      ⟨1, hnot1⟩) = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ hnot1
    · by_contra hlt
      push Not at hlt
      have h0' : Nat.find (show ∃ d, ¬ walshAgreeLe (walshCharSpec {a}) (walshCharSpec {b}) d from
          ⟨1, hnot1⟩) = 0 := by omega
      have hspec := Nat.find_spec (show ∃ d, ¬ walshAgreeLe (walshCharSpec {a}) (walshCharSpec {b}) d from
          ⟨1, hnot1⟩)
      rw [h0'] at hspec
      exact hspec h0
  rw [hfind]
  norm_num

theorem walshSingletons_infinite_separated_on_sphere :
    (∀ k : ℕ, walshDist (walshCharSpec {0}) (walshCharSpec {k + 1}) = 1) ∧
    (∀ j k : ℕ, j ≠ k → walshDist (walshCharSpec {j + 1}) (walshCharSpec {k + 1}) = 1) := by
  refine ⟨fun k => walshDist_distinct_singletons (by omega),
          fun j k hjk => walshDist_distinct_singletons (by omega)⟩

/-- **Refined open question**: for a compact subclass `X` of Cantor functions equipped with
    a complete metric and the discrete radius set `S_∞ = {0} ∪ {2^(-d) | d : ℕ}`, does
    `X` have compact admissible spheres? Under `ZhaoXuQuasicontinuousHypothesis`, any
    such subclass immediately yields a quasicontinuous formal-ball dcpo. -/
noncomputable def cantorRadii : Set ℝ :=
  {0} ∪ Set.range (fun d : ℕ => (2 : ℝ) ^ (-(d : ℤ)))

theorem cantorRadii_isAdmissible : IsAdmissibleRadiusSet cantorRadii := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rintro r (rfl | ⟨d, rfl⟩)
    · exact le_refl _
    · positivity
  · rintro r (rfl | ⟨d, rfl⟩) hr0
    · exact absurd rfl hr0
    · refine ⟨(2 : ℝ) ^ (-(d + 1 : ℤ)), by positivity, fun s hs hsne => ?_⟩
      rcases hs with rfl | ⟨e, rfl⟩
      · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      · have hde : e ≠ d := fun h => hsne (by rw [h])
        rcases lt_or_gt_of_ne hde with hlt | hgt
        · -- e < d so 2^(-d) < 2^(-e) and 2^(-e) - 2^(-d) ≥ 2^(-d) ≥ 2^(-(d+1))
          have hle : (2 : ℝ) ^ (-(d : ℤ)) ≤ (2 : ℝ) ^ (-(e : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have h2 : 2 * (2 : ℝ) ^ (-(d : ℤ)) ≤ (2 : ℝ) ^ (-(e : ℤ)) := by
            have : (2 : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ (1 + -(d : ℤ)) := by
              rw [zpow_add₀ (by norm_num), zpow_one]
            rw [this]
            exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have hstep : (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(d : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          rw [abs_of_nonneg (by linarith)]
          linarith
        · -- d < e so 2^(-e) ≤ 2^(-(d+1)) and 2^(-d) - 2^(-e) ≥ 2^(-(d+1))
          have hle : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-(d + 1 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have h2 : (2 : ℝ) ^ (-(d : ℤ)) = 2 * (2 : ℝ) ^ (-(d + 1 : ℤ)) := by
            have : (-(d : ℤ)) = 1 + -(d + 1 : ℤ) := by omega
            rw [this, zpow_add₀ (by norm_num), zpow_one]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(d + 1 : ℤ)) := by positivity
          rw [abs_sub_comm, abs_of_nonneg (by dsimp only; linarith)]
          linarith

/-- Conditional transfer for any complete metric subclass `X` with compact admissible
    spheres over `cantorRadii`. -/
theorem cantorSubclass_isQuasicontinuous (hZX : ZhaoXuQuasicontinuousHypothesis)
    (X : Type) [MetricSpace X] [CompleteSpace X]
    (hcomp : AdmissibleSpheresCompact X cantorRadii) :
    IsQuasicontinuousDcpo (FormalBall X cantorRadii) :=
  hZX X cantorRadii cantorRadii_isAdmissible hcomp

lemma walshAgreeLe_mono {f g : WalshUnitSpectrum} {d e : ℕ} (h : walshAgreeLe f g d) (he : e ≤ d) :
    walshAgreeLe f g e := fun S hS => h S (hS.trans he)

lemma walshAgreeLe_symm {f g : WalshUnitSpectrum} {d : ℕ} (h : walshAgreeLe f g d) :
    walshAgreeLe g f d := fun S hS => (h S hS).symm

lemma walshAgreeLe_trans {f g h : WalshUnitSpectrum} {d : ℕ}
    (h1 : walshAgreeLe f g d) (h2 : walshAgreeLe g h d) : walshAgreeLe f h d :=
  fun S hS => (h1 S hS).trans (h2 S hS)

theorem walshDist_le_iff (f g : WalshUnitSpectrum) (d : ℕ) :
    walshDist f g ≤ (2 : ℝ) ^ (-(d : ℤ)) ↔ walshAgreeLe f g d := by
  classical
  unfold walshDist
  split_ifs with hall h0
  · exact ⟨fun _ S _ => hall S, fun _ => by positivity⟩
  · have hex : ∃ r, ¬ walshAgreeLe f g r := by
      push Not at hall; obtain ⟨S, hS⟩ := hall; exact ⟨S.card, fun hal => hS (hal S (le_refl _))⟩
    set m := Nat.find hex with hm
    have hmspec : ¬ walshAgreeLe f g m := Nat.find_spec hex
    have hmpos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exfalso; apply hmspec; rw [h]; exact h0
      · exact h
    have hpow : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(d : ℤ)) ↔ d ≤ m - 1 := by
      rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
      omega
    rw [hpow]
    constructor
    · intro hdm S hS
      by_contra hne
      have : m ≤ d := Nat.find_min' hex (show ¬ walshAgreeLe f g d from fun hal => hne (hal S hS))
      omega
    · intro hag
      by_contra hlt
      push Not at hlt
      apply hmspec
      exact walshAgreeLe_mono hag (by omega)
  · constructor
    · intro h
      exfalso
      have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    · intro hag
      exact absurd (walshAgreeLe_mono hag (Nat.zero_le d)) h0

theorem walshDist_le_two (f g : WalshUnitSpectrum) : walshDist f g ≤ 2 := by
  classical
  unfold walshDist
  split_ifs with hall h0
  · norm_num
  · have hex : ∃ r, ¬ walshAgreeLe f g r := by
      push Not at hall; obtain ⟨S, hS⟩ := hall; exact ⟨S.card, fun hal => hS (hal S (le_refl _))⟩
    have : (2 : ℝ) ^ (-((Nat.find hex - 1 : ℕ) : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  · exact le_refl _

theorem walshDist_nonneg (f g : WalshUnitSpectrum) : 0 ≤ walshDist f g := by
  classical
  unfold walshDist
  split_ifs <;> positivity

theorem walshDist_eq_zero_iff (f g : WalshUnitSpectrum) :
    walshDist f g = 0 ↔ ∀ S, f.coeff S = g.coeff S := by
  classical
  constructor
  · intro h S
    by_contra hne
    have hnall : ¬ ∀ T, f.coeff T = g.coeff T := fun hall => hne (hall S)
    unfold walshDist at h
    rw [dite_eq_right hnall] at h
    split_ifs at h with h0
    · have : (0 : ℝ) < (2 : ℝ) ^ (-((Nat.find (show ∃ r, ¬ walshAgreeLe f g r from by
          push Not at hnall; obtain ⟨T, hT⟩ := hnall
          exact ⟨T.card, fun hal => hT (hal T (le_refl _))⟩) - 1 : ℕ) : ℤ)) := by positivity
      linarith
    · norm_num at h
  · intro h
    unfold walshDist
    rw [dite_eq_left h]

theorem walshDist_eq_two_or (f g : WalshUnitSpectrum) (h : walshDist f g ≠ 0) :
    walshDist f g = 2 ∨ ∃ d : ℕ, walshDist f g = (2 : ℝ) ^ (-(d : ℤ)) := by
  classical
  have hnall : ¬ ∀ S, f.coeff S = g.coeff S := fun hall => h ((walshDist_eq_zero_iff f g).2 hall)
  unfold walshDist
  rw [dite_eq_right hnall]
  split_ifs with h0
  · right
    exact ⟨_, rfl⟩
  · left
    rfl

theorem walshDist_comm (f g : WalshUnitSpectrum) : walshDist f g = walshDist g f := by
  have hle : ∀ a b : WalshUnitSpectrum, walshDist a b ≤ walshDist b a := by
    intro a b
    by_cases hz : walshDist b a = 0
    · have hall := (walshDist_eq_zero_iff b a).1 hz
      rw [(walshDist_eq_zero_iff a b).2 (fun S => (hall S).symm), hz]
    · rcases walshDist_eq_two_or b a hz with h2 | ⟨d, hd⟩
      · rw [h2]; exact walshDist_le_two a b
      · rw [hd]
        have hb : walshAgreeLe b a d := (walshDist_le_iff b a d).1 (le_of_eq hd)
        exact (walshDist_le_iff a b d).2 (walshAgreeLe_symm hb)
  exact le_antisymm (hle f g) (hle g f)

/-- Ultrametric inequality, proved through the level characterization. -/
theorem walshDist_ultrametric (f g h : WalshUnitSpectrum) :
    walshDist f h ≤ max (walshDist f g) (walshDist g h) := by
  -- If the max is ≥ 2, done. Otherwise max ≤ 1, so both distances ≤ 1.
  by_cases hbig : 2 ≤ max (walshDist f g) (walshDist g h)
  · exact le_trans (walshDist_le_two f h) hbig
  · push Not at hbig
    -- both < 2, so each is 0 or a power ≤ 1
    -- Let d be such that 2^(-d) ≥ max? Use: for every d, if max ≤ 2^(-d) then dist fh ≤ 2^(-d).
    -- Then if dist fh > max, separate by a power.
    by_contra hlt
    push Not at hlt
    -- hlt : max < dist f h
    -- dist f h is positive
    have hfh_ne : walshDist f h ≠ 0 := by
      intro hz; rw [hz] at hlt
      exact not_lt_of_ge (le_max_of_le_left (walshDist_nonneg f g)) hlt
    rcases walshDist_eq_two_or f h hfh_ne with h2 | ⟨d, hd⟩
    · -- dist fh = 2 > max, so max < 2, so both < 2.
      rw [h2] at hlt
      -- both agree at degree 0? if one doesn't, its dist = 2
      have hfg : walshDist f g < 2 := lt_of_le_of_lt (le_max_left _ _) hlt
      have hgh : walshDist g h < 2 := lt_of_le_of_lt (le_max_right _ _) hlt
      have agree0 : ∀ a b : WalshUnitSpectrum, walshDist a b < 2 → walshAgreeLe a b 0 := by
        intro a b hab
        by_contra hna
        have : walshDist a b = 2 := by
          classical
          unfold walshDist
          have hnall : ¬ ∀ S, a.coeff S = b.coeff S := by
            intro hall; exact hna (fun S _ => hall S)
          rw [dite_eq_right hnall, dite_eq_right hna]
        linarith
      have := walshAgreeLe_trans (agree0 f g hfg) (agree0 g h hgh)
      -- dist f h = 2 means not agree 0
      have : ¬ walshAgreeLe f h 0 := by
        intro ha
        have := (walshDist_le_iff f h 0).2 ha
        rw [h2] at this
        norm_num at this
      contradiction
    · rw [hd] at hlt
      -- max < 2^(-d). Then both ≤ ? not necessarily ≤ 2^(-(d+1)).
      -- dist fh = 2^(-d) means agree through d but not d+1.
      -- If both fg and gh agree through d, then fh agrees through d, so dist ≤ 2^(-d), contradiction to max < dist only if max < 2^(-d) and dist = 2^(-d) is ok if max < dist.
      -- If max < 2^(-d), then fg < 2^(-d) and gh < 2^(-d).
      -- Need fg ≤ 2^(-(d+1)).
      have hfg : walshDist f g < (2 : ℝ) ^ (-(d : ℤ)) := lt_of_le_of_lt (le_max_left _ _) hlt
      have hgh : walshDist g h < (2 : ℝ) ^ (-(d : ℤ)) := lt_of_le_of_lt (le_max_right _ _) hlt
      have step : ∀ a b : WalshUnitSpectrum, walshDist a b < (2 : ℝ) ^ (-(d : ℤ)) →
          walshAgreeLe a b (d + 1) := by
        intro a b hab
        by_contra hna
        -- if not agree through d+1, dist > 2^(-(d+1)), and dist ≥ 2^(-d) if also... 
        -- not agree d+1 implies not (dist ≤ 2^(-(d+1)))
        have hnotle : ¬ walshDist a b ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by
          rwa [walshDist_le_iff]
        push Not at hnotle
        -- dist > 2^(-(d+1)). Need dist ≥ 2^(-d).
        by_cases hz : walshDist a b = 0
        · rw [hz] at hnotle; exact not_lt_of_ge (by positivity) hnotle
        · rcases walshDist_eq_two_or a b hz with h2 | ⟨e, he⟩
          · rw [h2] at hab
            have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
              rw [zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            linarith
          · rw [he] at hab hnotle
            -- 2^(-e) < 2^(-d) ⇒ e > d ⇒ e ≥ d+1 ⇒ 2^(-e) ≤ 2^(-(d+1))
            have hed : d < e := by
              by_contra hle
              push Not at hle
              have : (2 : ℝ) ^ (-(d : ℤ)) ≤ (2 : ℝ) ^ (-(e : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith
            have : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith
      have hag := walshAgreeLe_trans (step f g hfg) (step g h hgh)
      have hle := (walshDist_le_iff f h (d + 1)).2 hag
      rw [hd] at hle
      have : (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(d : ℤ)) := by
        rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
        omega
      linarith


/-- Exact support: the recorded support is precisely the set of nonzero coefficients. -/
def IsExactSupport (f : WalshUnitSpectrum) : Prop := ∀ S, S ∈ f.supp ↔ f.coeff S ≠ 0

/-- Walsh spectra with exact support. Every spectrum has an exact-support representative with the
same coefficients, so this loses nothing, and it makes the Walsh–Chow distance a genuine metric. -/
abbrev WalshPoint := {f : WalshUnitSpectrum // IsExactSupport f}

lemma walshPoint_ext {f g : WalshPoint} (h : ∀ S, f.1.coeff S = g.1.coeff S) : f = g := by
  apply Subtype.ext
  cases f with | mk f hf =>
  cases g with | mk g hg =>
  simp only at h
  have hc : f.coeff = g.coeff := funext h
  have hs : f.supp = g.supp := by
    ext S; rw [hf S, hg S, h S]
  cases f; cases g; simp_all

noncomputable instance : Dist WalshPoint := ⟨fun f g => walshDist f.1 g.1⟩

lemma walshPoint_dist (f g : WalshPoint) : dist f g = walshDist f.1 g.1 := rfl

noncomputable instance : MetricSpace WalshPoint where
  dist_self f := (walshDist_eq_zero_iff _ _).2 (fun _ => rfl)
  dist_comm f g := walshDist_comm _ _
  dist_triangle f g h := (walshDist_ultrametric f.1 g.1 h.1).trans
    (max_le_add_of_nonneg (walshDist_nonneg _ _) (walshDist_nonneg _ _))
  eq_of_dist_eq_zero h := walshPoint_ext ((walshDist_eq_zero_iff _ _).1 h)




/-- Sign of a Cantor coordinate. -/
def csign (b : Bool) : ℝ := if b then 1 else -1

/-- Walsh character on Cantor space. -/
def cchi (S : Finset ℕ) (x : ℕ → Bool) : ℝ := ∏ i ∈ S, csign (x i)

lemma csign_mul_self (b : Bool) : csign b * csign b = 1 := by cases b <;> simp [csign]

lemma cchi_mul (S T : Finset ℕ) (x : ℕ → Bool) : cchi S x * cchi T x = cchi (symmDiff S T) x := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hdS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdT : Disjoint (T \ S) (S ∩ T) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hdST : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hsym : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hpS : cchi S x = (∏ i ∈ S \ T, csign (x i)) * (∏ i ∈ S ∩ T, csign (x i)) := by
    unfold cchi; conv_lhs => rw [hS]
    exact Finset.prod_union hdS
  have hpT : cchi T x = (∏ i ∈ T \ S, csign (x i)) * (∏ i ∈ S ∩ T, csign (x i)) := by
    unfold cchi; conv_lhs => rw [hT]
    exact Finset.prod_union hdT
  have hpSym : cchi (symmDiff S T) x = (∏ i ∈ S \ T, csign (x i)) * (∏ i ∈ T \ S, csign (x i)) := by
    unfold cchi; rw [hsym, Finset.prod_union hdST]
  rw [hpS, hpT, hpSym]
  have hsq : (∏ i ∈ S ∩ T, csign (x i)) * (∏ i ∈ S ∩ T, csign (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one (fun i _ => csign_mul_self _)
  calc (∏ i ∈ S \ T, csign (x i)) * (∏ i ∈ S ∩ T, csign (x i)) *
        ((∏ i ∈ T \ S, csign (x i)) * (∏ i ∈ S ∩ T, csign (x i)))
      = (∏ i ∈ S \ T, csign (x i)) * (∏ i ∈ T \ S, csign (x i)) *
        ((∏ i ∈ S ∩ T, csign (x i)) * (∏ i ∈ S ∩ T, csign (x i))) := by ring
    _ = (∏ i ∈ S \ T, csign (x i)) * (∏ i ∈ T \ S, csign (x i)) := by rw [hsq, mul_one]

/-- The real-valued function on Cantor space represented by a finite Walsh spectrum. -/
noncomputable def walshEval (f : WalshUnitSpectrum) (x : ℕ → Bool) : ℝ :=
  ∑ S ∈ f.supp, f.coeff S * cchi S x

/-- A spectrum is Boolean when the function it represents takes only the values ±1. -/
def IsBooleanSpectrum (f : WalshUnitSpectrum) : Prop :=
  ∀ x : ℕ → Bool, walshEval f x = 1 ∨ walshEval f x = -1

/-- The spectrum depends only on the coordinates in W. -/
def DependsOnlyOn (f : WalshUnitSpectrum) (W : Finset ℕ) : Prop :=
  ∀ S, f.coeff S ≠ 0 → S ⊆ W

/-- Extension of an assignment on W by false outside W. -/
def extendAssign (W : Finset ℕ) (y : ↥W → Bool) : ℕ → Bool :=
  fun i => if h : i ∈ W then y ⟨i, h⟩ else false

def flipAssign (W : Finset ℕ) (i : ↥W) (y : ↥W → Bool) : ↥W → Bool :=
  Function.update y i (!(y i))

lemma flipAssign_involutive (W : Finset ℕ) (i : ↥W) : Function.Involutive (flipAssign W i) := by
  intro y; funext j
  by_cases hj : j = i
  · subst hj; simp [flipAssign]
  · simp [flipAssign, hj]

lemma cchi_flip (W : Finset ℕ) (S : Finset ℕ) (i : ↥W) (hi : (i : ℕ) ∈ S) (y : ↥W → Bool) :
    cchi S (extendAssign W (flipAssign W i y)) = - cchi S (extendAssign W y) := by
  classical
  unfold cchi
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have h1 : csign (extendAssign W (flipAssign W i y) i) = - csign (extendAssign W y i) := by
    simp [extendAssign, flipAssign, i.2, csign]
    cases y i <;> simp
  have h2 : ∏ j ∈ S.erase i, csign (extendAssign W (flipAssign W i y) j) =
      ∏ j ∈ S.erase i, csign (extendAssign W y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hjW : j ∈ W
    · have : (⟨j, hjW⟩ : ↥W) ≠ i := fun h => hji (congrArg Subtype.val h)
      simp [extendAssign, hjW, flipAssign, this]
    · simp [extendAssign, hjW]
  rw [h1, h2, neg_mul]

lemma sum_cchi_cube (W : Finset ℕ) (S : Finset ℕ) (hSW : S ⊆ W) :
    ∑ y : ↥W → Bool, cchi S (extendAssign W y) = if S = ∅ then (2 ^ W.card : ℝ) else 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS; simp [cchi]
  · rw [ite_eq_right hS]
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have hiW : i ∈ W := hSW hi
    have hbij : ∑ y : ↥W → Bool, cchi S (extendAssign W (flipAssign W ⟨i, hiW⟩ y)) =
        ∑ y : ↥W → Bool, cchi S (extendAssign W y) :=
      Fintype.sum_equiv (Equiv.ofBijective _ (flipAssign_involutive W ⟨i, hiW⟩).bijective) _ _ (fun _ => rfl)
    have hneg : ∑ y : ↥W → Bool, cchi S (extendAssign W (flipAssign W ⟨i, hiW⟩ y)) =
        -∑ y : ↥W → Bool, cchi S (extendAssign W y) := by
      simp_rw [cchi_flip W S ⟨i, hiW⟩ hi, Finset.sum_neg_distrib]
    linarith

lemma sum_walshEval_mul_cchi (W : Finset ℕ) (f : WalshUnitSpectrum) (hf : DependsOnlyOn f W)
    (T : Finset ℕ) (hTW : T ⊆ W) :
    ∑ y : ↥W → Bool, walshEval f (extendAssign W y) * cchi T (extendAssign W y) =
      f.coeff T * 2 ^ W.card := by
  classical
  unfold walshEval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have term : ∀ S ∈ f.supp,
      ∑ y : ↥W → Bool, f.coeff S * cchi S (extendAssign W y) * cchi T (extendAssign W y) =
        if S = T then f.coeff T * 2 ^ W.card else 0 := by
    intro S _
    have : ∀ y, f.coeff S * cchi S (extendAssign W y) * cchi T (extendAssign W y) =
        f.coeff S * cchi (symmDiff S T) (extendAssign W y) := by
      intro y; rw [mul_assoc, cchi_mul]
    simp_rw [this, ← Finset.mul_sum]
    by_cases hS0 : f.coeff S = 0
    · simp only [hS0, zero_mul]
      split_ifs with h
      · subst h; rw [hS0]; simp
      · rfl
    · have hSW : S ⊆ W := hf S hS0
      have hsub : symmDiff S T ⊆ W := Finset.symmDiff_subset_union.trans (Finset.union_subset hSW hTW)
      rw [sum_cchi_cube W _ hsub]
      have hiff : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
      by_cases hST : S = T
      · subst hST; simp
      · rw [ite_eq_right (fun h => hST (hiff.1 h)), ite_eq_right hST, mul_zero]
  rw [Finset.sum_congr rfl term]
  by_cases hT : T ∈ f.supp
  · rw [Finset.sum_ite_eq' f.supp T, ite_eq_left hT]
  · rw [Finset.sum_ite_eq' f.supp T, ite_eq_right hT]
    have : f.coeff T = 0 := f.coeff_zero_of_notMem T hT
    rw [this, zero_mul]


lemma coeff_eq_of_walshEval_eq (W : Finset ℕ) {f g : WalshUnitSpectrum}
    (hf : DependsOnlyOn f W) (hg : DependsOnlyOn g W)
    (h : ∀ y : ↥W → Bool, walshEval f (extendAssign W y) = walshEval g (extendAssign W y))
    {T : Finset ℕ} (hTW : T ⊆ W) : f.coeff T = g.coeff T := by
  have h1 := sum_walshEval_mul_cchi W f hf T hTW
  have h2 := sum_walshEval_mul_cchi W g hg T hTW
  simp_rw [h] at h1
  rw [h2] at h1
  have hpos : (0 : ℝ) < 2 ^ W.card := by positivity
  exact mul_right_cancel₀ hpos.ne' h1.symm

lemma dependsOnlyOn_of_subset {f : WalshUnitSpectrum} {W W' : Finset ℕ}
    (h : DependsOnlyOn f W) (hW : W ⊆ W') : DependsOnlyOn f W' :=
  fun S hS => (h S hS).trans hW

/-- Boolean exact-support spectra depending only on the coordinates in W. -/
def juntaClass (W : Finset ℕ) : Set WalshPoint :=
  {f | IsBooleanSpectrum f.1 ∧ DependsOnlyOn f.1 W}

theorem juntaClass_finite (W : Finset ℕ) : (juntaClass W).Finite := by
  classical
  -- encode by the Boolean function on the cube of W
  let enc : WalshPoint → (↥W → Bool) → Bool :=
    fun f y => decide (walshEval f.1 (extendAssign W y) = 1)
  have hinj : Set.InjOn enc (juntaClass W) := by
    intro f hf g hg heq
    apply walshPoint_ext
    intro T
    by_cases hTW : T ⊆ W
    · apply coeff_eq_of_walshEval_eq W hf.2 hg.2 _ hTW
      intro y
      have := congrFun heq y
      simp only [enc] at this
      rcases hf.1 (extendAssign W y) with h1 | h1 <;> rcases hg.1 (extendAssign W y) with h2 | h2
      · rw [h1, h2]
      · rw [h1] at this; rw [h2] at this; norm_num at this
      · rw [h1] at this; rw [h2] at this; norm_num at this
      · rw [h1, h2]
    · have hf0 : f.1.coeff T = 0 := by
        by_contra hne; exact hTW (hf.2 T hne)
      have hg0 : g.1.coeff T = 0 := by
        by_contra hne; exact hTW (hg.2 T hne)
      rw [hf0, hg0]
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj



lemma walshEval_walshCharSpec (T : Finset ℕ) (x : ℕ → Bool) : walshEval (walshCharSpec T) x = cchi T x := by
  unfold walshEval
  simp [walshCharSpec]

lemma cchi_eq_one_or (S : Finset ℕ) (x : ℕ → Bool) : cchi S x = 1 ∨ cchi S x = -1 := by
  have h := cchi_mul S S x
  rw [symmDiff_self] at h
  simp [cchi] at h
  exact mul_self_eq_one_iff.mp h

lemma walshCharSpec_boolean (T : Finset ℕ) : IsBooleanSpectrum (walshCharSpec T) := by
  intro x; rw [walshEval_walshCharSpec]; exact cchi_eq_one_or T x

lemma walshCharSpec_exact (T : Finset ℕ) : IsExactSupport (walshCharSpec T) := by
  intro S
  simp [walshCharSpec]

lemma walshCharSpec_depends (T : Finset ℕ) : DependsOnlyOn (walshCharSpec T) T := by
  intro S hS
  by_contra hn
  apply hS
  simp [walshCharSpec]
  intro h; exact hn (by rw [h])

/-- Total influence ∑ |S| f̂(S)^2. -/
noncomputable def totalInfluence (f : WalshUnitSpectrum) : ℝ :=
  ∑ S ∈ f.supp, (S.card : ℝ) * f.coeff S ^ 2

/-- Fourier spectral norm ∑ |f̂(S)|. -/
noncomputable def spectralNorm (f : WalshUnitSpectrum) : ℝ :=
  ∑ S ∈ f.supp, |f.coeff S|

lemma walshCharSpec_influence (T : Finset ℕ) : totalInfluence (walshCharSpec T) = T.card := by
  simp [totalInfluence, walshCharSpec]

lemma walshCharSpec_spectralNorm (T : Finset ℕ) : spectralNorm (walshCharSpec T) = 1 := by
  simp [spectralNorm, walshCharSpec]



lemma walshDist_lt_pow_imp_agree (f g : WalshUnitSpectrum) (d : ℕ)
    (h : walshDist f g < (2 : ℝ) ^ (-(d : ℤ))) : walshAgreeLe f g d := by
  by_contra hna
  have hnot : ¬ walshDist f g ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by
    rw [walshDist_le_iff]
    exact fun ha => hna (walshAgreeLe_mono ha (by omega))
  push Not at hnot
  -- dist > 2^(-(d+1)), so dist ≥ 2^(-d)
  by_cases hz : walshDist f g = 0
  · rw [hz] at hnot; exact not_lt_of_ge (by positivity) hnot
  · rcases walshDist_eq_two_or f g hz with h2 | ⟨e, he⟩
    · rw [h2] at h
      have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    · rw [he] at h hnot
      have hed : e ≤ d := by
        by_contra hlt
        push Not at hlt
        have : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      have : (2 : ℝ) ^ (-(d : ℤ)) ≤ (2 : ℝ) ^ (-(e : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith

lemma exists_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ d : ℕ, (2 : ℝ) ^ (-(d : ℤ)) < ε := by
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨d, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  simpa using hd

/-- Degree-≤d Walsh data, recorded as a function that is zero above degree d. -/
noncomputable def levelData (d : ℕ) (f : WalshPoint) : Finset ℕ → ℝ :=
  fun S => if S.card ≤ d then f.1.coeff S else 0

lemma levelData_eq_iff (d : ℕ) (f g : WalshPoint) :
    levelData d f = levelData d g ↔ walshAgreeLe f.1 g.1 d := by
  constructor
  · intro h S hS
    have := congrFun h S
    simpa [levelData, hS] using this
  · intro h
    funext S
    by_cases hS : S.card ≤ d
    · simp [levelData, hS, h S hS]
    · simp [levelData, hS]

/-- Totally bounded sets in the Walsh–Chow metric are exactly those with finitely many
degree-≤d data vectors at every level d. -/
theorem totallyBounded_iff_levelData_finite (A : Set WalshPoint) :
    TotallyBounded A ↔ ∀ d : ℕ, (levelData d '' A).Finite := by
  constructor
  · intro hA d
    have hε : (0 : ℝ) < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
    obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.1 hA _ hε
    refine Set.Finite.subset (htfin.image (levelData d)) ?_
    rintro _ ⟨x, hx, rfl⟩
    have := hcover hx
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, hxy⟩ := this
    refine ⟨y, hy, ?_⟩
    rw [Metric.mem_ball] at hxy
    exact (levelData_eq_iff d y x).2 (walshAgreeLe_symm (walshDist_lt_pow_imp_agree x.1 y.1 d hxy))
  · intro hfin
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨d, hd⟩ := exists_pow_lt hε
    -- choose representatives
    classical
    let img := levelData d '' A
    have : img.Finite := hfin d
    -- for each data value in image, choose a point
    let rep : (Finset ℕ → ℝ) → WalshPoint := fun v =>
      if hv : v ∈ img then Classical.choose hv else Classical.choice (by
        by_cases hne : A.Nonempty
        · exact ⟨hne.choose⟩
        · exact ⟨⟨walshCharSpec ∅, walshCharSpec_exact ∅⟩⟩)
    let t : Set WalshPoint := rep '' img
    refine ⟨t, (this.image rep), ?_⟩
    intro x hx
    have hv : levelData d x ∈ img := ⟨x, hx, rfl⟩
    have hrep : rep (levelData d x) ∈ A := by
      simp only [rep, dite_eq_left hv]
      exact (Classical.choose_spec hv).1
    have hdata : levelData d (rep (levelData d x)) = levelData d x := by
      simp only [rep, dite_eq_left hv]
      exact (Classical.choose_spec hv).2
    refine Set.mem_iUnion₂.mpr ⟨rep (levelData d x), ⟨levelData d x, hv, rfl⟩, ?_⟩
    rw [Metric.mem_ball]
    have hag : walshAgreeLe x.1 (rep (levelData d x)).1 d :=
      (levelData_eq_iff d x _).1 hdata.symm
    have hle : dist x (rep (levelData d x)) ≤ (2 : ℝ) ^ (-(d : ℤ)) :=
      (walshDist_le_iff _ _ d).2 hag
    exact lt_of_le_of_lt hle hd



/-- The admissible sphere of radius 2^(-d) around f within the class F. -/
def walshSphere (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) : Set WalshPoint :=
  {g | g ∈ F ∧ dist f g = (2 : ℝ) ^ (-(d : ℤ))}

/-- The closed ball of radius 2^(-d) around f within F, i.e. the degree-d Chow class of f in F. -/
def walshBall (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) : Set WalshPoint :=
  {g | g ∈ F ∧ dist f g ≤ (2 : ℝ) ^ (-(d : ℤ))}

lemma sphere_subset_ball (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) :
    walshSphere F f d ⊆ walshBall F f d :=
  fun _ hg => ⟨hg.1, le_of_eq hg.2⟩

lemma dist_eq_pow_iff (f g : WalshPoint) (d : ℕ) :
    dist f g = (2 : ℝ) ^ (-(d : ℤ)) ↔ walshAgreeLe f.1 g.1 d ∧ ¬ walshAgreeLe f.1 g.1 (d + 1) := by
  constructor
  · intro h
    refine ⟨(walshDist_le_iff _ _ d).1 (le_of_eq h), ?_⟩
    intro ha
    have := (walshDist_le_iff f.1 g.1 (d + 1)).2 ha
    rw [show dist f g = walshDist f.1 g.1 from rfl] at h
    rw [h] at this
    have : (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
      omega
    linarith
  · rintro ⟨h1, h2⟩
    have hle : dist f g ≤ (2 : ℝ) ^ (-(d : ℤ)) := (walshDist_le_iff _ _ d).2 h1
    have hnle : ¬ dist f g ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by
      rw [show dist f g = walshDist f.1 g.1 from rfl, walshDist_le_iff]
      exact h2
    push Not at hnle
    -- dist > 2^(-(d+1)) and dist ≤ 2^(-d) implies dist = 2^(-d)
    by_cases hz : dist f g = 0
    · rw [hz] at hnle; exact absurd hnle (not_lt_of_ge (by positivity))
    · rcases walshDist_eq_two_or f.1 g.1 hz with h2' | ⟨e, he⟩
      · rw [show dist f g = walshDist f.1 g.1 from rfl] at hle
        rw [h2'] at hle
        have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        linarith
      · have he' : dist f g = (2 : ℝ) ^ (-(e : ℤ)) := he
        rw [he'] at hle hnle ⊢
        have hde : e ≤ d := by
          by_contra hlt
          push Not at hlt
          have : (2 : ℝ) ^ (-(e : ℤ)) ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith
        have hed : d ≤ e := by
          by_contra hlt
          push Not at hlt
          have : (2 : ℝ) ^ (-(d : ℤ)) < (2 : ℝ) ^ (-(e : ℤ)) := by
            rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
            omega
          linarith
        rw [le_antisymm hde hed]



/-- Correct form of the sphere criterion: the admissible sphere of radius 2^(-d) within F is
totally bounded iff at every level k its degree-≤k data takes finitely many values. -/
theorem sphere_totallyBounded_iff (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) :
    TotallyBounded (walshSphere F f d) ↔
      ∀ k : ℕ, (levelData k '' walshSphere F f d).Finite :=
  totallyBounded_iff_levelData_finite _

lemma ball_eq_sphere_union (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) :
    walshBall F f d = walshSphere F f d ∪ walshBall F f (d + 1) := by
  ext g
  simp only [walshBall, walshSphere, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hgF, hle⟩
    by_cases h : dist f g = (2 : ℝ) ^ (-(d : ℤ))
    · exact Or.inl ⟨hgF, h⟩
    · right
      refine ⟨hgF, ?_⟩
      -- dist ≤ 2^(-d) and ≠ 2^(-d) implies ≤ 2^(-(d+1))
      by_contra hnle
      push Not at hnle
      apply h
      have hagree : walshAgreeLe f.1 g.1 d := (walshDist_le_iff _ _ d).1 hle
      have hnot : ¬ walshAgreeLe f.1 g.1 (d + 1) := by
        rw [← walshDist_le_iff]
        exact not_le.mpr hnle
      exact (dist_eq_pow_iff f g d).2 ⟨hagree, hnot⟩
  · rintro (⟨hgF, heq⟩ | ⟨hgF, hle⟩)
    · exact ⟨hgF, le_of_eq heq⟩
    · refine ⟨hgF, hle.trans ?_⟩
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)

lemma inner_ball_levelData (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) {g : WalshPoint}
    (hg : g ∈ walshBall F f (d + 1)) : levelData (d + 1) g = levelData (d + 1) f := by
  have : dist f g ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := hg.2
  have hag : walshAgreeLe f.1 g.1 (d + 1) := (walshDist_le_iff _ _ _).1 this
  exact ((levelData_eq_iff (d + 1) f g).2 hag).symm

/-- Necessity of the next-level condition: if the sphere is totally bounded then the degree-(d+1)
data takes finitely many values on the ball. -/
theorem nextLevel_finite_of_sphere_totallyBounded (F : Set WalshPoint) (f : WalshPoint) (d : ℕ)
    (h : TotallyBounded (walshSphere F f d)) :
    (levelData (d + 1) '' walshBall F f d).Finite := by
  have hs := (totallyBounded_iff_levelData_finite _).1 h (d + 1)
  refine Set.Finite.subset (hs.union (Set.finite_singleton (levelData (d + 1) f))) ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [ball_eq_sphere_union] at hg
  rcases hg with hg | hg
  · exact Or.inl ⟨g, hg, rfl⟩
  · exact Or.inr (inner_ball_levelData F f d hg)




def dictator (i : ℕ) : WalshPoint := ⟨walshCharSpec {i}, walshCharSpec_exact _⟩

def pairChar (k : ℕ) : WalshPoint := ⟨walshCharSpec {2, k + 3}, walshCharSpec_exact _⟩

lemma agree_char_char {T U : Finset ℕ} {d : ℕ} (hT : d < T.card) (hU : d < U.card) :
    walshAgreeLe (walshCharSpec T) (walshCharSpec U) d := by
  intro S hS
  have h1 : S ≠ T := by intro h; subst h; omega
  have h2 : S ≠ U := by intro h; subst h; omega
  simp [walshCharSpec, h1, h2]

lemma not_agree_char_left {T U : Finset ℕ} (hTU : T ≠ U) :
    ¬ walshAgreeLe (walshCharSpec T) (walshCharSpec U) T.card := by
  intro h
  have := h T le_rfl
  simp [walshCharSpec, hTU] at this

/-- Distance between two distinct characters χ_T, χ_U with 1 ≤ |T| ≤ |U|. -/
lemma dist_char_char {T U : Finset ℕ} (hTU : T ≠ U) (hcard : T.card ≤ U.card) (hpos : 1 ≤ T.card) :
    dist (⟨walshCharSpec T, walshCharSpec_exact T⟩ : WalshPoint)
      ⟨walshCharSpec U, walshCharSpec_exact U⟩ = (2 : ℝ) ^ (-((T.card - 1 : ℕ) : ℤ)) := by
  apply (dist_eq_pow_iff _ _ _).2
  constructor
  · exact agree_char_char (by omega) (by omega)
  · have := not_agree_char_left (T := T) (U := U) hTU
    rwa [show T.card - 1 + 1 = T.card by omega]

lemma pairChar_card (k : ℕ) : ({2, k + 3} : Finset ℕ).card = 2 := by
  rw [Finset.card_pair (by omega)]

lemma pairChar_ne_dictator (k : ℕ) : ({2} : Finset ℕ) ≠ {2, k + 3} := by
  intro h
  have := congrArg Finset.card h
  rw [pairChar_card, Finset.card_singleton] at this
  omega

lemma pairChar_ne_pairChar {j k : ℕ} (hjk : j ≠ k) : ({2, j + 3} : Finset ℕ) ≠ {2, k + 3} := by
  intro h
  have hj : j + 3 ∈ ({2, j + 3} : Finset ℕ) := by simp
  rw [h] at hj
  simp at hj
  omega

lemma dist_dictator_pairChar (k : ℕ) : dist (dictator 2) (pairChar k) = 1 := by
  have := dist_char_char (T := {2}) (U := {2, k + 3}) (pairChar_ne_dictator k)
    (by rw [pairChar_card, Finset.card_singleton]; omega) (by simp [Finset.card_singleton])
  have h := this
  simp at h
  exact h

lemma dist_pairChar_pairChar {j k : ℕ} (hjk : j ≠ k) : dist (pairChar j) (pairChar k) = 1 / 2 := by
  have := dist_char_char (T := {2, j + 3}) (U := {2, k + 3}) (pairChar_ne_pairChar hjk)
    (by rw [pairChar_card, pairChar_card]) (by rw [pairChar_card]; omega)
  rw [pairChar_card] at this
  norm_num at this
  simpa [pairChar] using this

/-- The class used to show that finiteness of the next-level data is not sufficient. -/
def nextLevelCounterexample : Set WalshPoint := {dictator 2} ∪ Set.range pairChar



lemma pairChar_coeff_low (k : ℕ) (S : Finset ℕ) (hS : S.card ≤ 1) :
    (pairChar k).1.coeff S = 0 := by
  have hne : S ≠ {2, k + 3} := by
    intro h; rw [h, pairChar_card] at hS; omega
  simp [pairChar, walshCharSpec, hne]

lemma levelData_one_pairChar (k : ℕ) : levelData 1 (pairChar k) = fun _ => 0 := by
  funext S
  by_cases hS : S.card ≤ 1
  · simp [levelData, hS, pairChar_coeff_low k S hS]
  · simp [levelData, hS]

/-- Insufficiency: in nextLevelCounterexample, the ball of radius 1 around χ_{2} has only two
degree-1 data values, yet the radius-1 sphere is not totally bounded. -/
theorem nextLevel_finite_not_sufficient :
    (levelData 1 '' walshBall nextLevelCounterexample (dictator 2) 0).Finite ∧
    ¬ TotallyBounded (walshSphere nextLevelCounterexample (dictator 2) 0) := by
  constructor
  · -- image is contained in {levelData 1 (dictator 2), 0}
    refine Set.Finite.subset ((Set.finite_singleton (levelData 1 (dictator 2))).union
      (Set.finite_singleton (fun _ => (0 : ℝ)))) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hgF : g ∈ nextLevelCounterexample := hg.1
    rcases hgF with hg1 | ⟨k, hk⟩
    · left; rw [Set.mem_singleton_iff] at hg1; rw [hg1]; exact Set.mem_singleton _
    · right
      rw [← hk]
      exact levelData_one_pairChar k
  · intro htb
    -- pairChars are on the sphere and pairwise 1/2 separated
    have hmem : ∀ k, pairChar k ∈ walshSphere nextLevelCounterexample (dictator 2) 0 := by
      intro k
      refine ⟨Or.inr ⟨k, rfl⟩, ?_⟩
      simpa using dist_dictator_pairChar k
    have hfin := (totallyBounded_iff_levelData_finite _).1 htb 1
    -- levelData 1 of pairChar is 0, so that doesn't separate them. Use level 2.
    have hfin2 := (totallyBounded_iff_levelData_finite _).1 htb 2
    have hinj : Function.Injective (fun k => levelData 2 (pairChar k)) := by
      intro j k hjk
      by_contra hne
      have hdata : levelData 2 (pairChar j) = levelData 2 (pairChar k) := hjk
      have hag : walshAgreeLe (pairChar j).1 (pairChar k).1 2 := (levelData_eq_iff 2 _ _).1 hdata
      have hdist : dist (pairChar j) (pairChar k) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
        (walshDist_le_iff _ _ 2).2 hag
      rw [dist_pairChar_pairChar hne] at hdist
      norm_num at hdist
    have hinf : (Set.range (fun k => levelData 2 (pairChar k))).Infinite :=
      Set.infinite_range_of_injective hinj
    apply hinf
    refine Set.Finite.subset hfin2 ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨pairChar k, hmem k, rfl⟩



/-- A sequence stabilizes at every level when, for each d, its degree-≤d data is eventually constant. -/
def StabilizesAtEachLevel (u : ℕ → WalshPoint) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ k ≥ N, levelData d (u k) = levelData d (u N)

theorem cauchySeq_iff_stabilizes (u : ℕ → WalshPoint) :
    CauchySeq u ↔ StabilizesAtEachLevel u := by
  constructor
  · intro hc d
    have hε : (0 : ℝ) < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc _ hε
    refine ⟨N, fun k hk => ?_⟩
    have := hN k hk N le_rfl
    exact ((levelData_eq_iff d (u k) (u N)).2
      (walshAgreeLe_symm (walshDist_lt_pow_imp_agree (u N).1 (u k).1 d (by
        rw [dist_comm] at this; exact this)))).symm ▸ rfl
  · intro hs
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨d, hd⟩ := exists_pow_lt hε
    obtain ⟨N, hN⟩ := hs d
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : levelData d (u m) = levelData d (u n) := (hN m hm).trans (hN n hn).symm
    have hag := (levelData_eq_iff d (u m) (u n)).1 h1
    have : dist (u m) (u n) ≤ (2 : ℝ) ^ (-(d : ℤ)) := (walshDist_le_iff _ _ d).2 hag
    exact lt_of_le_of_lt this hd

/-- A coefficient profile is a function assigning a real number to each finite set of coordinates. -/
abbrev WalshProfile := Finset ℕ → ℝ

/-- The sequence realizes the profile c if at every level its data eventually equals c. -/
def RealizesProfile (u : ℕ → WalshPoint) (c : WalshProfile) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ S : Finset ℕ, S.card ≤ d → (u k).1.coeff S = c S

/-- The profile is realized in F if some point of F has exactly those coefficients. -/
def ProfileRealizedIn (F : Set WalshPoint) (c : WalshProfile) : Prop :=
  ∃ f ∈ F, ∀ S, f.1.coeff S = c S

lemma stabilizes_realizes (u : ℕ → WalshPoint) (hs : StabilizesAtEachLevel u) :
    ∃ c : WalshProfile, RealizesProfile u c := by
  classical
  refine ⟨fun S => (u (Classical.choose (hs S.card))).1.coeff S, ?_⟩
  intro d
  -- need uniform N for all S with card ≤ d. Take max of chosen indices? The chosen N depends on S.card, and stabilization at level d controls all S of card ≤ d.
  obtain ⟨N, hN⟩ := hs d
  refine ⟨N, fun k hk S hS => ?_⟩
  -- (u k) agrees with (u N) through d
  have hkN : levelData d (u k) = levelData d (u N) := hN k hk
  have hag := (levelData_eq_iff d (u k) (u N)).1 hkN
  -- chosen index for S.card
  let M := Classical.choose (hs S.card)
  have hM := Classical.choose_spec (hs S.card)
  -- compare u N and u M at level S.card ≤ d? Stabilization at level S.card.
  -- Use stabilization at level d which implies later terms agree through d.
  -- M may be before N.
  have hNM : levelData d (u (max N M)) = levelData d (u N) := hN _ (le_max_left _ _)
  have hMM : levelData S.card (u (max N M)) = levelData S.card (u M) := hM _ (le_max_right _ _)
  have e1 : (u k).1.coeff S = (u N).1.coeff S := hag S hS
  have e2 : (u (max N M)).1.coeff S = (u N).1.coeff S :=
    (levelData_eq_iff d _ _).1 hNM S hS
  have e3 : (u (max N M)).1.coeff S = (u M).1.coeff S :=
    (levelData_eq_iff S.card _ _).1 hMM S le_rfl
  change (u k).1.coeff S = (u M).1.coeff S
  rw [e1, ← e2, e3]



lemma tendsto_of_realizes {u : ℕ → WalshPoint} {f : WalshPoint} {c : WalshProfile}
    (hu : RealizesProfile u c) (hf : ∀ S, f.1.coeff S = c S) :
    Filter.Tendsto u Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_pow_lt hε
  obtain ⟨N, hN⟩ := hu d
  refine ⟨N, fun k hk => ?_⟩
  have hag : walshAgreeLe (u k).1 f.1 d := by
    intro S hS
    rw [hN k hk S hS, hf S]
  have : dist (u k) f ≤ (2 : ℝ) ^ (-(d : ℤ)) := (walshDist_le_iff _ _ d).2 hag
  exact lt_of_le_of_lt this hd

lemma realizes_of_tendsto {u : ℕ → WalshPoint} {f : WalshPoint}
    (hu : Filter.Tendsto u Filter.atTop (nhds f)) :
    RealizesProfile u (fun S => f.1.coeff S) := by
  intro d
  have hε : (0 : ℝ) < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu _ hε
  refine ⟨N, fun k hk S hS => ?_⟩
  have := hN k hk
  have hag := walshDist_lt_pow_imp_agree (u k).1 f.1 d this
  exact hag S hS

/-- Completeness criterion: a subclass F is complete iff every profile that is realized as the
stabilizing profile of a sequence in F is realized by a point of F. -/
theorem isComplete_iff_profiles_realized (F : Set WalshPoint) :
    IsComplete F ↔
      ∀ (u : ℕ → WalshPoint) (c : WalshProfile),
        (∀ n, u n ∈ F) → StabilizesAtEachLevel u → RealizesProfile u c → ProfileRealizedIn F c := by
  constructor
  · intro hF u c huF hs hr
    have hcau : CauchySeq u := (cauchySeq_iff_stabilizes u).2 hs
    obtain ⟨f, hfF, htend⟩ := cauchySeq_tendsto_of_isComplete hF huF hcau
    refine ⟨f, hfF, fun S => ?_⟩
    -- f realizes c
    have hr' := realizes_of_tendsto htend
    obtain ⟨N1, hN1⟩ := hr S.card
    obtain ⟨N2, hN2⟩ := hr' S.card
    let k := max N1 N2
    have e1 := hN1 k (le_max_left _ _) S le_rfl
    have e2 := hN2 k (le_max_right _ _) S le_rfl
    exact e2.symm.trans e1
  · intro hprof
    rw [← completeSpace_coe_iff_isComplete]
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro u hu
    let v : ℕ → WalshPoint := fun n => (u n).1
    have hvF : ∀ n, v n ∈ F := fun n => (u n).2
    have hvc : CauchySeq v := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn⟩
    have hs : StabilizesAtEachLevel v := (cauchySeq_iff_stabilizes v).1 hvc
    obtain ⟨c, hc⟩ := stabilizes_realizes v hs
    obtain ⟨f, hfF, hfc⟩ := hprof v c hvF hs hc
    refine ⟨⟨f, hfF⟩, ?_⟩
    rw [tendsto_subtype_rng]
    exact tendsto_of_realizes hc hfc




lemma walshSphere_eq_inter (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) :
    walshSphere F f d = walshBall F f d ∩ {g | dist f g = (2 : ℝ) ^ (-(d : ℤ))} := by
  ext g
  simp only [walshSphere, walshBall, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hF, h⟩; exact ⟨⟨hF, le_of_eq h⟩, h⟩
  · rintro ⟨⟨hF, _⟩, h⟩; exact ⟨hF, h⟩

lemma isClosed_dist_eq (f : WalshPoint) (r : ℝ) : IsClosed {g : WalshPoint | dist f g = r} :=
  isClosed_eq (continuous_const.dist continuous_id) continuous_const

/-- A closed ball is complete whenever the ambient class is complete, and the sphere is closed in
the ball, hence complete whenever the ball is. -/
theorem sphere_isComplete_of_ball_isComplete (F : Set WalshPoint) (f : WalshPoint) (d : ℕ)
    (h : IsComplete (walshBall F f d)) : IsComplete (walshSphere F f d) := by
  rw [walshSphere_eq_inter, isComplete_iff_clusterPt]
  intro l hl hlsub
  have hlball : l ≤ Filter.principal (walshBall F f d) :=
    hlsub.trans (Filter.principal_mono.2 Set.inter_subset_left)
  obtain ⟨x, hx, hcl⟩ := isComplete_iff_clusterPt.1 h l hl hlball
  refine ⟨x, ⟨hx, ?_⟩, hcl⟩
  have hclosed := isClosed_dist_eq f ((2 : ℝ) ^ (-(d : ℤ)))
  have : l ≤ Filter.principal {g : WalshPoint | dist f g = (2 : ℝ) ^ (-(d : ℤ))} :=
    hlsub.trans (Filter.principal_mono.2 Set.inter_subset_right)
  have hmem : x ∈ closure {g : WalshPoint | dist f g = (2 : ℝ) ^ (-(d : ℤ))} := mem_closure_iff_clusterPt.2 (hcl.mono this)
  rwa [hclosed.closure_eq] at hmem

/-- Compactness of an admissible sphere is equivalent to total boundedness plus completeness of
the sphere. -/
theorem sphere_isCompact_iff (F : Set WalshPoint) (f : WalshPoint) (d : ℕ) :
    IsCompact (walshSphere F f d) ↔
      TotallyBounded (walshSphere F f d) ∧ IsComplete (walshSphere F f d) :=
  isCompact_iff_totallyBounded_isComplete

/-- If the ball is complete, the sphere is compact iff it is totally bounded, iff every level of
data on the sphere is finite. -/
theorem sphere_isCompact_iff_of_ball_isComplete (F : Set WalshPoint) (f : WalshPoint) (d : ℕ)
    (h : IsComplete (walshBall F f d)) :
    IsCompact (walshSphere F f d) ↔ ∀ k : ℕ, (levelData k '' walshSphere F f d).Finite := by
  rw [sphere_isCompact_iff]
  constructor
  · rintro ⟨htb, _⟩
    exact (totallyBounded_iff_levelData_finite _).1 htb
  · intro hfin
    exact ⟨(totallyBounded_iff_levelData_finite _).2 hfin, sphere_isComplete_of_ball_isComplete F f d h⟩



lemma dictator_ne {i j : ℕ} (hij : i ≠ j) : ({i} : Finset ℕ) ≠ {j} := by
  intro h; exact hij (Finset.singleton_injective h)

lemma dist_dictator_dictator {i j : ℕ} (hij : i ≠ j) : dist (dictator i) (dictator j) = 1 := by
  have h := dist_char_char (T := {i}) (U := {j}) (dictator_ne hij) (by simp) (by simp)
  simpa [dictator] using h

/-- Any class containing infinitely many dictators has a non-totally-bounded admissible sphere. -/
theorem not_totallyBounded_sphere_of_infinite_dictators (F : Set WalshPoint)
    (hinf : {i : ℕ | dictator i ∈ F}.Infinite) :
    ∃ i : ℕ, dictator i ∈ F ∧ ¬ TotallyBounded (walshSphere F (dictator i) 0) := by
  obtain ⟨i, hi⟩ := hinf.nonempty
  refine ⟨i, hi, ?_⟩
  intro htb
  have hfin := (totallyBounded_iff_levelData_finite _).1 htb 1
  have hinj : Function.Injective (fun k : ℕ => levelData 1 (dictator k)) := by
    intro a b hab
    by_contra hne
    have hag : walshAgreeLe (dictator a).1 (dictator b).1 1 := (levelData_eq_iff 1 _ _).1 hab
    have hle : dist (dictator a) (dictator b) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
      (walshDist_le_iff _ _ 1).2 hag
    rw [dist_dictator_dictator hne] at hle
    norm_num at hle
  have hsub : (fun k => levelData 1 (dictator k)) '' ({k | dictator k ∈ F} \ {i}) ⊆
      levelData 1 '' walshSphere F (dictator i) 0 := by
    rintro _ ⟨k, ⟨hkF, hki⟩, rfl⟩
    have hne : k ≠ i := by simpa using hki
    refine ⟨dictator k, ⟨hkF, ?_⟩, rfl⟩
    simpa using dist_dictator_dictator (Ne.symm hne)
  have hinf' : ({k | dictator k ∈ F} \ {i}).Infinite := hinf.sdiff (Set.finite_singleton i)
  have himg : ((fun k => levelData 1 (dictator k)) '' ({k | dictator k ∈ F} \ {i})).Infinite :=
    hinf'.image (hinj.injOn)
  exact himg (hfin.subset hsub)

theorem not_compact_sphere_of_infinite_dictators (F : Set WalshPoint)
    (hinf : {i : ℕ | dictator i ∈ F}.Infinite) :
    ∃ i : ℕ, dictator i ∈ F ∧ ¬ IsCompact (walshSphere F (dictator i) 0) := by
  obtain ⟨i, hi, htb⟩ := not_totallyBounded_sphere_of_infinite_dictators F hinf
  exact ⟨i, hi, fun hc => htb hc.totallyBounded⟩

/-- Boolean exact-support spectra of total influence at most M. -/
def boundedInfluenceClass (M : ℝ) : Set WalshPoint :=
  {f | IsBooleanSpectrum f.1 ∧ totalInfluence f.1 ≤ M}

/-- Boolean exact-support spectra of Fourier spectral norm at most M. -/
def boundedSpectralNormClass (M : ℝ) : Set WalshPoint :=
  {f | IsBooleanSpectrum f.1 ∧ spectralNorm f.1 ≤ M}

lemma dictator_mem_boundedInfluence {M : ℝ} (hM : 1 ≤ M) (i : ℕ) :
    dictator i ∈ boundedInfluenceClass M := by
  refine ⟨walshCharSpec_boolean _, ?_⟩
  change totalInfluence (walshCharSpec {i}) ≤ M
  rw [walshCharSpec_influence, Finset.card_singleton]
  simpa using hM

lemma dictator_mem_boundedSpectralNorm {M : ℝ} (hM : 1 ≤ M) (i : ℕ) :
    dictator i ∈ boundedSpectralNormClass M := by
  refine ⟨walshCharSpec_boolean _, ?_⟩
  change spectralNorm (walshCharSpec {i}) ≤ M
  rw [walshCharSpec_spectralNorm]
  exact hM

lemma infinite_dictators_boundedInfluence {M : ℝ} (hM : 1 ≤ M) :
    {i : ℕ | dictator i ∈ boundedInfluenceClass M}.Infinite := by
  have : {i : ℕ | dictator i ∈ boundedInfluenceClass M} = Set.univ := by
    ext i; simp [dictator_mem_boundedInfluence hM]
  rw [this]; exact Set.infinite_univ

lemma infinite_dictators_boundedSpectralNorm {M : ℝ} (hM : 1 ≤ M) :
    {i : ℕ | dictator i ∈ boundedSpectralNormClass M}.Infinite := by
  have : {i : ℕ | dictator i ∈ boundedSpectralNormClass M} = Set.univ := by
    ext i; simp [dictator_mem_boundedSpectralNorm hM]
  rw [this]; exact Set.infinite_univ

/-- Bounded influence (threshold at least 1) does not restore compact admissible spheres. -/
theorem boundedInfluence_not_compact_sphere {M : ℝ} (hM : 1 ≤ M) :
    ∃ i : ℕ, ¬ IsCompact (walshSphere (boundedInfluenceClass M) (dictator i) 0) := by
  obtain ⟨i, _, h⟩ := not_compact_sphere_of_infinite_dictators _ (infinite_dictators_boundedInfluence hM)
  exact ⟨i, h⟩

/-- Bounded Fourier spectral norm (threshold at least 1) does not restore compact admissible spheres. -/
theorem boundedSpectralNorm_not_compact_sphere {M : ℝ} (hM : 1 ≤ M) :
    ∃ i : ℕ, ¬ IsCompact (walshSphere (boundedSpectralNormClass M) (dictator i) 0) := by
  obtain ⟨i, _, h⟩ := not_compact_sphere_of_infinite_dictators _ (infinite_dictators_boundedSpectralNorm hM)
  exact ⟨i, h⟩



theorem juntaClass_isCompact (W : Finset ℕ) : IsCompact (juntaClass W) :=
  (juntaClass_finite W).isCompact

theorem juntaClass_isComplete (W : Finset ℕ) : IsComplete (juntaClass W) :=
  (juntaClass_isCompact W).isComplete

theorem juntaClass_sphere_isCompact (W : Finset ℕ) (f : WalshPoint) (d : ℕ) :
    IsCompact (walshSphere (juntaClass W) f d) := by
  have hfin : (walshSphere (juntaClass W) f d).Finite :=
    (juntaClass_finite W).subset (fun _ hg => hg.1)
  exact hfin.isCompact

/-- The finite-coordinate class, as a metric space. -/
abbrev JuntaSpace (W : Finset ℕ) := ↥(juntaClass W)

instance (W : Finset ℕ) : CompleteSpace (JuntaSpace W) :=
  (completeSpace_coe_iff_isComplete).2 (juntaClass_isComplete W)

theorem juntaSpace_spheres_compact (W : Finset ℕ) :
    AdmissibleSpheresCompact (JuntaSpace W) cantorRadii := by
  intro x r hr hrpos
  -- the sphere in the subtype is finite
  have : Finite (JuntaSpace W) := (juntaClass_finite W).to_subtype
  exact (Set.toFinite _).isCompact

/-- Positive case: Boolean functions depending only on a fixed finite coordinate set have compact
admissible spheres, hence under ZhaoXuQuasicontinuousHypothesis their formal-ball poset is
quasicontinuous. -/
theorem juntaSpace_formalBall_isQuasicontinuous (hZX : ZhaoXuQuasicontinuousHypothesis)
    (W : Finset ℕ) :
    IsQuasicontinuousDcpo (FormalBall (JuntaSpace W) cantorRadii) :=
  hZX (JuntaSpace W) cantorRadii cantorRadii_isAdmissible (juntaSpace_spheres_compact W)

/-- The class is finitely supported when all its members depend only on one fixed finite set of
coordinates. -/
def IsFinitelySupported (F : Set WalshPoint) : Prop :=
  ∃ W : Finset ℕ, ∀ f ∈ F, DependsOnlyOn f.1 W

/-- Closed under relabelling of coordinates. -/
def ClosedUnderCoordinatePermutations (F : Set WalshPoint) : Prop :=
  ∀ (σ : Equiv.Perm ℕ) (f : WalshPoint), f ∈ F →
    ∃ g ∈ F, ∀ S : Finset ℕ, g.1.coeff S = f.1.coeff (S.image σ.symm)

/-- Remaining open question: is there an infinite class of Boolean Walsh spectra, closed under
coordinate permutations, which is complete and has totally bounded admissible spheres, but is not
finitely supported? -/
def CantorInfiniteNonJuntaCompactSphereQuestion : Prop :=
  ∃ F : Set WalshPoint,
    (∀ f ∈ F, IsBooleanSpectrum f.1) ∧
    F.Infinite ∧
    ClosedUnderCoordinatePermutations F ∧
    IsComplete F ∧
    (∀ f ∈ F, ∀ d : ℕ, TotallyBounded (walshSphere F f d)) ∧
    ¬ IsFinitelySupported F

/-!
Natural guess for a positive answer: restrict to Boolean spectra whose degree-j Fourier support
is confined to a fixed finite window of coordinates for each level j (a fixed window per level,
possibly growing with j), together with a tail condition preventing Fourier mass from escaping to
arbitrarily high levels along Cauchy sequences. The window condition makes each level's data range
over a finite set, which gives total boundedness of spheres by sphere_totallyBounded_iff, while the
tail condition is meant to restore completeness, which fails for the unrestricted class by the
parity sequence. Whether such a class can be infinite, permutation-closed and not finitely
supported is left open.
-/



/-- The restricted compact-sphere question for a class `F`: every admissible sphere within `F`
is compact. -/
def CantorRestrictedCompactQuestion (F : Set WalshPoint) : Prop :=
  ∀ f ∈ F, ∀ d : ℕ, IsCompact (walshSphere F f d)

theorem not_cantorRestrictedCompactQuestion_boundedInfluence {M : ℝ} (hM : 1 ≤ M) :
    ¬ CantorRestrictedCompactQuestion (boundedInfluenceClass M) := by
  intro h
  obtain ⟨i, _, hc⟩ := not_compact_sphere_of_infinite_dictators _ (infinite_dictators_boundedInfluence hM)
  exact hc (h _ (dictator_mem_boundedInfluence hM i) 0)

theorem not_cantorRestrictedCompactQuestion_boundedSpectralNorm {M : ℝ} (hM : 1 ≤ M) :
    ¬ CantorRestrictedCompactQuestion (boundedSpectralNormClass M) := by
  intro h
  obtain ⟨i, _, hc⟩ := not_compact_sphere_of_infinite_dictators _ (infinite_dictators_boundedSpectralNorm hM)
  exact hc (h _ (dictator_mem_boundedSpectralNorm hM i) 0)


end Anthony2026
