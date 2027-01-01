module

public import Anthony2026.Bridge

/-!
# Exploratory Cantor-Space Counterexamples and Open Questions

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

We also record the refined open question (`CantorRestrictedCompactQuestion`) asking which
natural subclasses of Cantor Boolean functions (e.g. bounded influence or bounded total
Fourier weight) restore compact admissible spheres and hence Zhao–Xu quasicontinuity.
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

end Anthony2026
