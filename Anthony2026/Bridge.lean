module

public import Anthony2026.RivalCounting
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.ScottTopology

/-!
# A Bridge to Formal Balls with Discrete Radii

This file builds a formal bridge between Martin Anthony's Fourier determination degree
(`detDeg`, arXiv:2612.47375v1) and the domain-theoretic framework of formal balls with
discrete radii studied by Chongyun Zhao and Xiaoquan Xu
(*"Finite approximation and quasicontinuity of formal balls with discrete radii"*,
arXiv:2612.40920v1, 24 December 2026).

## Structure

1. **Finite-`n` Chow ultrametric (proved outright)**:
   - `chowAgree f g ∈ {-1, 0, …, n}`: largest Fourier degree through which `f` and `g`
     have identical Chow coefficients (or `-1` if they differ at degree 0).
   - `chowDist f g`: `0` if `f = g`, else `2^(-chowAgree f g)`. Proved to be an
     ultrametric (`chowDist_ultrametric`), using Fourier inversion for `chowDist f g = 0 ↔ f = g`.
   - Closed balls `{g | chowDist f g ≤ 2^(-d)}` coincide with Chow equivalence classes
     `chowClass d f` (`closedBall_eq_chowClass`).
   - `ChowSpace n`: wrapper type carrying the `MetricSpace` instance for `chowDist`.

2. **Formal-ball poset `B_S(X)` with discrete radii (proved outright)**:
   - `FormalBall X S`: pairs `(x, r) ∈ X × S` ordered by `(x, r) ≤ (y, s) ↔ dist x y ≤ r - s`.
   - `PartialOrder (FormalBall X S)`, maximal elements characterized by `r = 0`
     (`isMax_iff_radius_eq_zero`), and maximal-element shadows `maxShadow b = Metric.closedBall b.center b.radius`.
   - Dictionary for `ChowSpace n` with `chowRadii n = {0} ∪ {2^(-d) | d ≤ n}`:
     - `detDeg f` equals the formal-ball isolation index `ballIsolationIndex f`,
     - distinct degree-`d` Chow vectors = distinct closed balls of radius `2^(-d)` = minimal
       covering number `chowCoveringNumber n d`,
     - **Theorem 1 restated** (`thm_A_formalBall`) in terms of `ballIsolationIndex`.

3. **Zhao–Xu domain-theoretic transfer (conditional on explicit hypotheses)**:
   - Statements of `IsDcpo`, `FinWayBelow`, `IsQuasicontinuousDcpo`, `IsAdmissibleRadiusSet`,
     `AdmissibleSpheresCompact`, and Mathlib's Scott topology `Topology.WithScott`.
   - Explicit hypotheses `ZhaoXuDcpoHypothesis`, `ZhaoXuQuasicontinuousHypothesis`, and
     `ZhaoXuScottLocallyCompactHypothesis` (no `axiom`, no `sorry`).
   - Transfer theorems showing `ChowSpace n` with `chowRadii n` satisfies all hypotheses
     of Zhao–Xu and therefore inherits dcpo, quasicontinuity, and locally compact Scott
     topology structure.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter

/-! ## 1. The finite-n Chow ultrametric -/

/-- The set of degrees `d ≤ n` at which `f` and `g` have identical degree-`≤ d` Chow vectors. -/
def agreeLevels {n : ℕ} (f g : BoolFun n) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun d => ∀ S : Finset (Fin n), S.card ≤ d → chowCoeff f S = chowCoeff g S)

/-- The Chow agreement index `a(f, g) ∈ {-1, 0, …, n}`: the largest `d ≤ n` such that
    `f` and `g` agree on all Chow coefficients of degree `≤ d`, or `-1` if they differ at degree 0. -/
def chowAgree {n : ℕ} (f g : BoolFun n) : ℤ :=
  if h : (agreeLevels f g).Nonempty then ((agreeLevels f g).max' h : ℤ) else -1

lemma chowAgree_ge_neg_one {n : ℕ} (f g : BoolFun n) : -1 ≤ chowAgree f g := by
  unfold chowAgree
  split_ifs with h
  · have : (0 : ℤ) ≤ ((agreeLevels f g).max' h : ℤ) := Nat.cast_nonneg _
    omega
  · exact le_refl _

lemma chowAgree_le_n {n : ℕ} (f g : BoolFun n) : chowAgree f g ≤ (n : ℤ) := by
  unfold chowAgree
  split_ifs with h
  · have hmem := Finset.max'_mem (agreeLevels f g) h
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  · omega

lemma chowAgree_symm {n : ℕ} (f g : BoolFun n) : chowAgree f g = chowAgree g f := by
  have heq : agreeLevels f g = agreeLevels g f := by
    ext d; simp only [agreeLevels, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun S hS => (h2 S hS).symm⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun S hS => (h2 S hS).symm⟩⟩
  unfold chowAgree
  simp [heq]

lemma chowAgree_ge_iff {n : ℕ} {f g : BoolFun n} {d : ℕ} (hd : d ≤ n) :
    (d : ℤ) ≤ chowAgree f g ↔ g ∈ chowClass d f := by
  constructor
  · intro hle
    unfold chowAgree at hle
    split_ifs at hle with hne
    · have hmax : d ≤ (agreeLevels f g).max' hne := by exact_mod_cast hle
      have hmem := (Finset.mem_filter.mp (Finset.max'_mem (agreeLevels f g) hne)).2
      rw [chowClass, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun S hS => hmem S (hS.trans hmax)⟩
    · omega
  · intro hg
    have hd_mem : d ∈ agreeLevels f g := by
      rw [agreeLevels, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hd, (Finset.mem_filter.mp hg).2⟩
    have hne : (agreeLevels f g).Nonempty := ⟨d, hd_mem⟩
    unfold chowAgree
    simp only [hne, ↓reduceDIte]
    exact_mod_cast Finset.le_max' (agreeLevels f g) d hd_mem

lemma chowAgree_eq_n_iff {n : ℕ} (f g : BoolFun n) :
    chowAgree f g = (n : ℤ) ↔ f = g := by
  constructor
  · intro h
    have hge : (n : ℤ) ≤ chowAgree f g := le_of_eq h.symm
    have hg : g ∈ chowClass n f := (chowAgree_ge_iff (le_refl n)).mp hge
    have hall : ∀ S : Finset (Fin n), chowCoeff f S = chowCoeff g S := fun S =>
      (Finset.mem_filter.mp hg).2 S ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
    funext x
    have hinv_f := fourier_inversion (boolVal f) x
    have hinv_g := fourier_inversion (boolVal g) x
    have hcoeff : ∀ S : Finset (Fin n), fourierCoeff (boolVal f) S = fourierCoeff (boolVal g) S := by
      intro S
      unfold fourierCoeff
      have hf : ∑ y : Cube n, boolVal f y * chi S y = (chowCoeff f S : ℝ) := by
        unfold chowCoeff fourierCoeffZ; push_cast
        apply Finset.sum_congr rfl; intro y _; simp [boolVal, boolValZ, chi, signReal, signInt]
      have hg' : ∑ y : Cube n, boolVal g y * chi S y = (chowCoeff g S : ℝ) := by
        unfold chowCoeff fourierCoeffZ; push_cast
        apply Finset.sum_congr rfl; intro y _; simp [boolVal, boolValZ, chi, signReal, signInt]
      rw [hf, hg', hall S]
    have hval : boolVal f x = boolVal g x := by
      rw [← hinv_f, ← hinv_g]
      apply Finset.sum_congr rfl; intro S _; rw [hcoeff S]
    unfold boolVal signReal at hval
    cases hf : f x <;> cases hg' : g x <;> simp [hf, hg'] at hval ⊢
    · norm_num at hval
    · norm_num at hval
  · rintro rfl
    apply le_antisymm (chowAgree_le_n f f)
    exact (chowAgree_ge_iff (le_refl n)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)

lemma chowAgree_ultrametric {n : ℕ} (f g h : BoolFun n) :
    min (chowAgree f g) (chowAgree g h) ≤ chowAgree f h := by
  by_cases hneg : min (chowAgree f g) (chowAgree g h) = -1
  · rw [hneg]; exact chowAgree_ge_neg_one f h
  · have hge0 : 0 ≤ min (chowAgree f g) (chowAgree g h) := by
      have h1 := chowAgree_ge_neg_one f g
      have h2 := chowAgree_ge_neg_one g h
      omega
    set m : ℕ := (min (chowAgree f g) (chowAgree g h)).toNat
    have hm_eq : (m : ℤ) = min (chowAgree f g) (chowAgree g h) := Int.toNat_of_nonneg hge0
    have hm_le_n : m ≤ n := by
      have := min_le_left (chowAgree f g) (chowAgree g h)
      have := chowAgree_le_n f g
      omega
    rw [← hm_eq, chowAgree_ge_iff hm_le_n, chowClass, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun S hS => ?_⟩
    have hfg : g ∈ chowClass m f :=
      (chowAgree_ge_iff hm_le_n).mp (hm_eq ▸ min_le_left _ _)
    have hgh : h ∈ chowClass m g :=
      (chowAgree_ge_iff hm_le_n).mp (hm_eq ▸ min_le_right _ _)
    exact ((Finset.mem_filter.mp hfg).2 S hS).trans ((Finset.mem_filter.mp hgh).2 S hS)

/-- The Chow ultrametric on `BoolFun n`: `δ(f, g) = 0` if `f = g`, else `2^(-a(f, g))`. -/
noncomputable def chowDist {n : ℕ} (f g : BoolFun n) : ℝ :=
  if f = g then 0 else (2 : ℝ) ^ (-chowAgree f g)

lemma chowDist_self {n : ℕ} (f : BoolFun n) : chowDist f f = 0 := by
  simp [chowDist]

lemma chowDist_nonneg {n : ℕ} (f g : BoolFun n) : 0 ≤ chowDist f g := by
  unfold chowDist
  split_ifs
  · exact le_refl _
  · positivity

lemma chowDist_eq_zero {n : ℕ} (f g : BoolFun n) : chowDist f g = 0 ↔ f = g := by
  unfold chowDist
  split_ifs with h
  · simp [h]
  · constructor
    · intro h0
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-chowAgree f g) := by positivity
      linarith
    · intro heq; exact absurd heq h

lemma chowDist_symm {n : ℕ} (f g : BoolFun n) : chowDist f g = chowDist g f := by
  unfold chowDist
  by_cases h : f = g
  · subst h; simp
  · have h' : g ≠ f := Ne.symm h
    simp [h, h', chowAgree_symm]

/-- **Ultrametric inequality** for `chowDist`: `δ(f, h) ≤ max (δ(f, g)) (δ(g, h))`. -/
theorem chowDist_ultrametric {n : ℕ} (f g h : BoolFun n) :
    chowDist f h ≤ max (chowDist f g) (chowDist g h) := by
  by_cases hfh : f = h
  · subst hfh; rw [chowDist_self]
    exact le_trans (chowDist_nonneg f g) (le_max_left _ _)
  by_cases hfg : f = g
  · subst hfg; exact le_max_right _ _
  by_cases hgh : g = h
  · subst hgh; exact le_max_left _ _
  unfold chowDist
  simp only [hfh, hfg, hgh, ↓reduceIte]
  have hu := chowAgree_ultrametric f g h
  rcases le_total (chowAgree f g) (chowAgree g h) with hle | hle
  · rw [min_eq_left hle] at hu
    apply le_trans _ (le_max_left _ _)
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  · rw [min_eq_right hle] at hu
    apply le_trans _ (le_max_right _ _)
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

lemma chowDist_triangle {n : ℕ} (f g h : BoolFun n) :
    chowDist f h ≤ chowDist f g + chowDist g h := by
  calc chowDist f h ≤ max (chowDist f g) (chowDist g h) := chowDist_ultrametric f g h
    _ ≤ chowDist f g + chowDist g h :=
      max_le (le_add_of_nonneg_right (chowDist_nonneg g h))
        (le_add_of_nonneg_left (chowDist_nonneg f g))

/-- **Dictionary item (3)**: Closed balls of radius `2^(-d)` under `chowDist` are precisely
    the degree-`d` Chow equivalence classes `chowClass d f`. -/
theorem closedBall_eq_chowClass {n : ℕ} (f : BoolFun n) {d : ℕ} (hd : d ≤ n) :
    {g : BoolFun n | chowDist f g ≤ (2 : ℝ) ^ (-(d : ℤ))} = (chowClass d f : Set (BoolFun n)) := by
  ext g
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  by_cases hfg : f = g
  · subst hfg
    simp only [chowDist_self]
    exact ⟨fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩,
           fun _ => by positivity⟩
  · unfold chowDist
    simp only [hfg, ↓reduceIte]
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    constructor
    · intro hle
      exact (chowAgree_ge_iff hd).mp (by omega)
    · intro hg
      have := (chowAgree_ge_iff hd).mpr hg
      omega

/-- Wrapper type equipping `BoolFun n` with the Chow ultrametric `MetricSpace` structure. -/
@[ext]
structure ChowSpace (n : ℕ) where
  val : BoolFun n
deriving DecidableEq

instance (n : ℕ) : Fintype (ChowSpace n) :=
  Fintype.ofEquiv (BoolFun n)
    { toFun := ChowSpace.mk
      invFun := ChowSpace.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance (n : ℕ) : MetricSpace (ChowSpace n) where
  dist x y := chowDist x.val y.val
  dist_self x := chowDist_self x.val
  dist_comm x y := chowDist_symm x.val y.val
  dist_triangle x y z := chowDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := ChowSpace.ext ((chowDist_eq_zero x.val y.val).mp h)

/-- `ChowSpace n` is finite, hence complete as a metric space. -/
instance (n : ℕ) : CompleteSpace (ChowSpace n) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hε : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((2 : ℝ) ^ (-(n : ℤ))) hε
    refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_⟩
    have hlt : dist (u m) (u N) < (2 : ℝ) ^ (-(n : ℤ)) := hN m hm N (le_refl N)
    by_contra hne
    have hval : (u m).val ≠ (u N).val := fun h => hne (ChowSpace.ext h)
    have hge : (2 : ℝ) ^ (-(n : ℤ)) ≤ dist (u m) (u N) := by
      show (2 : ℝ) ^ (-(n : ℤ)) ≤ chowDist (u m).val (u N).val
      unfold chowDist
      simp only [hval, ↓reduceIte]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := chowAgree_le_n (u m).val (u N).val; omega)
    linarith

/-! ## 2. Formal-ball poset B_S(X) with discrete radii (Zhao–Xu) -/

/-- The formal-ball poset `B_S(X) = X × S` over a metric space `X` with radius set `S ⊆ ℝ`,
    ordered by `(x, r) ≤ (y, s) ↔ dist x y ≤ r - s`. -/
@[ext]
structure FormalBall (X : Type*) (S : Set ℝ) where
  center : X
  radius : S

instance {X : Type*} [MetricSpace X] {S : Set ℝ} : PartialOrder (FormalBall X S) where
  le a b := dist a.center b.center ≤ (a.radius : ℝ) - (b.radius : ℝ)
  le_refl a := by simp
  le_trans a b c hab hbc := by
    calc dist a.center c.center
        ≤ dist a.center b.center + dist b.center c.center := dist_triangle _ _ _
      _ ≤ ((a.radius : ℝ) - (b.radius : ℝ)) + ((b.radius : ℝ) - (c.radius : ℝ)) := add_le_add hab hbc
      _ = (a.radius : ℝ) - (c.radius : ℝ) := by ring
  le_antisymm a b hab hba := by
    have hnn : 0 ≤ dist a.center b.center := dist_nonneg
    have hsym : dist b.center a.center = dist a.center b.center := dist_comm _ _
    have hr : (a.radius : ℝ) = (b.radius : ℝ) := by linarith
    have hd : dist a.center b.center = 0 := by linarith
    exact FormalBall.ext (eq_of_dist_eq_zero hd) (Subtype.ext hr)

/-- Maximal elements of `B_S(X)` are precisely the zero-radius formal balls `(x, 0)`. -/
theorem isMax_iff_radius_eq_zero {X : Type*} [MetricSpace X] {S : Set ℝ}
    (h0 : (0 : ℝ) ∈ S) (hnn : ∀ r ∈ S, (0 : ℝ) ≤ r) (b : FormalBall X S) :
    IsMax b ↔ (b.radius : ℝ) = 0 := by
  constructor
  · intro hmax
    let b0 : FormalBall X S := ⟨b.center, ⟨0, h0⟩⟩
    have hle : b ≤ b0 := by
      show dist b.center b.center ≤ (b.radius : ℝ) - 0
      simp [hnn b.radius.1 b.radius.2]
    have hge : b0 ≤ b := hmax hle
    have hEq : b = b0 := le_antisymm hle hge
    exact congrArg (fun u => (u.radius : ℝ)) hEq
  · intro hr c hbc
    have hc_nn : 0 ≤ (c.radius : ℝ) := hnn c.radius.1 c.radius.2
    have hdist : dist b.center c.center ≤ (b.radius : ℝ) - (c.radius : ℝ) := hbc
    rw [hr] at hdist
    have hd_nn : 0 ≤ dist b.center c.center := dist_nonneg
    have hcr : (c.radius : ℝ) = 0 := by linarith
    have hd0 : dist b.center c.center = 0 := by linarith
    have hEq : b = c := FormalBall.ext (eq_of_dist_eq_zero hd0) (Subtype.ext (by linarith))
    rw [hEq]

/-- The shadow of a formal ball `b` on the maximal elements `{(y, 0) | y ∈ X}`. -/
def maxShadow {X : Type*} [MetricSpace X] {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (b : FormalBall X S) : Set X :=
  {y : X | b ≤ ⟨y, ⟨0, h0⟩⟩}

/-- The maximal-element shadow of `(x, r)` is the closed metric ball `Metric.closedBall x r`. -/
theorem maxShadow_eq_closedBall {X : Type*} [MetricSpace X] {S : Set ℝ}
    (h0 : (0 : ℝ) ∈ S) (b : FormalBall X S) :
    maxShadow h0 b = Metric.closedBall b.center (b.radius : ℝ) := by
  ext y
  simp only [maxShadow, Set.mem_ofPred_eq, Metric.mem_closedBall]
  show dist b.center y ≤ (b.radius : ℝ) - 0 ↔ dist y b.center ≤ (b.radius : ℝ)
  rw [sub_zero, dist_comm]

/-! ## 3. Finite-n Chow formal-ball dictionary -/

/-- The discrete radius set `S_n = {0} ∪ {2^(-d) | 0 ≤ d ≤ n}` for `ChowSpace n`. -/
noncomputable def chowRadii (n : ℕ) : Set ℝ :=
  {0} ∪ Set.range (fun d : Fin (n + 1) => (2 : ℝ) ^ (-(d.1 : ℤ)))

lemma zero_mem_chowRadii (n : ℕ) : (0 : ℝ) ∈ chowRadii n :=
  Or.inl rfl

lemma pow_neg_mem_chowRadii {n d : ℕ} (hd : d ≤ n) :
    (2 : ℝ) ^ (-(d : ℤ)) ∈ chowRadii n :=
  Or.inr ⟨⟨d, Nat.lt_succ_of_le hd⟩, rfl⟩

lemma chowRadii_nonneg (n : ℕ) : ∀ r ∈ chowRadii n, (0 : ℝ) ≤ r := by
  rintro r (rfl | ⟨d, rfl⟩)
  · exact le_refl _
  · positivity

/-- The formal ball `(f, 2^(-d))` in `B_{S_n}(ChowSpace n)`. -/
noncomputable def chowBall {n : ℕ} (f : BoolFun n) (d : ℕ) (hd : d ≤ n) :
    FormalBall (ChowSpace n) (chowRadii n) :=
  ⟨⟨f⟩, ⟨(2 : ℝ) ^ (-(d : ℤ)), pow_neg_mem_chowRadii hd⟩⟩

/-- **Dictionary item (4)**: The maximal-element shadow of `(f, 2^(-d))` is the Chow class `[f]_d`. -/
theorem maxShadow_chowBall {n : ℕ} (f : BoolFun n) {d : ℕ} (hd : d ≤ n) :
    maxShadow (zero_mem_chowRadii n) (chowBall f d hd) =
      {g : ChowSpace n | g.val ∈ chowClass d f} := by
  rw [maxShadow_eq_closedBall]
  ext g
  simp only [Metric.mem_closedBall, Set.mem_ofPred_eq, chowBall]
  have hcb := closedBall_eq_chowClass f hd
  have hmem : g.val ∈ {h : BoolFun n | chowDist f h ≤ (2 : ℝ) ^ (-(d : ℤ))} ↔
      g.val ∈ chowClass d f := by
    rw [hcb]; rfl
  simpa [dist, chowDist_symm] using hmem

/-- **Dictionary item (5a)**: `f` is determined at degree `d` iff `(f, 2^(-d))` has singleton shadow. -/
theorem isDeterminedAt_iff_maxShadow_singleton {n : ℕ} (f : BoolFun n) {d : ℕ} (hd : d ≤ n) :
    IsDeterminedAt d f ↔ maxShadow (zero_mem_chowRadii n) (chowBall f d hd) = {⟨f⟩} := by
  rw [maxShadow_chowBall, ← card_chowClass_eq_one_iff]
  have hself : f ∈ chowClass d f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hfa : f = a := Finset.mem_singleton.mp (ha ▸ hself)
    subst hfa
    ext g
    simp [ha, ChowSpace.ext_iff]
  · intro hset
    have heq : chowClass d f = {f} := by
      ext g
      have := Set.ext_iff.mp hset ⟨g⟩
      simpa [ChowSpace.ext_iff] using this
    rw [heq, Finset.card_singleton]

/-- The formal-ball isolation index of `f`: the least `d ≤ n` such that `(f, 2^(-d))`
    has singleton maximal-element shadow `{f}`. -/
noncomputable def ballIsolationIndex {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {d : ℕ | ∃ hd : d ≤ n, maxShadow (zero_mem_chowRadii n) (chowBall f d hd) = {⟨f⟩}}

/-- **Dictionary item (5b)**: `detDeg f = ballIsolationIndex f`. -/
theorem detDeg_eq_ballIsolationIndex {n : ℕ} (f : BoolFun n) :
    detDeg f = ballIsolationIndex f := by
  unfold ballIsolationIndex
  have hne : {d : ℕ | ∃ hd : d ≤ n, maxShadow (zero_mem_chowRadii n) (chowBall f d hd) = {⟨f⟩}}.Nonempty := by
    refine ⟨detDeg f, detDeg_le_n f, ?_⟩
    exact (isDeterminedAt_iff_maxShadow_singleton f (detDeg_le_n f)).mp (detDeg_spec f)
  apply le_antisymm
  · have hmem : sInf {d : ℕ | ∃ hd : d ≤ n,
        maxShadow (zero_mem_chowRadii n) (chowBall f d hd) = {⟨f⟩}} ∈
        {d : ℕ | ∃ hd : d ≤ n, maxShadow (zero_mem_chowRadii n) (chowBall f d hd) = {⟨f⟩}} :=
      Nat.sInf_mem hne
    obtain ⟨hd, hsh⟩ := hmem
    exact detDeg_le_iff.mpr ((isDeterminedAt_iff_maxShadow_singleton f hd).mpr hsh)
  · exact Nat.sInf_le ⟨detDeg_le_n f,
      (isDeterminedAt_iff_maxShadow_singleton f (detDeg_le_n f)).mp (detDeg_spec f)⟩

/-- **Dictionary item (6)**: The number of distinct degree-`d` Chow equivalence classes equals
    the number of distinct closed balls of radius `2^(-d)` in `ChowSpace n`, and equals the
    minimal cardinality of a cover of `ChowSpace n` by closed balls of radius `2^(-d)`. -/
noncomputable def chowBallCount (n d : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (ChowSpace n)).image
    (fun x => Metric.closedBall x ((2 : ℝ) ^ (-(d : ℤ))))).card

noncomputable def chowClassCount (n d : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (BoolFun n)).image (fun f => chowClass d f)).card

theorem chowBallCount_eq_chowClassCount {n d : ℕ} (hd : d ≤ n) :
    chowBallCount n d = chowClassCount n d := by
  classical
  unfold chowBallCount chowClassCount
  refine Finset.card_bij
    (fun B _ => Finset.univ.filter (fun g : BoolFun n => (⟨g⟩ : ChowSpace n) ∈ B))
    ?_ ?_ ?_
  · intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_image]
    refine ⟨x.val, Finset.mem_univ _, ?_⟩
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall]
    have hcb := closedBall_eq_chowClass x.val hd
    have hmem : g ∈ {h : BoolFun n | chowDist x.val h ≤ (2 : ℝ) ^ (-(d : ℤ))} ↔
        g ∈ chowClass d x.val := by rw [hcb]; rfl
    simpa [dist, chowDist_symm] using hmem.symm
  · intro B₁ hB₁ B₂ hB₂ heq
    ext ⟨g⟩
    have := Finset.ext_iff.mp heq g
    simpa using this
  · intro C hC
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))),
      Finset.mem_image.mpr ⟨⟨f⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall]
    have hcb := closedBall_eq_chowClass f hd
    have hmem : g ∈ {h : BoolFun n | chowDist f h ≤ (2 : ℝ) ^ (-(d : ℤ))} ↔
        g ∈ chowClass d f := by rw [hcb]; rfl
    simpa [dist, chowDist_symm] using hmem

/-- Every cover of `ChowSpace n` by closed balls of radius `2^(-d)` has size at least
    `chowBallCount n d`, and equality is achieved (ultrametric balls partition the space). -/
theorem chowBallCount_le_card_cover {n d : ℕ} (C : Finset (ChowSpace n))
    (hcov : ∀ x : ChowSpace n, ∃ c ∈ C, x ∈ Metric.closedBall c ((2 : ℝ) ^ (-(d : ℤ)))) :
    chowBallCount n d ≤ C.card := by
  classical
  unfold chowBallCount
  have hsub : (Finset.univ : Finset (ChowSpace n)).image
      (fun x => Metric.closedBall x ((2 : ℝ) ^ (-(d : ℤ)))) ⊆
      C.image (fun c => Metric.closedBall c ((2 : ℝ) ^ (-(d : ℤ)))) := by
    intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c, hcC, hxc⟩ := hcov x
    rw [Finset.mem_image]
    refine ⟨c, hcC, ?_⟩
    -- In an ultrametric space, x ∈ B(c, r) implies B(c, r) = B(x, r)
    ext y
    simp only [Metric.mem_closedBall] at hxc ⊢
    constructor
    · intro hyc
      exact (chowDist_ultrametric y.val c.val x.val).trans (max_le hyc (by rw [chowDist_symm]; exact hxc))
    · intro hyx
      exact (chowDist_ultrametric y.val x.val c.val).trans (max_le hyx hxc)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Dictionary item (7)**: Theorem 1 restated purely in formal-ball isolation-index language. -/
theorem thm_A_formalBall (hRM : ReverseMinkowskiHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (ballIsolationIndex f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  simpa [detDeg_eq_ballIsolationIndex] using thm_A hRM hε

/-! ## 4. Zhao–Xu domain-theoretic setup and conditional transfer theorems -/

/-- A poset is a *dcpo* (directed-complete partial order) if every nonempty directed subset
    has a least upper bound. -/
def IsDcpo (P : Type*) [PartialOrder P] : Prop :=
  ∀ D : Set P, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ s : P, IsLUB D s

/-- Finite-set way-below relation `F ≪ x` in a poset `P`: every nonempty directed set whose
    supremum dominates `x` meets the upper set `↑F`. -/
def FinWayBelow {P : Type*} [PartialOrder P] (F : Finset P) (x : P) : Prop :=
  ∀ (D : Set P) (s : P), D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D s → x ≤ s →
    ∃ d ∈ D, ∃ y ∈ F, y ≤ d

/-- A dcpo is *quasicontinuous* (Gierz–Hofmann–Keimel–Lawson–Mislove–Scott; Zhao–Xu) if for
    every `x`, the family of nonempty finite sets `F ≪ x` is directed in the Smyth order
    and separates `x` from every `y` with `¬ x ≤ y`. -/
def IsQuasicontinuousDcpo (P : Type*) [PartialOrder P] : Prop :=
  IsDcpo P ∧
  ∀ x : P,
    (∃ F : Finset P, F.Nonempty ∧ FinWayBelow F x) ∧
    (∀ F₁ F₂ : Finset P, F₁.Nonempty → F₂.Nonempty → FinWayBelow F₁ x → FinWayBelow F₂ x →
      ∃ F₃ : Finset P, F₃.Nonempty ∧ FinWayBelow F₃ x ∧
        ∀ z ∈ F₃, (∃ a ∈ F₁, a ≤ z) ∧ (∃ b ∈ F₂, b ≤ z)) ∧
    (∀ y : P, ¬ x ≤ y → ∃ F : Finset P, F.Nonempty ∧ FinWayBelow F x ∧ ∀ z ∈ F, ¬ z ≤ y)

/-- A discrete radius set `S ⊆ [0, ∞)` containing `0`, where every positive radius is isolated in `S`. -/
def IsAdmissibleRadiusSet (S : Set ℝ) : Prop :=
  (0 : ℝ) ∈ S ∧ (∀ r ∈ S, (0 : ℝ) ≤ r) ∧
  ∀ r ∈ S, r ≠ 0 → ∃ ε > 0, ∀ s ∈ S, s ≠ r → ε ≤ |s - r|

/-- Compactness of admissible spheres `{y ∈ X | dist x y = r}` for positive `r ∈ S` (Zhao–Xu). -/
def AdmissibleSpheresCompact (X : Type*) [MetricSpace X] (S : Set ℝ) : Prop :=
  ∀ (x : X) (r : ℝ), r ∈ S → 0 < r → IsCompact {y : X | dist x y = r}

/-- Explicit hypothesis for Zhao–Xu's dcpo characterization of `B_S(X)` (arXiv:2612.40920v1):
    if `X` is a complete metric space and `S` is an admissible discrete radius set,
    then `FormalBall X S` is a dcpo. -/
def ZhaoXuDcpoHypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (S : Set ℝ),
    IsAdmissibleRadiusSet S → IsDcpo (FormalBall X S)

/-- Explicit hypothesis for Zhao–Xu's quasicontinuity theorem (arXiv:2612.40920v1):
    if `X` is a complete metric space, `S` is an admissible discrete radius set, and every
    admissible sphere is compact, then `FormalBall X S` is a quasicontinuous dcpo. -/
def ZhaoXuQuasicontinuousHypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (S : Set ℝ),
    IsAdmissibleRadiusSet S → AdmissibleSpheresCompact X S →
    IsQuasicontinuousDcpo (FormalBall X S)

/-- Explicit hypothesis for Zhao–Xu's Scott-topology consequence (arXiv:2612.40920v1):
    under the same hypotheses, `FormalBall X S` equipped with Mathlib's Scott topology
    `Topology.WithScott` is locally compact. -/
def ZhaoXuScottLocallyCompactHypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (S : Set ℝ),
    IsAdmissibleRadiusSet S → AdmissibleSpheresCompact X S →
    LocallyCompactSpace (Topology.WithScott (FormalBall X S))

/-- `chowRadii n` is an admissible discrete radius set. -/
theorem chowRadii_isAdmissible (n : ℕ) : IsAdmissibleRadiusSet (chowRadii n) := by
  refine ⟨zero_mem_chowRadii n, chowRadii_nonneg n, fun r hr hr0 => ?_⟩
  -- chowRadii n is finite, so every point is isolated
  have hfin : (chowRadii n).Finite :=
    (Set.finite_singleton 0).union (Set.finite_range _)
  let F : Finset ℝ := hfin.toFinset.erase r
  by_cases hF : F.Nonempty
  · let ε := (F.image (fun s => |s - r|)).min' (hF.image _)
    have hε_pos : 0 < ε := by
      have hmem := Finset.min'_mem (F.image (fun s => |s - r|)) (hF.image _)
      obtain ⟨s, hsF, hs_eq⟩ := Finset.mem_image.mp hmem
      have hsne : s ≠ r := (Finset.mem_erase.mp hsF).1
      dsimp [ε]; rw [← hs_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr hsne)
    refine ⟨ε, hε_pos, fun s hs hsne => ?_⟩
    have hsF : s ∈ F := Finset.mem_erase.mpr ⟨hsne, hfin.mem_toFinset.mpr hs⟩
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s, hsF, rfl⟩)
  · refine ⟨1, one_pos, fun s hs hsne => ?_⟩
    exfalso
    exact hF ⟨s, Finset.mem_erase.mpr ⟨hsne, hfin.mem_toFinset.mpr hs⟩⟩

/-- Every admissible sphere in `ChowSpace n` is finite, hence compact. -/
theorem chowSpace_spheres_compact (n : ℕ) :
    AdmissibleSpheresCompact (ChowSpace n) (chowRadii n) :=
  fun _ _ _ _ => Set.toFinite _ |>.isCompact

/-- **Bridge Theorem 1**: Under `ZhaoXuDcpoHypothesis`, `B_{S_n}(ChowSpace n)` is a dcpo. -/
theorem chowFormalBall_isDcpo (hZX : ZhaoXuDcpoHypothesis) (n : ℕ) :
    IsDcpo (FormalBall (ChowSpace n) (chowRadii n)) :=
  hZX (ChowSpace n) (chowRadii n) (chowRadii_isAdmissible n)

/-- **Bridge Theorem 2**: Under `ZhaoXuQuasicontinuousHypothesis`, `B_{S_n}(ChowSpace n)`
    is a quasicontinuous dcpo. -/
theorem chowFormalBall_isQuasicontinuous (hZX : ZhaoXuQuasicontinuousHypothesis) (n : ℕ) :
    IsQuasicontinuousDcpo (FormalBall (ChowSpace n) (chowRadii n)) :=
  hZX (ChowSpace n) (chowRadii n) (chowRadii_isAdmissible n) (chowSpace_spheres_compact n)

/-- **Bridge Theorem 3**: Under `ZhaoXuScottLocallyCompactHypothesis`, `B_{S_n}(ChowSpace n)`
    with Mathlib's Scott topology `Topology.WithScott` is locally compact. -/
theorem chowFormalBall_scott_locallyCompact (hZX : ZhaoXuScottLocallyCompactHypothesis) (n : ℕ) :
    LocallyCompactSpace (Topology.WithScott (FormalBall (ChowSpace n) (chowRadii n))) :=
  hZX (ChowSpace n) (chowRadii n) (chowRadii_isAdmissible n) (chowSpace_spheres_compact n)

/-- **Bridge Theorem 4 (Direct unconditional finite-n verification)**: For every `n`,
    `B_{S_n}(ChowSpace n)` is in fact unconditionally a dcpo (and every element is compact),
    because `ChowSpace n` and `chowRadii n` are finite. -/
theorem chowFormalBall_isDcpo_direct (n : ℕ) :
    IsDcpo (FormalBall (ChowSpace n) (chowRadii n)) := by
  classical
  intro D hDne hDdir
  have hfinR : (chowRadii n).Finite :=
    (Set.finite_singleton 0).union (Set.finite_range _)
  have : Finite (chowRadii n) := hfinR.to_subtype
  have : Finite (FormalBall (ChowSpace n) (chowRadii n)) :=
    Finite.of_injective (fun b => (b.center, b.radius)) (fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; congr; exact h.1; exact h.2)
  -- Every nonempty finite directed set has a maximum element
  let F : Finset (FormalBall (ChowSpace n) (chowRadii n)) := D.toFinite.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hDne
    exact ⟨x, Set.Finite.mem_toFinset _ |>.mpr hx⟩
  -- Inductively find an upper bound in D for any finset G ⊆ D
  have hbound : ∀ G : Finset (FormalBall (ChowSpace n) (chowRadii n)),
      (∀ x ∈ G, x ∈ D) → ∃ m ∈ D, ∀ x ∈ G, x ≤ m := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _; obtain ⟨x, hx⟩ := hDne; exact ⟨x, hx, fun _ h => by simp at h⟩
    | @insert a s ha ih =>
      intro hG
      obtain ⟨m, hmD, hms⟩ := ih (fun x hx => hG x (Finset.mem_insert_of_mem hx))
      obtain ⟨u, huD, hau, hmu⟩ := hDdir a (hG a (Finset.mem_insert_self a s)) m hmD
      exact ⟨u, huD, fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hau
        · exact (hms x hxs).trans hmu⟩
  obtain ⟨m, hmD, hm_ub⟩ := hbound F (fun x hx => (Set.Finite.mem_toFinset _).mp hx)
  refine ⟨m, ⟨fun x hx => hm_ub x ((Set.Finite.mem_toFinset _).mpr hx),
    fun u hu => hu hmD⟩⟩

/-! ## 4. The approximation profile and a joint open question -/

/-- The degree-`d` Chow vector of `f`: its Chow coefficients on subsets of size at most `d`. -/
def chowVector {n : ℕ} (d : ℕ) (f : BoolFun n) : {S : Finset (Fin n) // S.card ≤ d} → ℤ :=
  fun S => chowCoeff f S.1

/-- The approximation profile `N_d(f)`: the number of distinct degree-`(d+1)` Chow vectors
    among the functions `g ∈ [f]_d`. -/
def approximationProfile {n : ℕ} (d : ℕ) (f : BoolFun n) : ℕ :=
  ((chowClass d f).image (chowVector (d + 1))).card

/-- The endpoint of the approximation profile: the least level from which `N_k(f) = 1`
    at every subsequent level `k`. -/
noncomputable def profileEndpoint {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {d : ℕ | ∀ k : ℕ, d ≤ k → approximationProfile k f = 1}

lemma chowVector_eq_iff {n d : ℕ} {f g : BoolFun n} :
    chowVector d f = chowVector d g ↔ SameChowUpTo d f g := by
  constructor
  · intro h S hS
    exact congrFun h ⟨S, hS⟩
  · intro h
    funext S
    exact h S.1 S.2

/-- Closed balls are Chow classes at every natural-number level, including levels beyond `n`. -/
lemma chowDist_le_iff_mem_chowClass {n : ℕ} (f g : BoolFun n) (d : ℕ) :
    chowDist f g ≤ (2 : ℝ) ^ (-(d : ℤ)) ↔ g ∈ chowClass d f := by
  by_cases hd : d ≤ n
  · exact Set.ext_iff.mp (closedBall_eq_chowClass f hd) g
  · have hnd : n ≤ d := by omega
    constructor
    · intro h
      by_cases hfg : f = g
      · subst hfg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
      · have hne : chowAgree f g ≠ (n : ℤ) := fun he => hfg ((chowAgree_eq_n_iff f g).mp he)
        have hle := chowAgree_le_n f g
        unfold chowDist at h
        simp only [hfg, ↓reduceIte] at h
        rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at h
        omega
    · intro hg
      have hs : SameChowUpTo d f g := (Finset.mem_filter.mp hg).2
      have hgf : g = f := isDeterminedAt_mono hnd (isDeterminedAt_n f) g hs
      subst hgf
      rw [chowDist_self]
      positivity

lemma mem_chowSpace_closedBall {n : ℕ} (f : BoolFun n) (x : ChowSpace n) (d : ℕ) :
    x ∈ Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))) ↔
      x.val ∈ chowClass d f := by
  rw [Metric.mem_closedBall]
  change chowDist x.val f ≤ _ ↔ _
  rw [chowDist_symm]
  exact chowDist_le_iff_mem_chowClass f x.val d

/-- **The approximation profile as a covering number.** `N_d(f)` is the least number of
    closed balls of radius `2^(-(d+1))` needed to cover the closed ball of radius `2^(-d)`
    around `f`. A minimum cover exists with its centers in that ball, and no cover, even with
    arbitrary centers, uses fewer balls. -/
theorem approximationProfile_covering {n : ℕ} (d : ℕ) (f : BoolFun n) :
    (∃ C : Finset (ChowSpace n),
      C.card = approximationProfile d f ∧
      (∀ c ∈ C, c ∈ Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ)))) ∧
      Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))) ⊆
        ⋃ c ∈ C, Metric.closedBall c ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) ∧
    (∀ C : Finset (ChowSpace n),
      Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))) ⊆
        ⋃ c ∈ C, Metric.closedBall c ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) →
      approximationProfile d f ≤ C.card) := by
  classical
  let V := (chowClass d f).image (chowVector (d + 1))
  let pick : ({S : Finset (Fin n) // S.card ≤ d + 1} → ℤ) → BoolFun n := fun v =>
    if h : ∃ g : BoolFun n, g ∈ chowClass d f ∧ chowVector (d + 1) g = v
    then Classical.choose h else f
  have hpick : ∀ v ∈ V, pick v ∈ chowClass d f ∧ chowVector (d + 1) (pick v) = v := by
    intro v hv
    have h : ∃ g : BoolFun n, g ∈ chowClass d f ∧ chowVector (d + 1) g = v :=
      Finset.mem_image.mp hv
    simp only [pick, h, ↓reduceDIte]
    exact Classical.choose_spec h
  constructor
  · refine ⟨V.image (fun v => (⟨pick v⟩ : ChowSpace n)), ?_, ?_, ?_⟩
    · apply Finset.card_image_of_injOn
      intro v hv w hw heq
      have heq' : pick v = pick w := congrArg ChowSpace.val heq
      rw [← (hpick v hv).2, ← (hpick w hw).2, heq']
    · intro c hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      exact (mem_chowSpace_closedBall f _ d).mpr (hpick v hv).1
    · intro x hx
      have hx' : x.val ∈ chowClass d f := (mem_chowSpace_closedBall f x d).mp hx
      have hv : chowVector (d + 1) x.val ∈ V := Finset.mem_image.mpr ⟨x.val, hx', rfl⟩
      refine Set.mem_iUnion.mpr ⟨⟨pick (chowVector (d + 1) x.val)⟩, ?_⟩
      refine Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨_, hv, rfl⟩, ?_⟩
      rw [mem_chowSpace_closedBall]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact chowVector_eq_iff.mp (hpick _ hv).2
  · intro C hC
    have hsub : V ⊆ C.image (fun c : ChowSpace n => chowVector (d + 1) c.val) := by
      intro v hv
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
      have hx : (⟨g⟩ : ChowSpace n) ∈
          Metric.closedBall (⟨f⟩ : ChowSpace n) ((2 : ℝ) ^ (-(d : ℤ))) :=
        (mem_chowSpace_closedBall f _ d).mpr hg
      have := hC hx
      simp only [Set.mem_iUnion, exists_prop] at this
      obtain ⟨c, hc, hgc⟩ := this
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      have hc' : g ∈ chowClass (d + 1) c.val := by
        cases c
        exact (mem_chowSpace_closedBall _ _ _).mp hgc
      exact chowVector_eq_iff.mpr (Finset.mem_filter.mp hc').2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- `[f]_d = {f}` exactly when `d ≥ D_B(f)`, and from that level onward the approximation
    profile equals one. -/
theorem approximationProfile_endpoint {n : ℕ} (f : BoolFun n) (d : ℕ) :
    (chowClass d f = {f} ↔ detDeg f ≤ d) ∧
    (detDeg f ≤ d → approximationProfile d f = 1) := by
  have h : chowClass d f = {f} ↔ detDeg f ≤ d := by
    rw [detDeg_le_iff]
    constructor
    · intro he g hg
      have hm : g ∈ chowClass d f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
      rw [he] at hm
      exact Finset.mem_singleton.mp hm
    · intro hdet
      ext g
      simp only [chowClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact hdet g
      · rintro rfl
        intro S _
        rfl
  refine ⟨h, ?_⟩
  intro hd
  unfold approximationProfile
  rw [h.mpr hd]
  simp

/-- The approximation profile remains equal to one from level `d` onward if and only if
    `d ≥ D_B(f)`. -/
theorem profile_eventually_one_iff {n : ℕ} (f : BoolFun n) (d : ℕ) :
    (∀ k : ℕ, d ≤ k → approximationProfile k f = 1) ↔ detDeg f ≤ d := by
  constructor
  · intro h
    apply (approximationProfile_endpoint f d).1.mp
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      have hstep : ∀ j : ℕ, g ∈ chowClass (d + j) f := by
        intro j
        induction j with
        | zero => simpa using hg
        | succ j ih =>
          have hone := h (d + j) (by omega)
          have hf : f ∈ chowClass (d + j) f :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
          unfold approximationProfile at hone
          have heq := Finset.card_le_one.mp (le_of_eq hone)
            (chowVector (d + j + 1) f) (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
            (chowVector (d + j + 1) g) (Finset.mem_image.mpr ⟨g, ih, rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, chowVector_eq_iff.mp heq⟩
      have hn := hstep n
      have hs : SameChowUpTo (d + n) f g := (Finset.mem_filter.mp hn).2
      exact isDeterminedAt_mono (by omega : n ≤ d + n) (isDeterminedAt_n f) g hs
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  · intro hd k hk
    exact (approximationProfile_endpoint f k).2 (hd.trans hk)

/-- The endpoint of the approximation profile is Anthony's Fourier determination degree. -/
theorem profileEndpoint_eq_detDeg {n : ℕ} (f : BoolFun n) :
    profileEndpoint f = detDeg f := by
  unfold profileEndpoint
  have hs : {d : ℕ | ∀ k : ℕ, d ≤ k → approximationProfile k f = 1} =
      {d : ℕ | detDeg f ≤ d} := by
    ext d
    exact profile_eventually_one_iff f d
  rw [hs]
  apply le_antisymm
  · exact Nat.sInf_le (show detDeg f ≤ detDeg f from le_rfl)
  · exact Nat.sInf_mem (s := {d : ℕ | detDeg f ≤ d}) ⟨detDeg f, show detDeg f ≤ detDeg f from le_rfl⟩

/-- **Theorem 1 as the endpoint of the approximation profile.** For a uniformly random
    Boolean function, the level from which the approximation profile becomes constantly one
    is `n/2 - (1/2 + o(1)) √(n ln n)`. -/
theorem thm_A_approximationProfile (hRM : ReverseMinkowskiHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (profileEndpoint f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  simpa only [profileEndpoint_eq_detDeg] using thm_A hRM hε

/-- The uniform probability of an event for a Boolean function on `n` variables. -/
noncomputable def uniformBoolProb (n : ℕ) (P : BoolFun n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card (BoolFun n) : ℝ)

/-- **Open question.** Let `f` be a uniformly random Boolean function on `n` variables and
consider the logarithmic approximation profile `log₂ N_d(f)` across levels `0 ≤ d ≤ n`.
This proposition combines three questions:

1. **Asymptotics.** For every sequence of levels, is there a deterministic sequence that
   describes the typical logarithmic profile, on the scale `C(n, d+1) (n+1)` suggested by
   Anthony's counting of Chow vectors?
2. **Concentration.** Does the logarithmic profile concentrate about its expectation on
   that scale?
3. **Fourier dimension.** Along levels with `d(n)/n → α < 1`, does the normalization
   `log₂ N_d(f) / C(n, d+1)`, or that quantity divided by `n+1`, converge in probability
   to a constant depending only on `α`? Such a constant would be a Fourier dimension,
   analogous to the Banach dimension recovered by Zhao and Xu from the growth of
   approximation numbers.

This is a recorded open question; it is not assumed by any theorem in this development. -/
def ApproximationProfileQuestion : Prop :=
  (∀ d : ℕ → ℕ, (∀ n : ℕ, d n ≤ n) →
    ∃ L : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
        |Real.logb 2 (approximationProfile (d n) f : ℝ) - L n| ≤
          ε * ((Nat.choose n (d n + 1) : ℝ) * ((n : ℝ) + 1))))
        atTop (nhds 1)) ∧
  (∀ d : ℕ → ℕ, (∀ n : ℕ, d n ≤ n) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
        |Real.logb 2 (approximationProfile (d n) f : ℝ) -
          (∑ h : BoolFun n, Real.logb 2 (approximationProfile (d n) h : ℝ)) /
            (Fintype.card (BoolFun n) : ℝ)| ≤
          ε * ((Nat.choose n (d n + 1) : ℝ) * ((n : ℝ) + 1))))
        atTop (nhds 1)) ∧
  (∀ α : ℝ, 0 ≤ α → α < 1 →
    ∃ κ : ℝ, ∀ d : ℕ → ℕ, (∀ n : ℕ, d n < n) →
      Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds α) →
      ((∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
          |Real.logb 2 (approximationProfile (d n) f : ℝ) /
              (Nat.choose n (d n + 1) : ℝ) - κ| < ε)) atTop (nhds 1)) ∨
       (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => uniformBoolProb n (fun f =>
          |Real.logb 2 (approximationProfile (d n) f : ℝ) /
              ((Nat.choose n (d n + 1) : ℝ) * ((n : ℝ) + 1)) - κ| < ε)) atTop (nhds 1))))

end Anthony2026
