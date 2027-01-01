import Anthony2026.ReedMullerWeights

/-!
# Reduction of Anthony's Lemma 3 to Bourgain–Kalai (1997) Theorem 1 at Bounded Variance

This file formalizes the entire proof of Lemma 3 in Martin Anthony,
*Almost every Boolean function has central threshold degree* (arXiv:2610.15057v2, Section 3),
reducing `Lemma3BourgainKalaiHypothesis` — and hence `ThresholdDegreeUpperHalfCeilHypothesis`
and two-sided Corollary 1.1 — to Bourgain and Kalai (1997), Theorem 1 (equations (0.13)–(0.14))
at bounded variance (`u ∈ [1/4, 3/4]`, `μ_u(A) ∈ [1/4, 3/4]`).

## Main steps proved unconditionally

1. **Product measure and Bourgain–Kalai parameters**: `finErasureProb`, `orbitCard`,
   `phiParam`, `a1Param`, and `BourgainKalaiBoundedVarianceHypothesis`.
2. **`GL(n, 𝔽₂)` symmetry of Reed–Muller EXIT events**: `glPerm`, `gl_mem_rmCode`,
   `gl_preserves_rmExitEvent`, and transitivity on `NonzeroCube n`.
3. **Subspace-graph counting and `GL(n, 𝔽₂)` orbit bound**:
   `|Orb_{GL(n, 𝔽₂)}(T)| ≥ 2^{ℓ(n-ℓ)} ≥ (|T| + 1)^{n/2}` for all `|T| ≤ n/2`.
4. **Wreath-product `H = GL(n, 𝔽₂) ≀ S_r` on `Fin r × NonzeroCube n`**:
   transitivity, invariance of `orEvent` and `andEvent`, independent-copy product formulas
   `1 - (1 - h(u))^r` and `h(u)^r`, and the uniform orbit bound `a1Param H ≥ (n/4) ln n`.
5. **Independent-copy variance amplification** (`lemma3_of_bourgainKalai`):
   transfers the bounded-variance Bourgain–Kalai derivative estimate to arbitrary `h(t₀) ∈ [0, 1]`,
   yielding `upperHalfCeil_of_bourgainKalai` and `cor_gap_of_bourgainKalai`.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Anthony2026

/-! ## Section 1: Finite-set `p`-biased measure and Bourgain–Kalai (1997) Theorem 1 -/

/-- The `t`-biased product measure of an event `P` on subsets of a finite set `Λ`. -/
noncomputable def finErasureProb (Λ : Type) [Fintype Λ] (P : Finset Λ → Prop) (t : ℝ) : ℝ :=
  letI := Classical.decPred P
  ∑ U ∈ Finset.univ.filter P, t ^ U.card * (1 - t) ^ (Fintype.card Λ - U.card)

lemma differentiable_finErasureProb (Λ : Type) [Fintype Λ] (P : Finset Λ → Prop) :
    Differentiable ℝ (finErasureProb Λ P) := by
  unfold finErasureProb
  fun_prop

/-- Orbit `Orb_Γ(T) = { g(T) : g ∈ Γ }` of a subset `T ⊆ Λ` under `Γ ≤ Perm Λ`. -/
noncomputable def orbitFinset {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T : Finset Λ) : Finset (Finset Λ) :=
  letI := Classical.decPred (fun U : Finset Λ => ∃ g ∈ Γ, U = T.image g)
  Finset.univ.filter (fun U : Finset Λ => ∃ g ∈ Γ, U = T.image g)

lemma mem_orbitFinset {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T U : Finset Λ) :
    U ∈ orbitFinset Γ T ↔ ∃ g ∈ Γ, U = T.image g := by
  classical
  unfold orbitFinset
  simp

/-- Orbit size `|Orb_Γ(T)|` of a subset `T ⊆ Λ` under a permutation group `Γ ≤ Perm Λ`. -/
noncomputable def orbitCard {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T : Finset Λ) : ℕ :=
  (orbitFinset Γ T).card

lemma orbitCard_pos {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (T : Finset Λ) :
    0 < orbitCard Γ T := by
  unfold orbitCard
  refine Finset.card_pos.mpr ⟨T.image (1 : Equiv.Perm Λ), ?_⟩
  rw [mem_orbitFinset]
  exact ⟨1, Γ.one_mem, rfl⟩

/-- Bourgain–Kalai parameter `φ_Γ(s) = min_{|T| = s} ln |Orb_Γ(T)|`. -/
noncomputable def phiParam {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) (s : ℕ) : ℝ :=
  sInf { x : ℝ | ∃ T : Finset Λ, T.card = s ∧ x = Real.log (orbitCard Γ T : ℝ) }

/-- Bourgain–Kalai parameter `a₁(Γ) = sup { φ_Γ(s) : 1 ≤ s ≤ |Λ|, φ_Γ(s) > s² }`
    (equations (0.11)–(0.12) of Bourgain & Kalai 1997, with `τ = 1`). -/
noncomputable def a1Param {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) : ℝ :=
  sSup { x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ s ≤ Fintype.card Λ ∧
    (s : ℝ) ^ 2 < phiParam Γ s ∧ x = phiParam Γ s }

lemma le_phiParam_of_forall {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) {s : ℕ} (hs : s ≤ Fintype.card Λ) {B : ℝ}
    (hB : ∀ T : Finset Λ, T.card = s → B ≤ Real.log (orbitCard Γ T : ℝ)) :
    B ≤ phiParam Γ s := by
  obtain ⟨T₀, _, hT₀⟩ := Finset.exists_subset_card_eq (by simpa using hs : s ≤ (Finset.univ : Finset Λ).card)
  refine le_csInf ⟨Real.log (orbitCard Γ T₀ : ℝ), T₀, hT₀, rfl⟩ ?_
  rintro x ⟨T, hT, rfl⟩
  exact hB T hT

lemma le_a1Param_of_orbit_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Subgroup (Equiv.Perm Λ)) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ Fintype.card Λ) {B : ℝ}
    (hB_gt : (s : ℝ) ^ 2 < B)
    (hB : ∀ T : Finset Λ, T.card = s → B ≤ Real.log (orbitCard Γ T : ℝ)) :
    B ≤ a1Param Γ := by
  have hphi : B ≤ phiParam Γ s := le_phiParam_of_forall Γ hs2 hB
  have hmem : phiParam Γ s ∈ { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card Λ ∧
      (r : ℝ) ^ 2 < phiParam Γ r ∧ x = phiParam Γ r } :=
    ⟨s, hs1, hs2, hB_gt.trans_le hphi, rfl⟩
  have hbdd : BddAbove { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card Λ ∧
      (r : ℝ) ^ 2 < phiParam Γ r ∧ x = phiParam Γ r } := by
    have hsub : { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card Λ ∧
        (r : ℝ) ^ 2 < phiParam Γ r ∧ x = phiParam Γ r } ⊆
        (fun r => phiParam Γ r) '' (Set.Icc 0 (Fintype.card Λ)) := by
      rintro x ⟨r, _, hr2, _, rfl⟩
      exact ⟨r, ⟨Nat.zero_le r, hr2⟩, rfl⟩
    exact ((Set.finite_Icc 0 (Fintype.card Λ)).image _).bddAbove.mono hsub
  exact hphi.trans (le_csSup hbdd hmem)

/-- Bourgain and Kalai (1997), Theorem 1 (equations (0.13)–(0.14)) specialized to the
    bounded-variance regime `u ∈ [1/4, 3/4]`, `μ_u(P) ∈ [1/4, 3/4]`, and `|Λ| ≥ M₀`.
    In this regime `ρ = μ_u(P)(1 - μ_u(P)) ≥ 3/16` and `ln(1/[u(1-u)]) ≤ ln(16/3)`,
    so both side conditions of Bourgain–Kalai (1997) hold for all sufficiently large `|Λ|`. -/
def BourgainKalaiBoundedVarianceHypothesis : Prop :=
  ∃ c_BK : ℝ, 0 < c_BK ∧
    ∃ M₀ : ℕ, ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ],
      M₀ ≤ Fintype.card Λ →
      ∀ (Γ : Subgroup (Equiv.Perm Λ)),
        (∀ x y : Λ, ∃ g ∈ Γ, g x = y) →
        ∀ (P : Finset Λ → Prop),
          (∀ U V : Finset Λ, U ⊆ V → P U → P V) →
          (∀ g ∈ Γ, ∀ U : Finset Λ, P (U.image g) ↔ P U) →
          ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
            finErasureProb Λ P u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
            c_BK * a1Param Γ * finErasureProb Λ P u * (1 - finErasureProb Λ P u) ≤
              deriv (finErasureProb Λ P) u

/-! ## Section 2: Nonzero cube coordinates and `rmExitEvent` -/

/-- The `2^n - 1` non-zero coordinates `Ω = 𝔽₂^n \ {0}`. -/
abbrev NonzeroCube (n : ℕ) := { x : Fin n → Bool // x ≠ fun _ => false }

lemma card_nonzeroCube (n : ℕ) : Fintype.card (NonzeroCube n) = 2 ^ n - 1 := by
  have h1 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have h2 : Fintype.card (NonzeroCube n) = Fintype.card (Fin n → Bool) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

/-- The monotone erasure event on `Ω = 𝔽₂^n \ {0}` that prevents recovery of coordinate `0`
    in `RM(n, k)`. -/
def rmExitEvent (n k : ℕ) (V : Finset (NonzeroCube n)) : Prop :=
  ∃ w ∈ rmCode n k, w (fun _ => false) = 1 ∧
    ∀ y : Fin n → Bool, w y ≠ 0 → y = (fun _ => false) ∨ ∃ z ∈ V, z.1 = y

lemma rmExitEvent_mono (n k : ℕ) :
    ∀ U V : Finset (NonzeroCube n), U ⊆ V → rmExitEvent n k U → rmExitEvent n k V := by
  rintro U V hUV ⟨w, hw, hw0, hsupp⟩
  refine ⟨w, hw, hw0, fun y hy => ?_⟩
  rcases hsupp y hy with rfl | ⟨z, hzU, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨z, hUV hzU, rfl⟩

/-- `rmExitFunc n k t` equals `finErasureProb (NonzeroCube n) (rmExitEvent n k) t`. -/
lemma rmExitFunc_eq_finErasureProb (n k : ℕ) (t : ℝ) :
    rmExitFunc n k t = finErasureProb (NonzeroCube n) (rmExitEvent n k) t := by
  classical
  unfold rmExitFunc
  rw [exitFunc_eq_sum_erase]
  unfold finErasureProb
  have hcard : Fintype.card (Fin n → Bool) - 1 = Fintype.card (NonzeroCube n) := by
    rw [card_nonzeroCube]; simp
  refine Finset.sum_bij (fun V _ => Finset.univ.filter (fun z : NonzeroCube n => z.1 ∈ V))
    ?_ ?_ ?_ ?_
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨w, hw, hw0, hsupp⟩ := hV.2
    refine ⟨w, hw, hw0, fun y hy => ?_⟩
    have hmem := hsupp y hy
    rw [Finset.mem_insert] at hmem
    rcases hmem with rfl | hyV
    · exact Or.inl rfl
    · have hne : y ≠ fun _ => false := (Finset.mem_erase.mp (hV.1 hyV)).1
      exact Or.inr ⟨⟨y, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyV⟩, rfl⟩
  · intro V₁ hV₁ V₂ hV₂ heq
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV₁ hV₂
    ext y
    by_cases hy0 : y = fun _ => false
    · subst hy0
      have h1 : (fun _ : Fin n => false) ∉ V₁ := fun h => (Finset.mem_erase.mp (hV₁.1 h)).1 rfl
      have h2 : (fun _ : Fin n => false) ∉ V₂ := fun h => (Finset.mem_erase.mp (hV₂.1 h)).1 rfl
      simp [h1, h2]
    · have := Finset.ext_iff.mp heq ⟨y, hy0⟩
      simpa using this
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    refine ⟨W.image Subtype.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩
      · obtain ⟨w, hw, hw0, hsupp⟩ := hW
        refine ⟨w, hw, hw0, fun y hy => ?_⟩
        rw [Finset.mem_insert]
        rcases hsupp y hy with rfl | ⟨z, hzW, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_image_of_mem _ hzW)
    · ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨z', hz', hval⟩; cases Subtype.ext hval; exact hz'
      · intro hz; exact ⟨z, hz, rfl⟩
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    have hcardV : (Finset.univ.filter (fun z : NonzeroCube n => z.1 ∈ V)).card = V.card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz; exact (Finset.mem_filter.mp hz).2
      · intro z₁ _ z₂ _ h; exact Subtype.ext h
      · intro y hy
        exact ⟨⟨y, (Finset.mem_erase.mp (hV.1 hy)).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [hcardV, hcard]

/-! ## Section 3: `GL(n, 𝔽₂)` symmetry of Reed–Muller codes and `rmExitEvent` -/

/-- Equivalence between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZ2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> decide
  right_inv a := by fin_cases a <;> rfl

/-- Equivalence between `Fin n → Bool` and `Fin n → ZMod 2` sending `(fun _ => false) ↦ 0`. -/
def cubeEquivZ2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight (fun _ => boolEquivZ2)

lemma cubeEquivZ2_false (n : ℕ) : cubeEquivZ2 n (fun _ => false) = 0 := by
  ext i; simp [cubeEquivZ2, boolEquivZ2]

lemma cubeEquivZ2_symm_zero (n : ℕ) : (cubeEquivZ2 n).symm 0 = (fun _ => false) := by
  rw [Equiv.symm_apply_eq, cubeEquivZ2_false]

/-- Pointwise product of `f ∈ rmCode n d₁` and `g ∈ rmCode n d₂` lies in `rmCode n (d₁ + d₂)`. -/
lemma mul_mem_rmCode {n d₁ d₂ : ℕ} {f g : (Fin n → Bool) → ZMod 2}
    (hf : f ∈ rmCode n d₁) (hg : g ∈ rmCode n d₂) :
    (fun x => f x * g x) ∈ rmCode n (d₁ + d₂) := by
  -- Bilinear induction on `hf` then `hg`
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨S₂, rfl⟩
      have hprod : (fun x => rmMonomial S₁.1 x * rmMonomial S₂.1 x) = rmMonomial (S₁.1 ∪ S₂.1) := by
        ext x
        unfold rmMonomial
        split_ifs with h1 h2 h12
        · exact mul_one 1
        · exfalso; apply h12; intro i hi; rw [Finset.mem_union] at hi; rcases hi with h | h; exact h1 i h; exact h2 i h
        · exfalso; apply h2; intro i hi; exact ‹∀ i ∈ S₁.1 ∪ S₂.1, x i = true› i (Finset.mem_union_right _ hi)
        · exact mul_zero 1
        · exfalso; apply h1; intro i hi; exact ‹∀ i ∈ S₁.1 ∪ S₂.1, x i = true› i (Finset.mem_union_left _ hi)
        · exact zero_mul _
        · exfalso; apply h1; intro i hi; exact ‹∀ i ∈ S₁.1 ∪ S₂.1, x i = true› i (Finset.mem_union_left _ hi)
        · exact zero_mul _
      rw [hprod]
      have hcard : (S₁.1 ∪ S₂.1).card ≤ d₁ + d₂ :=
        (Finset.card_union_le S₁.1 S₂.1).trans (Nat.add_le_add S₁.2 S₂.2)
      exact Submodule.subset_span ⟨⟨S₁.1 ∪ S₂.1, hcard⟩, rfl⟩
    · simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
    · intro g₁ g₂ _ _ hg₁ hg₂
      have heq : (fun x => rmMonomial S₁.1 x * (g₁ + g₂) x) =
          (fun x => rmMonomial S₁.1 x * g₁ x) + (fun x => rmMonomial S₁.1 x * g₂ x) := by
        ext x; simp [mul_add]
      rw [heq]; exact Submodule.add_mem _ hg₁ hg₂
    · intro a g₁ _ hg₁
      have heq : (fun x => rmMonomial S₁.1 x * (a • g₁) x) =
          a • (fun x => rmMonomial S₁.1 x * g₁ x) := by
        ext x; simp [smul_eq_mul, mul_left_comm]
      rw [heq]; exact Submodule.smul_mem _ a hg₁
  · simp only [Pi.zero_apply, zero_mul]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂
    have heq : (fun x => (f₁ + f₂) x * g x) =
        (fun x => f₁ x * g x) + (fun x => f₂ x * g x) := by
      ext x; simp [add_mul]
    rw [heq]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f₁ _ hf₁
    have heq : (fun x => (a • f₁) x * g x) = a • (fun x => f₁ x * g x) := by
      ext x; simp [smul_eq_mul, mul_assoc]
    rw [heq]; exact Submodule.smul_mem _ a hf₁

lemma rmCode_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : rmCode n d₁ ≤ rmCode n d₂ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨S, rfl⟩
  exact Submodule.subset_span ⟨⟨S.1, S.2.trans h⟩, rfl⟩

/-- Any `L ∈ GL(n, 𝔽₂)` preserves `rmCode n k` under precomposition. -/
lemma gl_comp_mem_rmCode {n k : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    {w : (Fin n → Bool) → ZMod 2} (hw : w ∈ rmCode n k) :
    (fun x => w ((cubeEquivZ2 n).symm (L (cubeEquivZ2 n x)))) ∈ rmCode n k := by
  -- First show every coordinate functional `x ↦ (L (cubeEquivZ2 n x)) i` lies in `rmCode n 1`.
  have hcoord : ∀ i : Fin n, (fun x : Fin n → Bool => (L (cubeEquivZ2 n x)) i) ∈ rmCode n 1 := by
    intro i
    have hlin : (fun x : Fin n → Bool => (L (cubeEquivZ2 n x)) i) =
        ∑ j : Fin n, (L (Pi.single j 1) i) • rmMonomial ({j} : Finset (Fin n)) := by
      ext x
      have hx : cubeEquivZ2 n x = ∑ j : Fin n, (cubeEquivZ2 n x j) • Pi.single j (1 : ZMod 2) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmon : rmMonomial ({j} : Finset (Fin n)) x = cubeEquivZ2 n x j := by
        unfold rmMonomial
        simp [cubeEquivZ2, boolEquivZ2]
      rw [hmon, mul_comm]
    rw [hlin]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨{j}, by simp⟩, rfl⟩
  -- Next show `x ↦ rmMonomial S (cubeEquivZ2.symm (L (cubeEquivZ2 x)))` lies in `rmCode n S.card`.
  have hmon_mem : ∀ S : Finset (Fin n),
      (fun x => rmMonomial S ((cubeEquivZ2 n).symm (L (cubeEquivZ2 n x)))) ∈ rmCode n S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      change (fun x => rmMonomial ∅ ((cubeEquivZ2 n).symm (L (cubeEquivZ2 n x)))) ∈ rmCode n 0
      have hconst : (fun x => rmMonomial ∅ ((cubeEquivZ2 n).symm (L (cubeEquivZ2 n x)))) = rmMonomial ∅ := by
        ext x; simp [rmMonomial]
      rw [hconst]
      exact Submodule.subset_span ⟨⟨∅, le_rfl⟩, rfl⟩
    | @insert i S hi ih =>
      have hprod : (fun x => rmMonomial (insert i S) ((cubeEquivZ2 n).symm (L (cubeEquivZ2 n x)))) =
          (fun x => (L (cubeEquivZ2 n x) i) * rmMonomial S ((cubeEquivZ2 n).symm (L (cubeEquivZ2 n x)))) := by
        ext x
        set y := (cubeEquivZ2 n).symm (L (cubeEquivZ2 n x))
        have hy : L (cubeEquivZ2 n x) i = if y i = true then (1 : ZMod 2) else 0 := by
          have : cubeEquivZ2 n y = L (cubeEquivZ2 n x) := (cubeEquivZ2 n).apply_symm_apply _
          rw [← this]; simp [cubeEquivZ2, boolEquivZ2]
        rw [hy]
        exact (mul_rmMonomial_eq_insert i S y).symm
      rw [hprod, Finset.card_insert_of_notMem hi, add_comm]
      exact mul_mem_rmCode (hcoord i) ih
  -- Finish by span induction on `hw`.
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨S, rfl⟩
    exact rmCode_mono S.2 (hmon_mem S.1)
  · exact Submodule.zero_mem _
  · intro f g _ _ hf hg; exact Submodule.add_mem _ hf hg
  · intro a f _ hf; exact Submodule.smul_mem _ a hf

/-- The permutation of `NonzeroCube n` induced by `L ∈ GL(n, 𝔽₂)`. -/
def glPerm {n : ℕ} (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Equiv.Perm (NonzeroCube n) where
  toFun z := ⟨(cubeEquivZ2 n).symm (L (cubeEquivZ2 n z.1)), by
    intro h
    have h1 : L (cubeEquivZ2 n z.1) = 0 := by
      have := congrArg (cubeEquivZ2 n) h
      simpa [cubeEquivZ2_false] using this
    have h2 : cubeEquivZ2 n z.1 = 0 := L.injective (h1.trans (map_zero L).symm)
    exact z.2 ((cubeEquivZ2 n).injective (h2.trans (cubeEquivZ2_false n).symm))⟩
  invFun z := ⟨(cubeEquivZ2 n).symm (L.symm (cubeEquivZ2 n z.1)), by
    intro h
    have h1 : L.symm (cubeEquivZ2 n z.1) = 0 := by
      have := congrArg (cubeEquivZ2 n) h
      simpa [cubeEquivZ2_false] using this
    have h2 : cubeEquivZ2 n z.1 = 0 := L.symm.injective (h1.trans (map_zero L.symm).symm)
    exact z.2 ((cubeEquivZ2 n).injective (h2.trans (cubeEquivZ2_false n).symm))⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp

/-- `GL(n, 𝔽₂)` as a subgroup of `Equiv.Perm (NonzeroCube n)`. -/
def glGroup (n : ℕ) : Subgroup (Equiv.Perm (NonzeroCube n)) where
  carrier := { g | ∃ L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), g = glPerm L }
  one_mem' := ⟨LinearEquiv.refl _ _, by ext z; simp [glPerm]⟩
  mul_mem' := by
    rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
    exact ⟨L₂.trans L₁, by ext z; simp [glPerm]⟩
  inv_mem' := by
    rintro _ ⟨L, rfl⟩
    exact ⟨L.symm, by ext z; simp [glPerm]⟩

lemma glPerm_preserves_rmExitEvent {n k : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (V : Finset (NonzeroCube n)) :
    rmExitEvent n k (V.image (glPerm L)) ↔ rmExitEvent n k V := by
  have hdir : ∀ (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (W : Finset (NonzeroCube n)),
      rmExitEvent n k W → rmExitEvent n k (W.image (glPerm M)) := by
    intro M W ⟨w, hw, hw0, hsupp⟩
    refine ⟨fun x => w ((cubeEquivZ2 n).symm (M.symm (cubeEquivZ2 n x))),
      gl_comp_mem_rmCode M.symm hw, ?_, ?_⟩
    · simp [cubeEquivZ2_false, cubeEquivZ2_symm_zero, hw0]
    · intro y hy
      rcases hsupp _ hy with h0 | ⟨z, hzW, hz_eq⟩
      · left
        have h1 : M.symm (cubeEquivZ2 n y) = 0 := by
          have := congrArg (cubeEquivZ2 n) h0
          simpa [cubeEquivZ2_false] using this
        have h2 : cubeEquivZ2 n y = 0 := M.symm.injective (h1.trans (map_zero M.symm).symm)
        exact (cubeEquivZ2 n).injective (h2.trans (cubeEquivZ2_false n).symm)
      · right
        refine ⟨glPerm M z, Finset.mem_image_of_mem _ hzW, ?_⟩
        simp only [glPerm, Equiv.coe_fn_mk]
        rw [hz_eq]
        simp
  constructor
  · intro h
    have h2 := hdir L.symm (V.image (glPerm L)) h
    have himg : (V.image (glPerm L)).image (glPerm L.symm) = V := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z', hz', rfl⟩, hzz⟩
        have : z' = z := Subtype.ext (by simpa [glPerm] using congrArg Subtype.val hzz)
        exact this ▸ hz'
      · intro hz
        exact ⟨glPerm L z, ⟨z, hz, rfl⟩, by ext; simp [glPerm]⟩
    rwa [himg] at h2
  · exact hdir L V

/-! ## Section 4: Transitivity of `GL(n, 𝔽₂)` on subspaces and orbit lower bound -/

/-- `GL(n, 𝔽₂)` acts transitively on subspaces of a given dimension `ℓ`. -/
lemma gl_transitive_on_subspaces {n : ℕ}
    (W₁ W₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂) :
    ∃ L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), W₁.map L.toLinearMap = W₂ := by
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨U₂, hU₂⟩ := Submodule.exists_isCompl W₂
  have hdimU : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) U₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hU₂
    omega
  let eW : W₁ ≃ₗ[ZMod 2] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hdim
  let eU : U₁ ≃ₗ[ZMod 2] U₂ := LinearEquiv.ofFinrankEq U₁ U₂ hdimU
  let d₁ : (W₁ × U₁) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := Submodule.prodEquivOfIsCompl W₁ U₁ hU₁
  let d₂ : (W₂ × U₂) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := Submodule.prodEquivOfIsCompl W₂ U₂ hU₂
  let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    d₁.symm.trans ((eW.prodCongr eU).trans d₂)
  refine ⟨L, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, hxW₁, rfl⟩
    have hd₁ : d₁.symm x = (⟨x, hxW₁⟩, 0) := by
      apply d₁.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (add_zero x).symm
    have hL : L x = (eW ⟨x, hxW₁⟩).1 := by
      change d₂ ((eW.prodCongr eU) (d₁.symm x)) = (eW ⟨x, hxW₁⟩).1
      rw [hd₁]
      change (eW ⟨x, hxW₁⟩).1 + (eU 0).1 = (eW ⟨x, hxW₁⟩).1
      simp
    rw [hL]
    exact (eW ⟨x, hxW₁⟩).2
  · intro hyW₂
    let x : W₁ := eW.symm ⟨y, hyW₂⟩
    refine ⟨x.1, x.2, ?_⟩
    have hd₁ : d₁.symm x.1 = (x, 0) := by
      apply d₁.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (add_zero x.1).symm
    change d₂ ((eW.prodCongr eU) (d₁.symm x.1)) = y
    rw [hd₁]
    change (eW x).1 + (eU 0).1 = y
    simp [x]

/-- `GL(n, 𝔽₂)` acts transitively on `NonzeroCube n`. -/
lemma glGroup_transitive (n : ℕ) (x y : NonzeroCube n) :
    ∃ g ∈ glGroup n, g x = y := by
  have hx0 : cubeEquivZ2 n x.1 ≠ 0 := fun h =>
    x.2 ((cubeEquivZ2 n).injective (h.trans (cubeEquivZ2_false n).symm))
  have hy0 : cubeEquivZ2 n y.1 ≠ 0 := fun h =>
    y.2 ((cubeEquivZ2 n).injective (h.trans (cubeEquivZ2_false n).symm))
  let W₁ := Submodule.span (ZMod 2) ({cubeEquivZ2 n x.1} : Set (Fin n → ZMod 2))
  let W₂ := Submodule.span (ZMod 2) ({cubeEquivZ2 n y.1} : Set (Fin n → ZMod 2))
  have hdim1 : Module.finrank (ZMod 2) W₁ = 1 := finrank_span_singleton hx0
  have hdim2 : Module.finrank (ZMod 2) W₂ = 1 := finrank_span_singleton hy0
  obtain ⟨L, hL⟩ := gl_transitive_on_subspaces W₁ W₂ (hdim1.trans hdim2.symm)
  have hLx_mem : L (cubeEquivZ2 n x.1) ∈ W₂ := by
    rw [← hL]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton _))
  rw [Submodule.mem_span_singleton] at hLx_mem
  obtain ⟨a, ha⟩ := hLx_mem
  have ha1 : a = 1 := by
    fin_cases a
    · exfalso
      change (0 : ZMod 2) • cubeEquivZ2 n y.1 = L (cubeEquivZ2 n x.1) at ha
      simp only [zero_smul] at ha
      have h0 : L (cubeEquivZ2 n x.1) = L 0 := by rw [← ha, map_zero]
      exact hx0 (L.injective h0)
    · rfl
  subst ha1
  rw [one_smul] at ha
  refine ⟨glPerm L, ⟨L, rfl⟩, ?_⟩
  ext
  simp [glPerm, ← ha]

/-- For `ℓ ≤ n`, there are at least `2^{ℓ(n-ℓ)}` distinct `ℓ`-dimensional subspaces of `𝔽₂^n`,
    realized as graphs of linear maps `(Fin ℓ → ZMod 2) →ₗ (Fin (n - ℓ) → ZMod 2)`. -/
lemma exists_many_subspaces_of_finrank {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∃ S : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)),
      S.card = 2 ^ (ℓ * (n - ℓ)) ∧
      ∀ W ∈ S, Module.finrank (ZMod 2) W = ℓ := by
  classical
  -- Equivalence `e : Fin n ≃ Fin ℓ ⊕ Fin (n - ℓ)`
  let e : Fin n ≃ Fin ℓ ⊕ Fin (n - ℓ) :=
    (finCongr (Nat.add_sub_cancel' hℓ).symm).trans finSumFinEquiv.symm
  -- Graph map for a linear map `A : (Fin ℓ → ZMod 2) →ₗ (Fin (n - ℓ) → ZMod 2)`
  let graphMap (A : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2)) :
      (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun v i => match e i with
        | Sum.inl j => v j
        | Sum.inr k => A v k
      map_add' := fun v w => by ext i; dsimp; cases e i <;> simp
      map_smul' := fun c v => by ext i; dsimp; cases e i <;> simp }
  have hgraph_inj : ∀ A, Function.Injective (graphMap A) := by
    intro A v w hvw
    ext j
    have := congrFun hvw (e.symm (Sum.inl j))
    simpa [graphMap] using this
  let equivM := LinearMap.toMatrix' (R := ZMod 2) (m := Fin (n - ℓ)) (n := Fin ℓ)
  let _instFintype : Fintype ((Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2)) :=
    Fintype.ofEquiv (Matrix (Fin (n - ℓ)) (Fin ℓ) (ZMod 2)) equivM.symm.toEquiv
  have hrange_inj : Function.Injective (fun A => LinearMap.range (graphMap A)) := by
    intro A₁ A₂ hEq
    change LinearMap.range (graphMap A₁) = LinearMap.range (graphMap A₂) at hEq
    apply LinearMap.ext; intro v; funext k
    have hmem : graphMap A₁ v ∈ LinearMap.range (graphMap A₂) := by
      rw [← hEq]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hvw : w = v := by
      ext j
      have := congrFun hw (e.symm (Sum.inl j))
      simpa [graphMap] using this
    subst hvw
    have := congrFun hw (e.symm (Sum.inr k))
    simpa [graphMap] using this.symm
  refine ⟨Finset.univ.image (fun A => LinearMap.range (graphMap A)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hrange_inj, Finset.card_univ]
    rw [Fintype.card_congr equivM.toEquiv]
    change Fintype.card (Fin (n - ℓ) → Fin ℓ → ZMod 2) = 2 ^ (ℓ * (n - ℓ))
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  · intro W hW
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hW
    rw [LinearMap.finrank_range_of_inj (hgraph_inj A), Module.finrank_pi]
    simp

/-- Anthony's `GL(n, 𝔽₂)` orbit bound: for any `T ⊆ NonzeroCube n` with `|T| ≤ n/2`,
    `((|T| : ℝ) + 1) ^ ((n : ℝ) / 2) ≤ (orbitCard (glGroup n) T : ℝ)`. -/
lemma glGroup_orbitCard_ge {n : ℕ} (T : Finset (NonzeroCube n)) (hs : T.card ≤ n / 2) :
    ((T.card : ℝ) + 1) ^ ((n : ℝ) / 2) ≤ (orbitCard (glGroup n) T : ℝ) := by
  classical
  by_cases hT0 : T.card = 0
  · rw [hT0]; simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    exact_mod_cast orbitCard_pos (glGroup n) T
  · set s := T.card
    set W := Submodule.span (ZMod 2) (T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1) : Set (Fin n → ZMod 2))
    set ℓ := Module.finrank (ZMod 2) W
    -- `ℓ ≤ s`
    have hℓ_le_s : ℓ ≤ s := by
      calc ℓ = Module.finrank (ZMod 2) W := rfl
        _ ≤ (T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1)).card := by
            simpa [W] using finrank_span_le_card (R := ZMod 2)
              (s := (T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1) : Set (Fin n → ZMod 2)))
        _ ≤ T.card := Finset.card_image_le
    -- `s + 1 ≤ 2 ^ ℓ`
    have hs1_le_pow : s + 1 ≤ 2 ^ ℓ := by
      have hcardW : Fintype.card W = 2 ^ ℓ := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W)]
        simp [ℓ]
      -- `insert 0 (T.image cubeEquivZ2)` injects into `W`
      have h0_notin : (0 : Fin n → ZMod 2) ∉ T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1) := by
        intro h
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h
        exact z.2 ((cubeEquivZ2 n).injective (hz.trans (cubeEquivZ2_false n).symm))
      have hinj_T : Function.Injective (fun z : NonzeroCube n => cubeEquivZ2 n z.1) :=
        fun z₁ z₂ h => Subtype.ext ((cubeEquivZ2 n).injective h)
      have hcard_ins : (insert (0 : Fin n → ZMod 2)
          (T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1))).card = s + 1 := by
        rw [Finset.card_insert_of_notMem h0_notin, Finset.card_image_of_injective _ hinj_T]
      rw [← hcard_ins, ← hcardW]
      have hsub : insert (0 : Fin n → ZMod 2)
          (T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1)) ⊆
          (Finset.univ : Finset W).image Subtype.val := by
        intro v hv
        rw [Finset.mem_image]
        rw [Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact ⟨⟨0, Submodule.zero_mem W⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨v, Submodule.subset_span (Finset.mem_coe.mpr hv)⟩, Finset.mem_univ _, rfl⟩
      calc (insert (0 : Fin n → ZMod 2)
              (T.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1))).card
          ≤ ((Finset.univ : Finset W).image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset W).card := Finset.card_image_le
        _ = Fintype.card W := Finset.card_univ
    -- `2 ^ (ℓ * (n - ℓ)) ≤ orbitCard (glGroup n) T`
    have hℓ_le_n : ℓ ≤ n := hℓ_le_s.trans (hs.trans (Nat.div_le_self n 2))
    obtain ⟨Ssub, hSsub_card, hSsub_dim⟩ := exists_many_subspaces_of_finrank hℓ_le_n
    have horbit_ge : 2 ^ (ℓ * (n - ℓ)) ≤ orbitCard (glGroup n) T := by
      rw [← hSsub_card]
      -- Map `U ∈ orbitFinset (glGroup n) T` to `span(U.image cubeEquivZ2)`; it hits every `W' ∈ Ssub`.
      unfold orbitCard
      set orb := orbitFinset (glGroup n) T
      have hsurj : Ssub ⊆ orb.image (fun U =>
          Submodule.span (ZMod 2) (U.image (fun z : NonzeroCube n => cubeEquivZ2 n z.1) : Set (Fin n → ZMod 2))) := by
        intro W' hW'
        obtain ⟨L, hL⟩ := gl_transitive_on_subspaces W W' (hSsub_dim W' hW').symm
        refine Finset.mem_image.mpr ⟨T.image (glPerm L),
          (mem_orbitFinset (glGroup n) T _).mpr ⟨glPerm L, ⟨L, rfl⟩, rfl⟩, ?_⟩
        rw [← hL, Submodule.map_span]
        congr 1
        ext v
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, LinearEquiv.coe_toLinearMap,
          glPerm, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨cubeEquivZ2 n z.1, ⟨z, hz, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨⟨(cubeEquivZ2 n).symm (L (cubeEquivZ2 n z.1)), _⟩, ⟨z, hz, rfl⟩, by simp⟩
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    -- Combine: `(s + 1)^{n/2} ≤ (2^ℓ)^{n - ℓ} = 2^{ℓ(n - ℓ)} ≤ orbitCard`
    have hnl : (n : ℝ) / 2 ≤ ((n - ℓ : ℕ) : ℝ) := by
      have h2 : 2 * ℓ ≤ n := by omega
      rw [Nat.cast_sub hℓ_le_n]
      have : (2 : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hs1_ge1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hpow1 : ((s : ℝ) + 1) ^ ((n : ℝ) / 2) ≤ ((s : ℝ) + 1) ^ ((n - ℓ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1_ge1 hnl
    have hpow2 : ((s : ℝ) + 1) ^ ((n - ℓ : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) ^ ((n - ℓ : ℕ) : ℝ) := by
      gcongr
      exact_mod_cast hs1_le_pow
    have hpow3 : ((2 ^ ℓ : ℕ) : ℝ) ^ ((n - ℓ : ℕ) : ℝ) = ((2 ^ (ℓ * (n - ℓ)) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      rw [pow_mul]
    calc ((s : ℝ) + 1) ^ ((n : ℝ) / 2)
        ≤ ((2 ^ (ℓ * (n - ℓ)) : ℕ) : ℝ) := by linarith [hpow1, hpow2, hpow3]
      _ ≤ (orbitCard (glGroup n) T : ℝ) := by exact_mod_cast horbit_ge

/-! ## Section 5: Wreath-product group `H = GL(n, 𝔽₂) ≀ S_r` on `Fin r × NonzeroCube n` -/

/-- The wreath product `GL(n, 𝔽₂) ≀ S_r` acting on `r` independent copies of `NonzeroCube n`. -/
def copyPerm {n r : ℕ} (σ : Equiv.Perm (Fin r))
    (L : Fin r → ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))) :
    Equiv.Perm (Fin r × NonzeroCube n) where
  toFun p := (σ p.1, glPerm (L p.1) p.2)
  invFun p := (σ.symm p.1, glPerm (L (σ.symm p.1)).symm p.2)
  left_inv p := by ext <;> simp [glPerm]
  right_inv p := by ext <;> simp [glPerm]

def copyGroup (n r : ℕ) : Subgroup (Equiv.Perm (Fin r × NonzeroCube n)) where
  carrier := { g | ∃ (σ : Equiv.Perm (Fin r))
      (L : Fin r → ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))), g = copyPerm σ L }
  one_mem' := ⟨1, fun _ => LinearEquiv.refl _ _, by ext p <;> simp [copyPerm, glPerm]⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, L₁, rfl⟩ ⟨σ₂, L₂, rfl⟩
    exact ⟨σ₁ * σ₂, fun i => (L₂ i).trans (L₁ (σ₂ i)), by ext p <;> simp [copyPerm, glPerm]⟩
  inv_mem' := by
    rintro _ ⟨σ, L, rfl⟩
    exact ⟨σ.symm, fun i => (L (σ.symm i)).symm, by ext p <;> simp [copyPerm, glPerm]⟩

lemma copyGroup_transitive (n r : ℕ) (p q : Fin r × NonzeroCube n) :
    ∃ g ∈ copyGroup n r, g p = q := by
  obtain ⟨g₀, ⟨L₀, rfl⟩, hL₀⟩ := glGroup_transitive n p.2 q.2
  refine ⟨copyPerm (Equiv.swap p.1 q.1) (fun _ => L₀), ⟨Equiv.swap p.1 q.1, fun _ => L₀, rfl⟩, ?_⟩
  exact Prod.ext (by simp [copyPerm]) (by simpa [copyPerm] using hL₀)

/-- Helper: `1 + ∑_{i ∈ s} a_i ≤ ∏_{i ∈ s} (1 + a_i)` for nonnegative `a_i`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Slice `T_i = { x ∈ NonzeroCube n | (i, x) ∈ T }` of a subset `T ⊆ Fin r × NonzeroCube n`. -/
def copySlice {n r : ℕ} (T : Finset (Fin r × NonzeroCube n)) (i : Fin r) :
    Finset (NonzeroCube n) :=
  (T.filter (fun p => p.1 = i)).image Prod.snd

lemma mem_copySlice {n r : ℕ} (T : Finset (Fin r × NonzeroCube n)) (i : Fin r)
    (x : NonzeroCube n) :
    x ∈ copySlice T i ↔ (i, x) ∈ T := by
  unfold copySlice
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨j, y, ⟨hT, rfl⟩, rfl⟩; exact hT
  · intro h; exact ⟨i, x, ⟨h, rfl⟩, rfl⟩

lemma sum_card_copySlice {n r : ℕ} (T : Finset (Fin r × NonzeroCube n)) :
    ∑ i : Fin r, (copySlice T i).card = T.card := by
  have h1 : ∀ i : Fin r, (copySlice T i).card = (T.filter (fun p => p.1 = i)).card := by
    intro i
    refine Finset.card_bij (fun x _ => (i, x)) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨(mem_copySlice T i x).mp hx, rfl⟩
    · intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).2
    · intro p hp
      obtain ⟨hT, rfl⟩ := Finset.mem_filter.mp hp
      exact ⟨p.2, (mem_copySlice T p.1 p.2).mpr hT, rfl⟩
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1; ext p; simp
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

/-- Wreath-product orbit bound: for any `r ≥ 1` and `T ⊆ Fin r × NonzeroCube n` with `|T| ≤ n/2`,
    `((|T| : ℝ) + 1) ^ ((n : ℝ) / 2) ≤ (orbitCard (copyGroup n r) T : ℝ)`. -/
lemma copyGroup_orbitCard_ge {n r : ℕ} (T : Finset (Fin r × NonzeroCube n)) (hs : T.card ≤ n / 2) :
    ((T.card : ℝ) + 1) ^ ((n : ℝ) / 2) ≤ (orbitCard (copyGroup n r) T : ℝ) := by
  classical
  -- Step 1: `∏ i, orbitCard (glGroup n) (copySlice T i) ≤ orbitCard (copyGroup n r) T`
  have hprod_le : ∏ i : Fin r, orbitCard (glGroup n) (copySlice T i) ≤
      orbitCard (copyGroup n r) T := by
    let orb_i (i : Fin r) : Finset (Finset (NonzeroCube n)) :=
      orbitFinset (glGroup n) (copySlice T i)
    have hcard_prod : (Fintype.piFinset orb_i).card =
        ∏ i : Fin r, orbitCard (glGroup n) (copySlice T i) := by
      rw [Fintype.card_piFinset]; rfl
    rw [← hcard_prod]
    unfold orbitCard
    set orbH := orbitFinset (copyGroup n r) T
    let combine (U : Fin r → Finset (NonzeroCube n)) : Finset (Fin r × NonzeroCube n) :=
      Finset.univ.biUnion (fun i => (U i).image (Prod.mk i))
    have hcomb_inj : Function.Injective combine := by
      intro U₁ U₂ hEq
      ext i x
      have := Finset.ext_iff.mp hEq (i, x)
      simpa [combine] using this
    have hcomb_mem : ∀ U ∈ Fintype.piFinset orb_i, combine U ∈ orbH := by
      intro U hU
      have hUi : ∀ i : Fin r, ∃ L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
          (copySlice T i).image (glPerm L) = U i := by
        intro i
        have hmem := Fintype.mem_piFinset.mp hU i
        obtain ⟨g, ⟨L, rfl⟩, hEq⟩ := (mem_orbitFinset (glGroup n) (copySlice T i) (U i)).mp hmem
        exact ⟨L, hEq.symm⟩
      choose L hL using hUi
      rw [mem_orbitFinset]
      refine ⟨copyPerm 1 L, ⟨1, L, rfl⟩, ?_⟩
      ext ⟨i, x⟩
      simp only [Finset.mem_image, combine, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Prod.exists, copyPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
      constructor
      · rintro ⟨j, y, hy, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [← hL j] at hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨j, z, (mem_copySlice T j z).mp hz, rfl⟩
      · rintro ⟨j, y, hT, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨j, glPerm (L j) y, ?_, rfl⟩
        rw [← hL j]
        exact Finset.mem_image_of_mem _ ((mem_copySlice T j y).mpr hT)
    calc (Fintype.piFinset orb_i).card
        = ((Fintype.piFinset orb_i).image combine).card :=
            (Finset.card_image_of_injective _ hcomb_inj).symm
      _ ≤ orbH.card := Finset.card_le_card (Finset.image_subset_iff.mpr hcomb_mem)
  -- Step 2: Apply `glGroup_orbitCard_ge` to each slice and multiply
  have hslice_le : ∀ i : Fin r, (copySlice T i).card ≤ n / 2 := fun i => by
    have : (copySlice T i).card ≤ ∑ j : Fin r, (copySlice T j).card :=
      Finset.single_le_sum (f := fun j : Fin r => (copySlice T j).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_card_copySlice] at this
    exact this.trans hs
  have hprod_real : ∏ i : Fin r, (((copySlice T i).card : ℝ) + 1) ^ ((n : ℝ) / 2) ≤
      (orbitCard (copyGroup n r) T : ℝ) := by
    calc ∏ i : Fin r, (((copySlice T i).card : ℝ) + 1) ^ ((n : ℝ) / 2)
        ≤ ∏ i : Fin r, (orbitCard (glGroup n) (copySlice T i) : ℝ) := by
          gcongr with i _
          exact glGroup_orbitCard_ge (copySlice T i) (hslice_le i)
      _ = ((∏ i : Fin r, orbitCard (glGroup n) (copySlice T i) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (orbitCard (copyGroup n r) T : ℝ) := by exact_mod_cast hprod_le
  -- Step 3: `(1 + ∑ s_i)^{n/2} ≤ (∏ (1 + s_i))^{n/2} = ∏ (1 + s_i)^{n/2}`
  have hbern : 1 + ∑ i : Fin r, ((copySlice T i).card : ℝ) ≤
      ∏ i : Fin r, (1 + ((copySlice T i).card : ℝ)) :=
    one_add_sum_le_prod_one_add Finset.univ (fun i => ((copySlice T i).card : ℝ))
      (fun i _ => Nat.cast_nonneg _)
  have hsum_eq : ∑ i : Fin r, ((copySlice T i).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast sum_card_copySlice T
  rw [hsum_eq] at hbern
  have hprod_rpow : (∏ i : Fin r, (1 + ((copySlice T i).card : ℝ))) ^ ((n : ℝ) / 2) =
      ∏ i : Fin r, (((copySlice T i).card : ℝ) + 1) ^ ((n : ℝ) / 2) := by
    have hgen : ∀ (S : Finset (Fin r)) (f : Fin r → ℝ), (∀ i ∈ S, 0 ≤ f i) →
        (∏ i ∈ S, f i) ^ ((n : ℝ) / 2) = ∏ i ∈ S, (f i) ^ ((n : ℝ) / 2) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj,
          Real.mul_rpow (hf j (Finset.mem_insert_self j S))
            (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [hgen Finset.univ _ (fun i _ => by positivity)]
    refine Finset.prod_congr rfl fun i _ => by ring_nf
  calc ((T.card : ℝ) + 1) ^ ((n : ℝ) / 2)
      = (1 + (T.card : ℝ)) ^ ((n : ℝ) / 2) := by ring_nf
    _ ≤ (∏ i : Fin r, (1 + ((copySlice T i).card : ℝ))) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hbern (by positivity)
    _ = ∏ i : Fin r, (((copySlice T i).card : ℝ) + 1) ^ ((n : ℝ) / 2) := hprod_rpow
    _ ≤ (orbitCard (copyGroup n r) T : ℝ) := hprod_real

/-- Uniform lower bound `a1Param (copyGroup n r) ≥ (n / 4) * Real.log n` for all sufficiently
    large `n`, independently of `r ≥ 1`. -/
lemma copyGroup_a1Param_ge :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (n : ℝ) / 4 * Real.log (n : ℝ) ≤ a1Param (copyGroup n r) := by
  have hev : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧ (4 : ℝ) < Real.log (n : ℝ) := by
    refine (eventually_ge_atTop 100).and ?_
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 4)
  filter_upwards [hev] with n ⟨hn100, hlog4⟩ r hr1
  set s : ℕ := Nat.floor (Real.sqrt (n : ℝ))
  have hsqrt_ge10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h10 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt this]
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
    exact Nat.le_floor this
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_lt_s1 : Real.sqrt (n : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_sq_le : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
    calc (s : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs_le_half : s ≤ n / 2 := by
    have hn_le : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by nlinarith
    have : 2 * s ≤ n := by exact_mod_cast hn_le
    omega
  have hs_le_card : s ≤ Fintype.card (Fin r × NonzeroCube n) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_nonzeroCube]
    have hpow : n ≤ 2 ^ n - 1 := by
      have : n + 1 ≤ 2 ^ n := by
        have h2 : n < 2 ^ n := Nat.lt_two_pow_self
        omega
      omega
    calc s ≤ n / 2 := hs_le_half
      _ ≤ n := Nat.div_le_self n 2
      _ ≤ 2 ^ n - 1 := hpow
      _ = 1 * (2 ^ n - 1) := (one_mul _).symm
      _ ≤ r * (2 ^ n - 1) := Nat.mul_le_mul_right _ hr1
  -- Show `(s : ℝ)^2 < (n / 4) * log n`
  have hB_gt : (s : ℝ) ^ 2 < (n : ℝ) / 4 * Real.log (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  -- Show `∀ T, T.card = s → (n / 4) * log n ≤ log (orbitCard (copyGroup n r) T)`
  refine le_a1Param_of_orbit_bound (copyGroup n r) hs1 hs_le_card hB_gt ?_
  intro T hT
  have horb := copyGroup_orbitCard_ge T (hT.symm ▸ hs_le_half)
  rw [hT] at horb
  have hlog_mono : Real.log (((s : ℝ) + 1) ^ ((n : ℝ) / 2)) ≤
      Real.log (orbitCard (copyGroup n r) T : ℝ) :=
    Real.log_le_log (by positivity) horb
  rw [Real.log_rpow (by positivity)] at hlog_mono
  have hlog_sqrt : Real.log (Real.sqrt (n : ℝ)) ≤ Real.log ((s : ℝ) + 1) :=
    Real.log_le_log (by positivity) hsqrt_lt_s1.le
  rw [Real.log_sqrt (Nat.cast_nonneg n)] at hlog_sqrt
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hlog_sqrt hn0]

/-! ## Section 6: Independent-copy events and product-measure identities -/

/-- Event that recovery fails in at least one of `r` independent copies. -/
def orEvent (n k r : ℕ) (U : Finset (Fin r × NonzeroCube n)) : Prop :=
  ∃ i : Fin r, rmExitEvent n k (copySlice U i)

/-- Event that recovery fails in every one of `r` independent copies. -/
def andEvent (n k r : ℕ) (U : Finset (Fin r × NonzeroCube n)) : Prop :=
  ∀ i : Fin r, rmExitEvent n k (copySlice U i)

lemma orEvent_mono (n k r : ℕ) :
    ∀ U V : Finset (Fin r × NonzeroCube n), U ⊆ V → orEvent n k r U → orEvent n k r V := by
  rintro U V hUV ⟨i, hi⟩
  refine ⟨i, rmExitEvent_mono n k _ _ ?_ hi⟩
  intro x hx
  exact (mem_copySlice V i x).mpr (hUV ((mem_copySlice U i x).mp hx))

lemma andEvent_mono (n k r : ℕ) :
    ∀ U V : Finset (Fin r × NonzeroCube n), U ⊆ V → andEvent n k r U → andEvent n k r V := by
  intro U V hUV h i
  refine rmExitEvent_mono n k _ _ ?_ (h i)
  intro x hx
  exact (mem_copySlice V i x).mpr (hUV ((mem_copySlice U i x).mp hx))

lemma copySlice_image_copyPerm {n r : ℕ} (σ : Equiv.Perm (Fin r))
    (L : Fin r → ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)))
    (U : Finset (Fin r × NonzeroCube n)) (i : Fin r) :
    copySlice (U.image (copyPerm σ L)) i =
      (copySlice U (σ.symm i)).image (glPerm (L (σ.symm i))) := by
  ext x
  rw [mem_copySlice, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, y⟩, hjU, hEq⟩
    simp only [copyPerm, Equiv.coe_fn_mk] at hEq
    obtain ⟨hσ, hy⟩ := Prod.mk.inj hEq
    have hj : j = σ.symm i := by rw [← hσ, Equiv.symm_apply_apply]
    subst hj
    exact ⟨y, (mem_copySlice U (σ.symm i) y).mpr hjU, hy⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(σ.symm i, y), (mem_copySlice U (σ.symm i) y).mp hy, ?_⟩
    simp [copyPerm]

lemma orEvent_invariant (n k r : ℕ) :
    ∀ g ∈ copyGroup n r, ∀ U : Finset (Fin r × NonzeroCube n),
      orEvent n k r (U.image g) ↔ orEvent n k r U := by
  rintro _ ⟨σ, L, rfl⟩ U
  unfold orEvent
  constructor
  · rintro ⟨i, hi⟩
    rw [copySlice_image_copyPerm, glPerm_preserves_rmExitEvent] at hi
    exact ⟨σ.symm i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨σ i, ?_⟩
    rw [copySlice_image_copyPerm, Equiv.symm_apply_apply, glPerm_preserves_rmExitEvent]
    exact hi

lemma andEvent_invariant (n k r : ℕ) :
    ∀ g ∈ copyGroup n r, ∀ U : Finset (Fin r × NonzeroCube n),
      andEvent n k r (U.image g) ↔ andEvent n k r U := by
  rintro _ ⟨σ, L, rfl⟩ U
  unfold andEvent
  constructor
  · intro h i
    have hi := h (σ i)
    rw [copySlice_image_copyPerm, Equiv.symm_apply_apply, glPerm_preserves_rmExitEvent] at hi
    exact hi
  · intro h i
    rw [copySlice_image_copyPerm, glPerm_preserves_rmExitEvent]
    exact h (σ.symm i)

/-- General product-event formula on `Fin r × NonzeroCube n`. -/
lemma finErasureProb_forall_slices (n r : ℕ)
    (Q : Finset (NonzeroCube n) → Prop) (t : ℝ) :
    finErasureProb (Fin r × NonzeroCube n) (fun U => ∀ i : Fin r, Q (copySlice U i)) t =
      (finErasureProb (NonzeroCube n) Q t) ^ r := by
  classical
  unfold finErasureProb
  symm
  calc (∑ V ∈ Finset.univ.filter Q,
        t ^ V.card * (1 - t) ^ (Fintype.card (NonzeroCube n) - V.card)) ^ r
      = ∏ _i : Fin r, ∑ V ∈ Finset.univ.filter Q,
          t ^ V.card * (1 - t) ^ (Fintype.card (NonzeroCube n) - V.card) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ U ∈ Fintype.piFinset (fun _ : Fin r => Finset.univ.filter Q),
          ∏ i : Fin r, t ^ (U i).card * (1 - t) ^ (Fintype.card (NonzeroCube n) - (U i).card) := by
            rw [Finset.prod_univ_sum]
    _ = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin r × NonzeroCube n) => ∀ i, Q (copySlice U i)),
          t ^ U.card * (1 - t) ^ (Fintype.card (Fin r × NonzeroCube n) - U.card) := by
            refine Finset.sum_bij
              (fun f _ => Finset.univ.biUnion (fun i : Fin r => (f i).image (Prod.mk i)))
              ?_ ?_ ?_ ?_
            · intro f hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro i
              have hslice : copySlice (Finset.univ.biUnion (fun j : Fin r => (f j).image (Prod.mk j))) i = f i := by
                ext x; rw [mem_copySlice]; simp
              rw [hslice]
              exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
            · intro f₁ _ f₂ _ hEq
              ext i x
              have := Finset.ext_iff.mp hEq (i, x)
              simpa using this
            · intro U hU
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
              refine ⟨fun i => copySlice U i, ?_, ?_⟩
              · exact Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU i⟩
              · ext ⟨i, x⟩
                simp [mem_copySlice]
            · intro f _
              set W := Finset.univ.biUnion (fun i : Fin r => (f i).image (Prod.mk i))
              have hWcard : W.card = ∑ i : Fin r, (f i).card := by
                have hslice : ∀ i : Fin r, copySlice W i = f i := fun i => by
                  ext x; rw [mem_copySlice]; simp [W]
                rw [← sum_card_copySlice W]
                exact Finset.sum_congr rfl fun i _ => by rw [hslice i]
              have hWsub : Fintype.card (Fin r × NonzeroCube n) - W.card =
                  ∑ i : Fin r, (Fintype.card (NonzeroCube n) - (f i).card) := by
                rw [Fintype.card_prod, Fintype.card_fin, hWcard]
                have hle : ∀ i : Fin r, (f i).card ≤ Fintype.card (NonzeroCube n) :=
                  fun i => Finset.card_le_univ _
                have htot : ∑ i : Fin r, ((f i).card + (Fintype.card (NonzeroCube n) - (f i).card)) =
                    r * Fintype.card (NonzeroCube n) := by
                  simp_rw [Nat.add_sub_of_le (hle _)]
                  simp
                rw [Finset.sum_add_distrib] at htot
                omega
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
                ← hWcard, ← hWsub]
    _ = ∑ U ∈ @Finset.filter _ (fun U : Finset (Fin r × NonzeroCube n) => ∀ i, Q (copySlice U i))
          (Classical.decPred _) Finset.univ,
          t ^ U.card * (1 - t) ^ (Fintype.card (Fin r × NonzeroCube n) - U.card) := by
            congr 1; ext U; simp

lemma finErasureProb_congr_pred {Λ : Type} [Fintype Λ]
    (P Q : Finset Λ → Prop) (h : ∀ U, P U ↔ Q U) (t : ℝ) :
    finErasureProb Λ P t = finErasureProb Λ Q t := by
  classical
  unfold finErasureProb
  congr 1
  ext U
  simp [h]

lemma finErasureProb_andEvent (n k r : ℕ) (t : ℝ) :
    finErasureProb (Fin r × NonzeroCube n) (andEvent n k r) t =
      (rmExitFunc n k t) ^ r := by
  have h1 := finErasureProb_forall_slices n r (rmExitEvent n k) t
  rw [← rmExitFunc_eq_finErasureProb n k t] at h1
  exact h1

lemma finErasureProb_univ_eq_one (Λ : Type) [Fintype Λ] (t : ℝ) :
    finErasureProb Λ (fun _ => True) t = 1 := by
  classical
  unfold finErasureProb
  simp only [Finset.filter_true]
  have hbin : ∑ U : Finset Λ, t ^ U.card * (1 - t) ^ (Fintype.card Λ - U.card) =
      ∏ _x : Λ, (t + (1 - t)) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp [Finset.card_sdiff, Finset.card_univ]
  rw [hbin]
  simp

lemma finErasureProb_compl (Λ : Type) [Fintype Λ] (P : Finset Λ → Prop) (t : ℝ) :
    finErasureProb Λ (fun U => ¬ P U) t = 1 - finErasureProb Λ P t := by
  classical
  have hsum : finErasureProb Λ P t + finErasureProb Λ (fun U => ¬ P U) t =
      finErasureProb Λ (fun _ => True) t := by
    unfold finErasureProb
    simp only [Finset.filter_true]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext U; simp
  rw [finErasureProb_univ_eq_one] at hsum
  linarith

lemma finErasureProb_orEvent (n k r : ℕ) (t : ℝ) :
    finErasureProb (Fin r × NonzeroCube n) (orEvent n k r) t =
      1 - (1 - rmExitFunc n k t) ^ r := by
  have hcompl := finErasureProb_compl (Fin r × NonzeroCube n) (orEvent n k r) t
  have hprod := finErasureProb_forall_slices n r (fun V => ¬ rmExitEvent n k V) t
  have h1 := finErasureProb_compl (NonzeroCube n) (rmExitEvent n k) t
  rw [← rmExitFunc_eq_finErasureProb n k t] at h1
  have h2 : finErasureProb (Fin r × NonzeroCube n) (fun U => ¬ orEvent n k r U) t =
      (1 - rmExitFunc n k t) ^ r := by
    calc finErasureProb (Fin r × NonzeroCube n) (fun U => ¬ orEvent n k r U) t
        = finErasureProb (Fin r × NonzeroCube n) (fun U => ∀ i : Fin r, ¬ rmExitEvent n k (copySlice U i)) t :=
            finErasureProb_congr_pred _ _ (fun U => by unfold orEvent; simp) t
      _ = (finErasureProb (NonzeroCube n) (fun V => ¬ rmExitEvent n k V) t) ^ r := hprod
      _ = (1 - rmExitFunc n k t) ^ r := by rw [h1]
  linarith

/-! ## Section 7: Independent-copy variance amplification (Proof of Anthony's Lemma 3) -/

/-- Elementary concavity inequality: `exp (-2 * ln 2 * α) ≤ 1 - α` for `α ∈ [0, 1/2]`. -/
lemma exp_neg_two_log_two_mul_le (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    Real.exp (-(2 * Real.log 2) * α) ≤ 1 - α := by
  -- `g(α) = 1 - α - exp(-2 ln 2 · α)` is concave on `[0, 1/2]`, with `g(0) = 0` and `g(1/2) = 0`.
  -- Equivalently, `exp` is convex, so for `t = 2α ∈ [0, 1]`:
  -- `exp(-t ln 2) = exp((1 - t) * 0 + t * (-ln 2)) ≤ (1 - t) * exp 0 + t * exp(-ln 2) = 1 - t + t/2 = 1 - α`.
  have ht0 : 0 ≤ 2 * α := by linarith
  have ht1 : 2 * α ≤ 1 := by linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (show 0 ≤ 1 - 2 * α by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have heq : -(2 * Real.log 2) * α = 2 * α * -Real.log 2 := by ring
  rw [heq]
  linarith

/-- For `0 < α ≤ 1/2` and `r = ⌊1 / α⌋`, `1 - (1 - α)^r ∈ [1/4, 3/4]`. -/
lemma one_sub_pow_mem_Icc {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1 / 2) :
    1 - (1 - α) ^ (Nat.floor (1 / α)) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  set r : ℕ := Nat.floor (1 / α)
  have hinv_ge2 : (2 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ h0]; linarith
  have hr_ge2 : 2 ≤ r := Nat.le_floor hinv_ge2
  have hr_le : (r : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
  have hr_gt : 1 / α - 1 < (r : ℝ) := by
    have := Nat.lt_floor_add_one (1 / α); linarith
  have hrα_le : (r : ℝ) * α ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr_le h0.le
    rwa [div_mul_cancel₀ _ h0.ne'] at this
  have hrα_ge : (1 / 2 : ℝ) ≤ (r : ℝ) * α := by
    have : 1 / α - 1 ≥ 1 / (2 * α) := by
      have : 1 ≤ 1 / (2 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
      have : 1 / α = 1 / (2 * α) + 1 / (2 * α) := by field_simp; ring
      linarith
    have hgt : 1 / (2 * α) ≤ (r : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hgt h0.le
    have heq : 1 / (2 * α) * α = 1 / 2 := by field_simp
    rwa [heq] at this
  -- Lower bound `(1 - α)^r ≥ 1/4`
  have hpow_ge : (1 / 4 : ℝ) ≤ (1 - α) ^ r := by
    have hstep := exp_neg_two_log_two_mul_le α h0.le h1
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hstep r
    rw [← Real.exp_natCast_mul] at hpow
    have hexp : Real.exp (-(2 * Real.log 2)) ≤ Real.exp ((r : ℝ) * (-(2 * Real.log 2) * α)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    have h14 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      rw [Real.exp_neg, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by norm_num)]
      norm_num
    linarith
  -- Upper bound `(1 - α)^r ≤ e^{-1/2} ≤ 3/4`
  have hpow_le : (1 - α) ^ r ≤ 3 / 4 := by
    have h1a : 1 - α ≤ Real.exp (-α) := by
      have := Real.add_one_le_exp (-α); linarith
    have hpow := pow_le_pow_left₀ (by linarith) h1a r
    rw [← Real.exp_natCast_mul] at hpow
    have hexp1 : Real.exp ((r : ℝ) * -α) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_; linarith
    -- `exp(-1/2) ≤ 3/4` since `exp(1/2) ≥ 1 + 1/2 = 3/2 > 4/3`
    have hexp2 : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.exp_neg]
      have hge : (4 / 3 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Derivative of `rmExitFunc n k` is nonnegative on `(0, 1)`. -/
lemma deriv_rmExitFunc_nonneg (n k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ deriv (rmExitFunc n k) t := by
  classical
  have hmono := rmExitFunc_mono n k
  have hdiff : DifferentiableAt ℝ (rmExitFunc n k) t := by
    unfold rmExitFunc exitFunc
    exact (differentiable_erasureEventProb _).differentiableAt
  have hlim := hdiff.hasDerivAt.tendsto_slope_zero_right
  have hge : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ h⁻¹ • (rmExitFunc n k (t + h) - rmExitFunc n k t) := by
    have hmem : Set.Ioo (0 : ℝ) (1 - t) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with h ⟨hh0, hh1⟩
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hh0.le)
      (sub_nonneg.mpr (hmono ⟨ht0.le, ht1.le⟩ ⟨by linarith, by linarith⟩ (by linarith)))
  exact ge_of_tendsto hlim hge

/-- **Anthony (2026), Lemma 3**, proved unconditionally from Bourgain–Kalai (1997) Theorem 1
    at bounded variance via `GL(n, 𝔽₂)` symmetry, subspace-graph counting, wreath-product
    orbit bounds, and independent-copy variance amplification. -/
theorem lemma3_of_bourgainKalai (hBK : BourgainKalaiBoundedVarianceHypothesis) :
    Lemma3BourgainKalaiHypothesis := by
  classical
  obtain ⟨c_BK, hc_BK, M₀, hBK_main⟩ := hBK
  refine ⟨3 * c_BK / 64, by positivity, ?_⟩
  have hM₀ : ∀ᶠ n : ℕ in atTop, M₀ ≤ 2 ^ n - 1 := by
    refine (eventually_ge_atTop (M₀ + 1)).mono fun n hn => ?_
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  filter_upwards [copyGroup_a1Param_ge, hM₀] with n ha1 hcard_ge k hk t₀ ht₀
  set α := rmExitFunc n k t₀
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨erasureEventProb_nonneg _ (by linarith [ht₀.1]) (by linarith [ht₀.2]),
     erasureEventProb_le_one _ (by linarith [ht₀.1]) (by linarith [ht₀.2])⟩
  have hderiv_nn : 0 ≤ deriv (rmExitFunc n k) t₀ :=
    deriv_rmExitFunc_nonneg n k (by linarith [ht₀.1]) (by linarith [ht₀.2])
  have hdiff_h : DifferentiableAt ℝ (rmExitFunc n k) t₀ := by
    unfold rmExitFunc exitFunc
    exact (differentiable_erasureEventProb _).differentiableAt
  -- Case 1: `α = 0` or `α = 1`
  by_cases hα0 : α = 0
  · simp [α, hα0, hderiv_nn]
  by_cases hα1 : α = 1
  · simp [α, hα1, hderiv_nn]
  have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 (Ne.symm hα0)
  have hα_lt1 : α < 1 := lt_of_le_of_ne hα_mem.2 hα1
  -- Case 2: `0 < α ≤ 1/2` (use `orEvent` with `r = ⌊1 / α⌋`)
  by_cases hα_half : α ≤ 1 / 2
  · set r : ℕ := Nat.floor (1 / α)
    have hr1 : 1 ≤ r := Nat.le_floor (by push_cast; rw [le_div_iff₀ hα_pos]; linarith [hα_half])
    have hr_le_inv : (r : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
    have hcard_r : M₀ ≤ Fintype.card (Fin r × NonzeroCube n) := by
      rw [Fintype.card_prod, Fintype.card_fin, card_nonzeroCube]
      calc M₀ ≤ 2 ^ n - 1 := hcard_ge
        _ = 1 * (2 ^ n - 1) := (one_mul _).symm
        _ ≤ r * (2 ^ n - 1) := Nat.mul_le_mul_right _ hr1
    set β : ℝ → ℝ := finErasureProb (Fin r × NonzeroCube n) (orEvent n k r)
    have hβ_eq : β = fun u => 1 - (1 - rmExitFunc n k u) ^ r := by
      ext u; exact finErasureProb_orEvent n k r u
    have hβ_mem : β t₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [hβ_eq]; exact one_sub_pow_mem_Icc hα_pos hα_half
    have hBK_app := hBK_main (Fin r × NonzeroCube n) hcard_r (copyGroup n r)
      (copyGroup_transitive n r) (orEvent n k r) (orEvent_mono n k r)
      (orEvent_invariant n k r) t₀ ht₀ hβ_mem
    -- `β'(t₀) = r (1 - α)^{r-1} h'(t₀) ≤ r h'(t₀)`
    have hβ_deriv : HasDerivAt β ((r : ℝ) * (1 - α) ^ (r - 1) * deriv (rmExitFunc n k) t₀) t₀ := by
      rw [hβ_eq]
      have h1 : HasDerivAt (fun u => 1 - rmExitFunc n k u) (-deriv (rmExitFunc n k) t₀) t₀ :=
        (hasDerivAt_const t₀ (1 : ℝ)).sub hdiff_h.hasDerivAt |>.congr_deriv (by ring)
      have h2 := h1.pow r
      have h3 := (hasDerivAt_const t₀ (1 : ℝ)).sub h2
      convert h3 using 1
      ring
    have hβ'_le : deriv β t₀ ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      rw [hβ_deriv.deriv]
      have hpow_le1 : (1 - α) ^ (r - 1) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0 hpow_le1) hderiv_nn
    have hvar : (3 / 16 : ℝ) ≤ β t₀ * (1 - β t₀) := by
      nlinarith [hβ_mem.1, hβ_mem.2]
    have ha1_r : (n : ℝ) / 4 * Real.log (n : ℝ) ≤ a1Param (copyGroup n r) := ha1 r hr1
    have hprod_lb : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      have h1 : c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) * (3 / 16) ≤
          c_BK * a1Param (copyGroup n r) * (β t₀ * (1 - β t₀)) := by
        have ha1_nn : 0 ≤ (n : ℝ) / 4 * Real.log (n : ℝ) := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
            have : (1 : ℕ) ≤ n := by omega
            exact_mod_cast this)
          positivity
        have hstep1 : c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) ≤ c_BK * a1Param (copyGroup n r) :=
          mul_le_mul_of_nonneg_left ha1_r hc_BK.le
        exact mul_le_mul hstep1 hvar (by norm_num) (by linarith [hstep1, mul_nonneg hc_BK.le ha1_nn])
      have heq_c : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) =
          c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) * (3 / 16) := by ring
      have hBK' : c_BK * a1Param (copyGroup n r) * (β t₀ * (1 - β t₀)) ≤ deriv β t₀ := by
        have hassoc : c_BK * a1Param (copyGroup n r) * (β t₀ * (1 - β t₀)) =
            c_BK * a1Param (copyGroup n r) * β t₀ * (1 - β t₀) := by ring
        rw [hassoc]; exact hBK_app
      rw [heq_c]; exact h1.trans (hBK'.trans hβ'_le)
    -- Divide by `r` and use `α ≤ 1 / r` and `1 - α ≤ 1`
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hα_le_invr : α ≤ 1 / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_right hr_le_inv hα_pos.le
      rwa [div_mul_cancel₀ _ hα_pos.ne', mul_comm] at this
    have hstep2 : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * α ≤ deriv (rmExitFunc n k) t₀ := by
      have hdiv : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤ deriv (rmExitFunc n k) t₀ :=
        (div_le_iff₀ hr_pos).mpr (by linarith)
      have hnn : 0 ≤ 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) := by
        have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
          have : (1 : ℕ) ≤ n := by omega
          exact_mod_cast this)
        positivity
      calc 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * α
          ≤ 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * (1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hα_le_invr hnn
        _ = 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) := by ring
        _ ≤ deriv (rmExitFunc n k) t₀ := hdiv
    have hnn2 : 0 ≤ 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * α := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        have : (1 : ℕ) ≤ n := by omega
        exact_mod_cast this)
      positivity
    nlinarith
  -- Case 3: `1/2 < α < 1` (use `andEvent` with `r = ⌊1 / (1 - α)⌋`)
  · set α' := 1 - α
    have hα'_pos : 0 < α' := by linarith
    have hα'_half : α' ≤ 1 / 2 := by linarith
    set r : ℕ := Nat.floor (1 / α')
    have hr1 : 1 ≤ r := Nat.le_floor (by push_cast; rw [le_div_iff₀ hα'_pos]; linarith [hα'_half])
    have hr_le_inv : (r : ℝ) ≤ 1 / α' := Nat.floor_le (by positivity)
    have hcard_r : M₀ ≤ Fintype.card (Fin r × NonzeroCube n) := by
      rw [Fintype.card_prod, Fintype.card_fin, card_nonzeroCube]
      calc M₀ ≤ 2 ^ n - 1 := hcard_ge
        _ = 1 * (2 ^ n - 1) := (one_mul _).symm
        _ ≤ r * (2 ^ n - 1) := Nat.mul_le_mul_right _ hr1
    set γ : ℝ → ℝ := finErasureProb (Fin r × NonzeroCube n) (andEvent n k r)
    have hγ_eq : γ = fun u => (rmExitFunc n k u) ^ r := by
      ext u; exact finErasureProb_andEvent n k r u
    have hγ_mem : γ t₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [hγ_eq]
      have h1 := one_sub_pow_mem_Icc hα'_pos hα'_half
      have heq : 1 - α' = α := by ring
      rw [heq] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hBK_app := hBK_main (Fin r × NonzeroCube n) hcard_r (copyGroup n r)
      (copyGroup_transitive n r) (andEvent n k r) (andEvent_mono n k r)
      (andEvent_invariant n k r) t₀ ht₀ hγ_mem
    have hγ_deriv : HasDerivAt γ ((r : ℝ) * α ^ (r - 1) * deriv (rmExitFunc n k) t₀) t₀ := by
      rw [hγ_eq]
      exact hdiff_h.hasDerivAt.pow r
    have hγ'_le : deriv γ t₀ ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      rw [hγ_deriv.deriv]
      have hpow_le1 : α ^ (r - 1) ≤ 1 := pow_le_one₀ hα_pos.le hα_lt1.le
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0 hpow_le1) hderiv_nn
    have hvar : (3 / 16 : ℝ) ≤ γ t₀ * (1 - γ t₀) := by
      nlinarith [hγ_mem.1, hγ_mem.2]
    have ha1_r : (n : ℝ) / 4 * Real.log (n : ℝ) ≤ a1Param (copyGroup n r) := ha1 r hr1
    have hprod_lb : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) * deriv (rmExitFunc n k) t₀ := by
      have h1 : c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) * (3 / 16) ≤
          c_BK * a1Param (copyGroup n r) * (γ t₀ * (1 - γ t₀)) := by
        have ha1_nn : 0 ≤ (n : ℝ) / 4 * Real.log (n : ℝ) := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
            have : (1 : ℕ) ≤ n := by omega
            exact_mod_cast this)
          positivity
        have hstep1 : c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) ≤ c_BK * a1Param (copyGroup n r) :=
          mul_le_mul_of_nonneg_left ha1_r hc_BK.le
        exact mul_le_mul hstep1 hvar (by norm_num) (by linarith [hstep1, mul_nonneg hc_BK.le ha1_nn])
      have heq_c : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) =
          c_BK * ((n : ℝ) / 4 * Real.log (n : ℝ)) * (3 / 16) := by ring
      have hBK' : c_BK * a1Param (copyGroup n r) * (γ t₀ * (1 - γ t₀)) ≤ deriv γ t₀ := by
        have hassoc : c_BK * a1Param (copyGroup n r) * (γ t₀ * (1 - γ t₀)) =
            c_BK * a1Param (copyGroup n r) * γ t₀ * (1 - γ t₀) := by ring
        rw [hassoc]; exact hBK_app
      rw [heq_c]; exact h1.trans (hBK'.trans hγ'_le)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hα'_le_invr : α' ≤ 1 / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_right hr_le_inv hα'_pos.le
      rwa [div_mul_cancel₀ _ hα'_pos.ne', mul_comm] at this
    have hstep2 : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * α' ≤ deriv (rmExitFunc n k) t₀ := by
      have hdiv : 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤ deriv (rmExitFunc n k) t₀ :=
        (div_le_iff₀ hr_pos).mpr (by linarith)
      have hnn : 0 ≤ 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) := by
        have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
          have : (1 : ℕ) ≤ n := by omega
          exact_mod_cast this)
        positivity
      calc 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * α'
          ≤ 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * (1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hα'_le_invr hnn
        _ = 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) / (r : ℝ) := by ring
        _ ≤ deriv (rmExitFunc n k) t₀ := hdiv
    have hnn2 : 0 ≤ 3 * c_BK / 64 * (n : ℝ) * Real.log (n : ℝ) * α' := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        have : (1 : ℕ) ≤ n := by omega
        exact_mod_cast this)
      positivity
    nlinarith

/-- **Anthony (2026), Theorem 1 (arXiv:2610.15057v2)**: `ThresholdDegreeUpperHalfCeilHypothesis`
    proved from Bourgain–Kalai (1997) Theorem 1 at bounded variance alone. -/
theorem upperHalfCeil_of_bourgainKalai
    (hBK : BourgainKalaiBoundedVarianceHypothesis) :
    ThresholdDegreeUpperHalfCeilHypothesis :=
  upperHalfCeil_of_lemma3 (lemma3_of_bourgainKalai hBK)

/-- **Two-sided Corollary 1.1** proved from Bourgain–Kalai (1997) Theorem 1 at bounded
    variance alone (and the already-proved lower bound). -/
theorem cor_gap_of_bourgainKalai
    (hBK : BourgainKalaiBoundedVarianceHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (𝓝 1) :=
  cor_gap_of_lemma3 (lemma3_of_bourgainKalai hBK) hε

end Anthony2026
