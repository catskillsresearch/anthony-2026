module

public import Anthony2026.ReedMullerExit
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

/-!
# Generalized Hamming Weights of Reed–Muller Codes (Pillar 4)

This module proves `PSZGenHammingWeightHypothesis` unconditionally, discharging Pillar 4 of
Martin Anthony, *Almost every Boolean function has central threshold degree*
(arXiv:2610.15057v2, 2026) and Pfister–Sprumont–Zémor (2025, arXiv:2501.05748v2, Corollary 10).

The proof has four self-contained parts:
1. **Footprint bound via colex leading monomials**: for any subcode `E ≤ RM(n, d)`,
   `|codeSupp E| ≥ |↑Δ(E)|` where `Δ(E)` is a family of `dim E` subsets of `Fin n` of size `≤ d`.
2. **Kruskal–Katona lower bound**: complementing `Δ(E)` to a family `G` of sets of size `≥ n - d`,
   pigeonholing to a single uniform layer `G_s`, and applying Mathlib's
   `Finset.kruskal_katona_lovasz_form` gives `|codeSupp E| ≥ 2^(m - 1)` where `m` is the largest
   integer with `m.choose s ≤ |G_s|`.
3. **Elementary Chernoff bound**: `Real.cosh θ ≤ Real.exp (θ ^ 2 / 2)` implies
   `M.choose s ≤ 2^M * exp(-(2s - M)^2 / (2M))`.
4. **Proof of `PSZGenHammingWeightHypothesis`**: combining (1)–(3) proves
   `d_j(RM(n, k)) ≥ j * n^(18/5)` for all sufficiently large `n`, `k ≤ n / 2`, and
   `1 ≤ j < 2^(n - 6 √(n log₂ n))`.
-/

open scoped BigOperators Classical FinsetFamily
open Filter Topology Finset

namespace Anthony2026

/-! ## Section 1: Colex Leading Monomials and the Footprint Bound -/

/-- Colex strict monotonicity under strict subset. -/
lemma toColex_lt_of_ssubset {n : ℕ} {A B : Finset (Fin n)} (h : A ⊂ B) :
    toColex A < toColex B := by
  rw [Colex.lt_iff_exists_forall_lt]
  simp only [ofColex_toColex]
  have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr h.not_subset
  refine ⟨(B \ A).max' hne, (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).1,
    (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).2, ?_⟩
  intro b hbA hbB
  exact absurd (h.1 hbA) hbB

/-- Multiplying by `x_i` strictly preserves colex order when `i ∉ S`. -/
lemma toColex_insert_lt_insert {n : ℕ} {T S : Finset (Fin n)} {i : Fin n}
    (hTS : toColex T < toColex S) (hiS : i ∉ S) :
    toColex (insert i T) < toColex (insert i S) := by
  by_cases hiT : i ∈ T
  · rw [Finset.insert_eq_of_mem hiT]
    exact hTS.trans (toColex_lt_of_ssubset (Finset.ssubset_insert hiS))
  · rw [Colex.lt_iff_exists_forall_lt] at hTS ⊢
    simp only [ofColex_toColex] at hTS ⊢
    obtain ⟨k, hkS, hkT, hagree⟩ := hTS
    refine ⟨k, Finset.mem_insert_of_mem hkS, ?_, ?_⟩
    · intro hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | h
      · exact hiS hkS
      · exact hkT h
    · intro a haT haS
      by_cases hai : a = i
      · subst hai; exact absurd (Finset.mem_insert_self a S) haS
      · exact hagree a (by simpa [hai] using haT) (fun h => haS (Finset.mem_insert_of_mem h))

/-- Product of `x_i` with `rmMonomial T` equals `rmMonomial (insert i T)`. -/
lemma mul_rmMonomial_eq_insert {n : ℕ} (i : Fin n) (T : Finset (Fin n)) (x : Fin n → Bool) :
    (if x i = true then (1 : ZMod 2) else 0) * rmMonomial T x = rmMonomial (insert i T) x := by
  unfold rmMonomial
  by_cases hxi : x i = true
  · by_cases hT : ∀ j ∈ T, x j = true
    · simp [hxi, hT]
    · have hnot : ¬ ∀ j ∈ insert i T, x j = true := fun hall =>
        hT (fun j hj => hall j (Finset.mem_insert_of_mem hj))
      simp [hxi, hT]
  · have hnot : ¬ ∀ j ∈ insert i T, x j = true := fun hall =>
      hxi (hall i (Finset.mem_insert_self i T))
    simp [hxi]

/-- Basis of all `2^n` multilinear indicator monomials on `Cube n`. -/
noncomputable def rmFullBasis (n : ℕ) : Module.Basis (Finset (Fin n)) (ZMod 2) ((Fin n → Bool) → ZMod 2) := by
  have hli : LinearIndependent (ZMod 2) (fun S : Finset (Fin n) => rmMonomial S) := by
    let e : Finset (Fin n) ≃ SubsetsLe n n :=
      { toFun := fun S => ⟨S, by simpa using Finset.card_le_univ S⟩
        invFun := fun S => S.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rmMonomial_linearIndependent n n).comp e e.injective
  have hcard : Fintype.card (Finset (Fin n)) = Module.finrank (ZMod 2) ((Fin n → Bool) → ZMod 2) := by
    simp [Module.finrank_fintype_fun_eq_card]
  exact basisOfLinearIndependentOfCardEqFinrank hli hcard

@[simp] lemma rmFullBasis_apply (n : ℕ) (S : Finset (Fin n)) :
    rmFullBasis n S = rmMonomial S := by
  simp [rmFullBasis]

/-- Coordinates of a Boolean function `f` in the multilinear monomial basis. -/
noncomputable def rmCoeff {n : ℕ} (f : (Fin n → Bool) → ZMod 2) (S : Finset (Fin n)) : ZMod 2 :=
  (rmFullBasis n).repr f S

lemma rmCoeff_sum {n : ℕ} (f : (Fin n → Bool) → ZMod 2) :
    f = ∑ S : Finset (Fin n), rmCoeff f S • rmMonomial S := by
  have h := (rmFullBasis n).sum_repr f
  simpa [rmCoeff, rmFullBasis_apply] using h.symm

lemma rmCoeff_eq_zero_of_mem_rmCode {n d : ℕ} {f : (Fin n → Bool) → ZMod 2}
    (hf : f ∈ rmCode n d) {S : Finset (Fin n)} (hS : d < S.card) :
    rmCoeff f S = 0 := by
  unfold rmCode at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T, rfl⟩
    have hne : T.1 ≠ S := fun h => by have := T.2; rw [h] at this; omega
    have hrepr : (rmFullBasis n).repr (rmMonomial T.1) = Finsupp.single T.1 1 := by
      rw [← rmFullBasis_apply n T.1, Module.Basis.repr_self]
    simp [rmCoeff, hrepr, hne]
  · simp [rmCoeff]
  · intro x y _ _ hx hy
    unfold rmCoeff at hx hy ⊢
    rw [map_add, add_apply, hx, hy, add_zero]
  · intro a x _ hx
    unfold rmCoeff at hx ⊢
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hx, mul_zero]

/-- Leading monomial of a nonzero function `f : Cube n → ZMod 2` in colex order. -/
noncomputable def leadingMonomial {n : ℕ} (f : (Fin n → Bool) → ZMod 2) (hf : f ≠ 0) :
    Finset (Fin n) :=
  let supp := Finset.univ.filter (fun S : Finset (Fin n) => rmCoeff f S ≠ 0)
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf
    rw [rmCoeff_sum f]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h0 : rmCoeff f S = 0 := by
      by_contra hne0
      have hmem : S ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne0⟩
      rw [hemp] at hmem; exact Finset.notMem_empty S hmem
    simp [h0]
  ofColex ((supp.image toColex).max' (hne.image _))

lemma rmCoeff_leadingMonomial_ne_zero {n : ℕ} (f : (Fin n → Bool) → ZMod 2) (hf : f ≠ 0) :
    rmCoeff f (leadingMonomial f hf) ≠ 0 := by
  unfold leadingMonomial
  dsimp only
  set supp := Finset.univ.filter (fun S : Finset (Fin n) => rmCoeff f S ≠ 0)
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf
    rw [rmCoeff_sum f]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h0 : rmCoeff f S = 0 := by
      by_contra hne0
      have hmem : S ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne0⟩
      rw [hemp] at hmem; exact Finset.notMem_empty S hmem
    simp [h0]
  have hmem := Finset.max'_mem (supp.image toColex) (hne.image _)
  rw [Finset.mem_image] at hmem
  obtain ⟨S, hS, hSeq⟩ := hmem
  rw [← hSeq, ofColex_toColex]
  exact (Finset.mem_filter.mp hS).2

lemma toColex_le_leadingMonomial {n : ℕ} {f : (Fin n → Bool) → ZMod 2} (hf : f ≠ 0)
    {S : Finset (Fin n)} (hS : rmCoeff f S ≠ 0) :
    toColex S ≤ toColex (leadingMonomial f hf) := by
  unfold leadingMonomial
  rw [toColex_ofColex]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))

lemma leadingMonomial_eq_of_coeff {n : ℕ} {f : (Fin n → Bool) → ZMod 2} (hf : f ≠ 0)
    {S : Finset (Fin n)} (hS : rmCoeff f S ≠ 0)
    (hmax : ∀ T, rmCoeff f T ≠ 0 → toColex T ≤ toColex S) :
    leadingMonomial f hf = S := by
  have h1 := toColex_le_leadingMonomial hf hS
  have h2 := hmax (leadingMonomial f hf) (rmCoeff_leadingMonomial_ne_zero f hf)
  exact toColex_inj.mp (le_antisymm h2 h1)

/-- Set of colex leading monomials of a subspace `E ≤ (Cube n → ZMod 2)`. -/
noncomputable def leadingMonomialSet {n : ℕ}
    (E : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => ∃ (f : (Fin n → Bool) → ZMod 2) (hf : f ≠ 0),
    f ∈ E ∧ leadingMonomial f hf = S)

/-- Key linear algebra lemma: `|leadingMonomialSet E| = finrank E`. -/
theorem card_leadingMonomialSet_eq_finrank {n : ℕ}
    (E : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) :
    (leadingMonomialSet E).card = Module.finrank (ZMod 2) E := by
  -- Induction on `dim E`? Even simpler: prove both `≤` and `≥`!
  apply le_antisymm
  · -- `|leadingMonomialSet E| ≤ finrank E`: pick one `f_S ∈ E` per `S ∈ leadingMonomialSet E`;
    -- vectors with distinct leading monomials are linearly independent!
    have hchoose : ∀ S : leadingMonomialSet E,
        ∃ f : E, ∃ hf : (f : (Fin n → Bool) → ZMod 2) ≠ 0, leadingMonomial f.1 hf = S.1 := by
      intro ⟨S, hS⟩
      obtain ⟨f, hf, hfE, hlm⟩ := (Finset.mem_filter.mp hS).2
      exact ⟨⟨f, hfE⟩, hf, hlm⟩
    choose v hv_ne hv_lm using hchoose
    have hli : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hnot0
      push Not at hnot0
      set supp := Finset.univ.filter (fun S : leadingMonomialSet E => c S ≠ 0)
      have hne : supp.Nonempty := by
        obtain ⟨S, hS⟩ := hnot0
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
      set M_colex := (supp.image (fun S : leadingMonomialSet E => toColex S.1)).max' (hne.image _)
      have hM_mem := Finset.max'_mem (supp.image (fun S : leadingMonomialSet E => toColex S.1))
        (hne.image _)
      rw [Finset.mem_image] at hM_mem
      obtain ⟨S₀, hS₀, hS₀_eq⟩ := hM_mem
      have hcS₀ : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀).2
      have hsum_val : (∑ S : leadingMonomialSet E, c S • (v S).1) = 0 := by
        have := congrArg Subtype.val hc
        simpa using this
      have hcoeff0 : rmCoeff (∑ S : leadingMonomialSet E, c S • (v S).1) S₀.1 = 0 := by
        rw [hsum_val]; simp [rmCoeff]
      have hcoeff_sum : rmCoeff (∑ S : leadingMonomialSet E, c S • (v S).1) S₀.1 =
          c S₀ * rmCoeff (v S₀).1 S₀.1 := by
        unfold rmCoeff
        rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
        simp only [FunLike.evalAddMonoidHom_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single S₀]
        · intro S _ hneS
          by_cases hcS : c S = 0
          · simp [hcS]
          · have hle : toColex S.1 ≤ toColex S₀.1 := by
              rw [hS₀_eq]
              exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun S : leadingMonomialSet E => toColex S.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩))
            have hlt : toColex S.1 < toColex S₀.1 :=
              lt_of_le_of_ne hle fun h => hneS (Subtype.ext (toColex_inj.mp h))
            have h0 : rmCoeff (v S).1 S₀.1 = 0 := by
              by_contra hne0
              have hle2 := toColex_le_leadingMonomial (hv_ne S) hne0
              rw [hv_lm S] at hle2
              exact not_lt.mpr hle2 hlt
            unfold rmCoeff at h0
            simp [h0]
        · intro h; exact absurd (Finset.mem_univ S₀) h
      rw [hcoeff_sum] at hcoeff0
      have hlm0 : rmCoeff (v S₀).1 S₀.1 ≠ 0 := by
        rw [← hv_lm S₀]; exact rmCoeff_leadingMonomial_ne_zero _ (hv_ne S₀)
      exact mul_ne_zero hcS₀ hlm0 hcoeff0
    have hle := LinearIndependent.fintype_card_le_finrank hli
    simpa using hle
  · -- `finrank E ≤ |leadingMonomialSet E|`: the projection `E → (leadingMonomialSet E → ZMod 2)`
    -- sending `f ↦ (S ↦ rmCoeff f S)` is injective!
    let proj : E →ₗ[ZMod 2] (leadingMonomialSet E → ZMod 2) :=
      { toFun := fun f S => rmCoeff f.1 S.1
        map_add' := fun _ _ => by ext S; simp [rmCoeff]
        map_smul' := fun _ _ => by ext S; simp [rmCoeff] }
    have hinj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      by_contra hne
      have hf1 : f.1 ≠ 0 := fun h => hne (Subtype.ext h)
      have hlm_mem : leadingMonomial f.1 hf1 ∈ leadingMonomialSet E :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.1, hf1, f.2, rfl⟩
      have h0 : rmCoeff f.1 (leadingMonomial f.1 hf1) = 0 :=
        congrFun hf ⟨leadingMonomial f.1 hf1, hlm_mem⟩
      exact rmCoeff_leadingMonomial_ne_zero f.1 hf1 h0
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fintype_fun_eq_card] using hle

/-- If `f` vanishes outside `codeSupp E`, so does `x_i * f`, and its leading monomial is
    `insert i (leadingMonomial f)` whenever `i ∉ leadingMonomial f`. -/
lemma leadingMonomial_mul_coord {n : ℕ} {f : (Fin n → Bool) → ZMod 2} (hf : f ≠ 0)
    {i : Fin n} (hi : i ∉ leadingMonomial f hf) :
    let g : (Fin n → Bool) → ZMod 2 := fun x => (if x i = true then (1 : ZMod 2) else 0) * f x
    ∃ hg : g ≠ 0, leadingMonomial g hg = insert i (leadingMonomial f hf) := by
  intro g
  set S₀ := leadingMonomial f hf
  -- Expand `g` in the monomial basis
  have hg_exp : g = ∑ T : Finset (Fin n), rmCoeff f T • rmMonomial (insert i T) := by
    ext x
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [rmCoeff_sum f]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_rmMonomial_eq_insert i T x]; ring
  have hg_coeff : ∀ U : Finset (Fin n),
      rmCoeff g U = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => insert i T = U),
        rmCoeff f T := by
    intro U
    rw [hg_exp]
    rw [rmCoeff, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
    simp only [FunLike.evalAddMonoidHom_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hrepr : (rmFullBasis n).repr (rmMonomial (insert i T)) = Finsupp.single (insert i T) 1 := by
      rw [← rmFullBasis_apply n (insert i T), Module.Basis.repr_self]
    rw [hrepr]
    by_cases h : insert i T = U
    · subst h; simp
    · simp [h]
  -- Coefficient of `insert i S₀` in `g` is `rmCoeff f S₀ ≠ 0`!
  have hcoeff_S₀ : rmCoeff g (insert i S₀) ≠ 0 := by
    rw [hg_coeff]
    have hfilt : Finset.univ.filter (fun T : Finset (Fin n) => insert i T = insert i S₀) =
        {S₀, insert i S₀} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        by_cases hiT : i ∈ T
        · right; rwa [Finset.insert_eq_of_mem hiT] at h
        · left
          have := congrArg (fun A => A.erase i) h
          simpa [Finset.erase_insert hiT, Finset.erase_insert hi] using this
      · rintro (rfl | rfl)
        · rfl
        · simp
    have hne_pair : S₀ ≠ insert i S₀ := fun h => hi (h.symm ▸ Finset.mem_insert_self i S₀)
    rw [hfilt, Finset.sum_pair hne_pair]
    have hzero : rmCoeff f (insert i S₀) = 0 := by
      by_contra hne0
      have hle := toColex_le_leadingMonomial hf hne0
      have hlt : toColex S₀ < toColex (insert i S₀) :=
        toColex_lt_of_ssubset (Finset.ssubset_insert hi)
      exact not_lt.mpr hle hlt
    rw [hzero, add_zero]
    exact rmCoeff_leadingMonomial_ne_zero f hf
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0] at hcoeff_S₀; simp [rmCoeff] at hcoeff_S₀
  refine ⟨hg_ne, leadingMonomial_eq_of_coeff hg_ne hcoeff_S₀ ?_⟩
  intro U hU
  rw [hg_coeff] at hU
  have hex : ∃ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => insert i T = U), rmCoeff f T ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hU (Finset.sum_eq_zero hall)
  obtain ⟨T, hT, hcT⟩ := hex
  have hTU : insert i T = U := (Finset.mem_filter.mp hT).2
  rw [← hTU]
  have hle := toColex_le_leadingMonomial hf hcT
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [toColex_inj.mp heq]
  · exact (toColex_insert_lt_insert hlt hi).le

/-- **Footprint bound**: for any subcode `E ≤ RM(n, d)`, there is a family `F` of `dim E`
    subsets of `Fin n`, each of cardinality `≤ d`, whose upward closure has cardinality
    `≤ |codeSupp E|`. -/
theorem exists_family_upward_le_codeSupp {n d : ℕ}
    {E : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)} (hE : E ≤ rmCode n d) :
    ∃ F : Finset (Finset (Fin n)),
      F.card = Module.finrank (ZMod 2) E ∧
      (∀ S ∈ F, S.card ≤ d) ∧
      (Finset.univ.filter (fun T : Finset (Fin n) => ∃ S ∈ F, S ⊆ T)).card ≤ (codeSupp E).card := by
  -- Define the ideal `I = {f | ∀ x ∉ codeSupp E, f x = 0}`
  let I : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) := erasureSubcode ⊤ (codeSupp E)
  have hEI : E ≤ I := fun w hw => ⟨Submodule.mem_top, fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, w, hw, hx⟩⟩
  have hdimI : Module.finrank (ZMod 2) I = (codeSupp E).card := by
    let eI : I ≃ₗ[ZMod 2] ({x // x ∈ codeSupp E} → ZMod 2) :=
      { toFun := fun f x => f.1 x.1
        invFun := fun g => ⟨fun x => if hx : x ∈ codeSupp E then g ⟨x, hx⟩ else 0,
          Submodule.mem_top, fun x hx => by by_contra hnot; exact hx (by simp [hnot])⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by
          apply Subtype.ext; ext x
          by_cases hx : x ∈ codeSupp E
          · simp [hx]
          · simp only [hx, ↓reduceDIte]
            by_contra hne; exact hx (f.2.2 x (Ne.symm hne))
        right_inv := fun g => by ext x; simp [x.2] }
    rw [eI.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  -- `leadingMonomialSet I` is upward-closed under `⊆`
  have hupI : ∀ S ∈ leadingMonomialSet I, ∀ T : Finset (Fin n), S ⊆ T → T ∈ leadingMonomialSet I := by
    intro S hS T hST
    induction hdiff : (T \ S).card generalizing S with
    | zero =>
      have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      rwa [Finset.Subset.antisymm hST hsub] at hS
    | succ k ih =>
      have hne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨f, hf, hfI, hlm⟩ := (Finset.mem_filter.mp hS).2
      have hi' : i ∉ leadingMonomial f hf := hlm ▸ hiS
      obtain ⟨hg, hlm_g⟩ := leadingMonomial_mul_coord hf hi'
      have hgI : (fun x => (if x i = true then (1 : ZMod 2) else 0) * f x) ∈ I :=
        ⟨Submodule.mem_top, fun x hx => hfI.2 x (fun h0 => hx (by simp [h0]))⟩
      have hins_mem : insert i S ∈ leadingMonomialSet I :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hg, hgI, hlm ▸ hlm_g⟩
      have hins_sub : insert i S ⊆ T := Finset.insert_subset hiT hST
      have hcard_dec : (T \ insert i S).card = k := by
        have heq : T \ insert i S = (T \ S).erase i := by ext x; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
        rw [heq, Finset.card_erase_of_mem hi, hdiff]; omega
      exact ih (insert i S) hins_mem hins_sub hcard_dec
  refine ⟨leadingMonomialSet E, card_leadingMonomialSet_eq_finrank E, ?_, ?_⟩
  · intro S hS
    obtain ⟨f, hf, hfE, rfl⟩ := (Finset.mem_filter.mp hS).2
    by_contra hgt
    push Not at hgt
    exact rmCoeff_leadingMonomial_ne_zero f hf (rmCoeff_eq_zero_of_mem_rmCode (hE hfE) hgt)
  · rw [← hdimI, ← card_leadingMonomialSet_eq_finrank I]
    refine Finset.card_le_card fun T hT => ?_
    obtain ⟨S, hS, hST⟩ := (Finset.mem_filter.mp hT).2
    have hSI : S ∈ leadingMonomialSet I := by
      obtain ⟨f, hf, hfE, hlm⟩ := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hEI hfE, hlm⟩
    exact hupI S hSI T hST

/-! ## Section 2: Elementary Chernoff Bound `C(M, s) ≤ 2^M * exp(-(2s - M)^2 / (2M))` -/

/-- `Real.cosh θ ≤ Real.exp (θ^2 / 2)` for all `θ : ℝ`. -/
lemma cosh_le_exp_half_sq (θ : ℝ) : Real.cosh θ ≤ Real.exp (θ ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_or_gt 0 θ with h | h
    · exact hnonneg θ h
    · have := hnonneg (-θ) (by linarith)
      simpa [Real.cosh_neg] using this
  intro x hx
  -- First show `Real.sinh t ≤ t * Real.cosh t` for `t ≥ 0`
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let k : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hk_deriv : ∀ u : ℝ, HasDerivAt k (u * Real.sinh u) u := by
      intro u
      have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)
      have h2 := h1.sub (Real.hasDerivAt_sinh u)
      convert h2 using 1; ring
    have hmono : MonotoneOn k (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hk_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hk_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          rw [(hk_deriv u).deriv]
          exact mul_nonneg (le_of_lt hu) (Real.sinh_nonneg_iff.mpr (le_of_lt hu)))
    have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simp only [k, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  -- Now show `f(u) = exp(-(u^2 / 2)) * cosh u` is antitone on `[0, ∞)`
  let f : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hf_deriv : ∀ u : ℝ,
      HasDerivAt f (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-u) u := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert (hp.div_const 2).neg using 1; ring
    have h2 := (h1.exp).mul (Real.hasDerivAt_cosh u)
    convert h2 using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        rw [(hf_deriv u).deriv]
        have hle := hsinh_le u (le_of_lt hu)
        have hexp : 0 ≤ Real.exp (-(u ^ 2 / 2)) := (Real.exp_pos _).le
        nlinarith)
  have hfx : f x ≤ f 0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [f, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hfx
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have h1 : Real.exp (-(x ^ 2 / 2)) * Real.cosh x ≤ Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; exact hfx
  exact le_of_mul_le_mul_left h1 (Real.exp_pos _)

/-- Chernoff bound on a single binomial coefficient:
    `C(M, s) ≤ 2^M * exp(-(2s - M)^2 / (2M))` for `1 ≤ M` and `s ≤ M`. -/
lemma choose_le_two_pow_mul_exp {M s : ℕ} (hM : 1 ≤ M) (hs : s ≤ M) :
    (Nat.choose M s : ℝ) ≤
      (2 : ℝ) ^ M * Real.exp (-(((2 * (s : ℝ) - (M : ℝ)) ^ 2) / (2 * (M : ℝ)))) := by
  set θ : ℝ := (2 * (s : ℝ) - (M : ℝ)) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- `C(M, s) * exp(θ * s) * exp(-θ * (M - s)) ≤ (exp θ + exp (-θ))^M`
  have hterm : (Nat.choose M s : ℝ) * Real.exp (θ * (2 * (s : ℝ) - (M : ℝ))) ≤
      (Real.exp θ + Real.exp (-θ)) ^ M := by
    rw [add_pow]
    have hs_mem : s ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun j => Real.exp θ ^ j * Real.exp (-θ) ^ (M - j) * (Nat.choose M j : ℝ))
      (fun j _ => by positivity) hs_mem
    refine le_trans ?_ hle
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, mul_comm _ (Nat.choose M s : ℝ)]
    have hsub : ((M - s : ℕ) : ℝ) = (M : ℝ) - (s : ℝ) := Nat.cast_sub hs
    have heq : θ * (2 * (s : ℝ) - (M : ℝ)) = (s : ℝ) * θ + ((M - s : ℕ) : ℝ) * -θ := by
      rw [hsub]; ring
    rw [heq]
  have hcosh : Real.exp θ + Real.exp (-θ) ≤ 2 * Real.exp (θ ^ 2 / 2) := by
    have h := cosh_le_exp_half_sq θ
    rw [Real.cosh_eq] at h
    linarith
  have hpow : (Real.exp θ + Real.exp (-θ)) ^ M ≤ (2 : ℝ) ^ M * Real.exp ((M : ℝ) * (θ ^ 2 / 2)) := by
    calc (Real.exp θ + Real.exp (-θ)) ^ M
        ≤ (2 * Real.exp (θ ^ 2 / 2)) ^ M := pow_le_pow_left₀ (by positivity) hcosh M
      _ = (2 : ℝ) ^ M * Real.exp (θ ^ 2 / 2) ^ M := mul_pow _ _ _
      _ = (2 : ℝ) ^ M * Real.exp ((M : ℝ) * (θ ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]
  have hcomb := hterm.trans hpow
  have hexp_pos : 0 < Real.exp (θ * (2 * (s : ℝ) - (M : ℝ))) := Real.exp_pos _
  rw [← mul_le_mul_iff_left₀ hexp_pos, mul_assoc, ← Real.exp_add]
  refine hcomb.trans_eq ?_
  congr 2
  dsimp [θ]
  field_simp
  ring

/-! ## Section 3: Kruskal–Katona + Chernoff Proof of `PSZGenHammingWeightHypothesis` -/

/-- Upper-half binomial sum is at least `2^(m - 1)` whenever `m ≤ 2 * s`. -/
lemma sum_choose_ge_two_pow_sub_one {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ 2 * s) :
    2 ^ (m - 1) ≤ ∑ j ∈ Finset.range (s + 1), Nat.choose m j := by
  by_cases hsm : m ≤ s
  · have hsub : Finset.range (m + 1) ⊆ Finset.range (s + 1) := Finset.range_mono (by omega)
    have hsum : 2 ^ m = ∑ j ∈ Finset.range (m + 1), Nat.choose m j := (Nat.sum_range_choose m).symm
    have h1 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h1.trans (hsum.le.trans (Finset.sum_le_sum_of_subset hsub))
  · have hlt : s < m := by omega
    have hsum := Nat.sum_range_choose m
    have hsplit : ∑ j ∈ Finset.range (m + 1), Nat.choose m j =
        (∑ j ∈ Finset.range (s + 1), Nat.choose m j) +
        ∑ j ∈ Finset.Ico (s + 1) (m + 1), Nat.choose m j :=
      (Finset.sum_range_add_sum_Ico _ (by omega : s + 1 ≤ m + 1)).symm
    have hsym : ∑ j ∈ Finset.Ico (s + 1) (m + 1), Nat.choose m j ≤
        ∑ j ∈ Finset.range (s + 1), Nat.choose m j := by
      have heq : ∑ j ∈ Finset.Ico (s + 1) (m + 1), Nat.choose m j =
          ∑ i ∈ Finset.range (m - s), Nat.choose m i := by
        refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨m - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact (Nat.choose_symm (by omega : j ≤ m)).symm
      rw [heq]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have h2 : 2 * 2 ^ (m - 1) = 2 ^ m := by
      cases hm' : m with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    omega

set_option maxHeartbeats 800000 in
/-- **Unconditional Proof of Pillar 4 (`PSZGenHammingWeightHypothesis`)**:
    For all sufficiently large `n`, every `k ≤ n / 2`, and every
    `1 ≤ j < 2^(n - 6 √(n log₂ n))`, we have
    `j * n^(18/5) ≤ d_j(RM(n, k))`. -/
theorem pszGenHammingWeight : PSZGenHammingWeightHypothesis := by
  -- Eventual analytic bounds on `n`
  have hev1 : ∀ᶠ n : ℕ in atTop,
      (18 / 5 : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) - 1 := by
    have hrat : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
      simp only [zero_div] at h2
      refine h2.congr' (Filter.Eventually.of_forall fun n => by dsimp only [Function.comp_apply]; unfold Real.logb; ring)
    have hsq : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * (Real.log (n : ℝ) / Real.log 2))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (Real.log_pos (by norm_num))))
    have hev_r := hrat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
    have hev_s := hsq.eventually (Filter.eventually_ge_atTop (10 : ℝ))
    filter_upwards [hev_r, hev_s, Filter.eventually_ge_atTop 16] with n hr hs hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hlogb_eq : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
    have h1 : Real.logb 2 (n : ℝ) < (n : ℝ) / 100 := by
      have := (div_lt_iff₀ hnpos).mp hr; linarith
    have h2 : (18 / 5 : ℝ) * Real.logb 2 (n : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hsq1 : ((18 / 5 : ℝ) * Real.logb 2 (n : ℝ)) ^ 2 ≤
          ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hnpos.le hlogb_nn)]
        nlinarith
      exact le_of_sq_le_sq hsq1 (by positivity)
    have h3 : (10 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by simpa [hlogb_eq] using hs
    linarith
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) * (n + 1 : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) ≤
        Real.exp ((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 64] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogb_ge : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      unfold Real.logb
      exact le_div_iff₀ hlog2_pos |>.mpr (by nlinarith)
    have hexp_ge : 8 * Real.log (n : ℝ) ≤
        (4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hnpos.le (le_trans hlogn_pos.le hlogb_ge))]
      have : (4 : ℝ) ^ 2 * ((n : ℝ) * Real.logb 2 (n : ℝ)) / (2 * (n : ℝ)) = 8 * Real.logb 2 (n : ℝ) := by
        field_simp; ring
      rw [this]; linarith
    have h8 : (n : ℝ) ^ (8 : ℝ) ≤
        Real.exp ((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ))]
      exact Real.exp_le_exp.mpr hexp_ge
    have hpoly : 4 * ((n : ℝ) + 1) * (n : ℝ) ^ ((18 : ℝ) / 5) ≤ (n : ℝ) ^ (8 : ℝ) := by
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 4 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ (2 : ℝ) := by
        rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by norm_cast; ring]
        nlinarith
      have h2 : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) = (n : ℝ) ^ ((28 : ℝ) / 5) := by
        rw [← Real.rpow_add hnpos]; congr 1; norm_num
      have h3 : (n : ℝ) ^ ((28 : ℝ) / 5) ≤ (n : ℝ) ^ (8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc 4 * ((n : ℝ) + 1) * (n : ℝ) ^ ((18 : ℝ) / 5)
          ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) := by gcongr
        _ = (n : ℝ) ^ ((28 : ℝ) / 5) := h2
        _ ≤ (n : ℝ) ^ (8 : ℝ) := h3
    exact hpoly.trans h8
  filter_upwards [hev1, hev2, Filter.eventually_ge_atTop 64] with n h1 h2 hn64 k hk j hj1 hjdim hjlt
  -- First construct a subcode `E₀ ≤ rmCode n k` of dimension `j` so the `sInf` set is nonempty
  have hnonempty : {m : ℕ | ∃ E ≤ rmCode n k, Module.finrank (ZMod 2) E = j ∧ (codeSupp E).card = m}.Nonempty := by
    let b := Module.finBasis (ZMod 2) (rmCode n k)
    let S : Finset (Fin (Module.finrank (ZMod 2) (rmCode n k))) :=
      Finset.univ.filter (fun i => i.val < j)
    let E₀ : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) :=
      Submodule.map (rmCode n k).subtype (Submodule.span (ZMod 2) (b '' (S : Set _)))
    have hE₀_le : E₀ ≤ rmCode n k := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    have hScard : S.card = j := by
      have hbij : S.card = (Finset.range j).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, lt_of_lt_of_le hm hjdim⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hdimE₀ : Module.finrank (ZMod 2) E₀ = j := by
      have hli : LinearIndependent (ZMod 2) (fun i : S => b i.1) :=
        b.linearIndependent.comp (fun i : S => i.1) Subtype.val_injective
      have hrange : Set.range (fun i : S => b i.1) = b '' (S : Set _) := by
        ext x; simp
      rw [Submodule.finrank_map_subtype_eq, ← hrange, finrank_span_eq_card hli, Fintype.card_coe, hScard]
    exact ⟨(codeSupp E₀).card, E₀, hE₀_le, hdimE₀, rfl⟩
  -- It suffices to prove `j * n^(18/5) ≤ |codeSupp E|` for every `E ≤ rmCode n k` with `dim E = j`
  have hmain : ∀ E ≤ rmCode n k, Module.finrank (ZMod 2) E = j →
      (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) ≤ ((codeSupp E).card : ℝ) := by
    intro E hEC hdimE
    -- Step 1: Footprint bound -> family `F` of `j` sets of size `≤ k` with `|↑F| ≤ |codeSupp E|`
    obtain ⟨F, hFcard, hFsize, hFup⟩ := exists_family_upward_le_codeSupp hEC
    rw [hdimE] at hFcard
    -- Step 2: Complement `G = {univ \ S | S ∈ F}`: size `j`, all sets have size `≥ n - k`, `|↓G| = |↑F|`
    let myCompl : Finset (Fin n) → Finset (Fin n) := fun S => Finset.univ \ S
    have hmyCompl_inv : ∀ S, myCompl (myCompl S) = S := fun S => by ext i; simp [myCompl]
    have hmyCompl_inj : Function.Injective myCompl := fun S₁ S₂ h => by
      have := congrArg myCompl h; simpa [hmyCompl_inv] using this
    let G : Finset (Finset (Fin n)) := F.image myCompl
    have hGcard : G.card = j := by rw [Finset.card_image_of_injective _ hmyCompl_inj, hFcard]
    have hGsize : ∀ A ∈ G, n - k ≤ A.card := by
      intro A hA
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
      have hSk := hFsize S hS
      have hcard : (myCompl S).card = n - S.card := by
        simp [myCompl, Finset.card_sdiff]
      omega
    have hGdown : (Finset.univ.filter (fun B : Finset (Fin n) => ∃ A ∈ G, B ⊆ A)).card ≤
        (codeSupp E).card := by
      have heq : (Finset.univ.filter (fun B : Finset (Fin n) => ∃ A ∈ G, B ⊆ A)).card =
          (Finset.univ.filter (fun T : Finset (Fin n) => ∃ S ∈ F, S ⊆ T)).card := by
        refine Finset.card_bij (fun B _ => myCompl B) ?_ ?_ ?_
        · intro B hB
          obtain ⟨A, hA, hBA⟩ := (Finset.mem_filter.mp hB).2
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, ?_⟩
          intro i hiS
          have hiA : i ∉ myCompl S := by simp [myCompl, hiS]
          have hiB : i ∉ B := fun h => hiA (hBA h)
          simp [myCompl, hiB]
        · intro B₁ _ B₂ _ h; exact hmyCompl_inj h
        · intro T hT
          obtain ⟨S, hS, hST⟩ := (Finset.mem_filter.mp hT).2
          refine ⟨myCompl T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, myCompl S,
            Finset.mem_image_of_mem _ hS, ?_⟩, hmyCompl_inv T⟩
          intro i hi
          have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
          have hiS : i ∉ S := fun h => hiT (hST h)
          simp [myCompl, hiS]
      exact heq.le.trans hFup
    -- Step 3: Pigeonhole to a single uniform layer `G_s = G.filter (fun A => A.card = s)`
    have hsum_layers : ∑ s ∈ Finset.Icc (n - k) n, (G.filter (fun A => A.card = s)).card = j := by
      rw [← hGcard]
      have := Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := G)
        (t := Finset.Icc (n - k) n) (fun A hA => Finset.mem_Icc.mpr ⟨hGsize A hA, by simpa using Finset.card_le_univ A⟩)
      exact this.symm
    have hex_s : ∃ s ∈ Finset.Icc (n - k) n,
        j ≤ (n + 1) * (G.filter (fun A => A.card = s)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ s ∈ Finset.Icc (n - k) n, (n + 1) * (G.filter (fun A => A.card = s)).card <
          ∑ _s ∈ Finset.Icc (n - k) n, j :=
        Finset.sum_lt_sum_of_nonempty ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ hall
      rw [← Finset.mul_sum, hsum_layers, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hlt
      have hle_len : n + 1 - (n - k) ≤ n + 1 := by omega
      have h1 : (n + 1 - (n - k)) * j ≤ (n + 1) * j := Nat.mul_le_mul_right j hle_len
      omega
    obtain ⟨s, hsIcc, hGs_lb⟩ := hex_s
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hsIcc
    set Gs := G.filter (fun A => A.card = s)
    have hGs_pos : 1 ≤ Gs.card := by
      by_contra h0; push Not at h0
      have : Gs.card = 0 := by omega
      rw [this, mul_zero] at hGs_lb; omega
    -- Step 4: Choose largest `m ∈ [s, n]` with `m.choose s ≤ Gs.card`
    let Mset := (Finset.Icc s n).filter (fun m => m.choose s ≤ Gs.card)
    have hMne : Mset.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hs_hi⟩, by
      rw [Nat.choose_self]; exact hGs_pos⟩⟩
    let m := Mset.max' hMne
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem Mset hMne)
    have hm_ge_s : s ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
    have hm_le_n : m ≤ n := (Finset.mem_Icc.mp hm_mem.1).2
    have hm_cho : m.choose s ≤ Gs.card := hm_mem.2
    -- Step 5: Apply Mathlib's `Finset.kruskal_katona_lovasz_form` to get `|↓G| ≥ 2^(m - 1)`
    have hGs_sized : (Gs : Set (Finset (Fin n))).Sized s := by
      intro A hA; exact (Finset.mem_filter.mp hA).2
    have hkk_sum : ∑ i ∈ Finset.range (s + 1), m.choose (s - i) ≤
        (Finset.univ.filter (fun B : Finset (Fin n) => ∃ A ∈ G, B ⊆ A)).card := by
      let downG := Finset.univ.filter (fun B : Finset (Fin n) => ∃ A ∈ G, B ⊆ A)
      have hdisj_sum : ∑ i ∈ Finset.range (s + 1), (∂^[i] Gs).card ≤ downG.card := by
        have hcard_bi : (Finset.biUnion (Finset.range (s + 1)) (fun i => ∂^[i] Gs)).card =
            ∑ i ∈ Finset.range (s + 1), (∂^[i] Gs).card := by
          refine Finset.card_biUnion fun i₁ hi₁ i₂ hi₂ hne => ?_
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro B hB1 hB2
          have hc1 : B.card = s - i₁ := hGs_sized.shadow_iterate (Finset.mem_coe.mpr hB1)
          have hc2 : B.card = s - i₂ := hGs_sized.shadow_iterate (Finset.mem_coe.mpr hB2)
          simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
          omega
        rw [← hcard_bi]
        refine Finset.card_le_card fun B hB => ?_
        obtain ⟨i, hi, hBi⟩ := Finset.mem_biUnion.mp hB
        rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hBi
        obtain ⟨A, hA, hBA, _⟩ := hBi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ B, A, (Finset.mem_filter.mp hA).1, hBA⟩
      refine (Finset.sum_le_sum fun i hi => ?_).trans hdisj_sum
      rw [Finset.mem_range] at hi
      exact Finset.kruskal_katona_lovasz_form (by omega) hm_ge_s hm_le_n hGs_sized hm_cho
    have hsum_rev : ∑ i ∈ Finset.range (s + 1), m.choose (s - i) =
        ∑ r ∈ Finset.range (s + 1), m.choose r := by
      refine Finset.sum_bij (fun i _ => s - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨s - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have h2s : m ≤ 2 * s := by omega
    have hm1 : 1 ≤ m := by omega
    have hsupp_ge : (2 : ℝ) ^ (m - 1) ≤ ((codeSupp E).card : ℝ) := by
      have hnat : 2 ^ (m - 1) ≤ (codeSupp E).card :=
        (sum_choose_ge_two_pow_sub_one hm1 h2s).trans ((hsum_rev ▸ hkk_sum).trans hGdown)
      exact_mod_cast hnat
    -- Step 6: Split on `m ≥ n - 5 √(n log₂ n)` vs `m < n - 5 √(n log₂ n)`
    by_cases hcase : (n : ℝ) - 5 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (m : ℝ)
    · -- Case 1: `m` is large, so `2^(m - 1) ≥ j * n^(18/5)` directly!
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) - 5 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) - 1) ≤
          (2 : ℝ) ^ (m - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (m - 1), Nat.cast_sub hm1, Nat.cast_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hn18_eq : (n : ℝ) ^ ((18 : ℝ) / 5) = (2 : ℝ) ^ ((18 / 5 : ℝ) * Real.logb 2 (n : ℝ)) := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; unfold Real.logb
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        field_simp
      calc (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5)
          ≤ (2 : ℝ) ^ ((n : ℝ) - 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) *
              (2 : ℝ) ^ ((18 / 5 : ℝ) * Real.logb 2 (n : ℝ)) := by
            rw [← hn18_eq]; exact mul_le_mul_of_nonneg_right hjlt.le (by positivity)
        _ = (2 : ℝ) ^ (((n : ℝ) - 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) +
              (18 / 5 : ℝ) * Real.logb 2 (n : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) - 5 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (2 : ℝ) ^ (m - 1) := hpow_le
        _ ≤ ((codeSupp E).card : ℝ) := hsupp_ge
    · -- Case 2: `m < n - 5 √(n log₂ n)`, so `m < n` and `Gs.card < (m + 1).choose s`!
      push Not at hcase
      have hsq_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
        have h40 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        have hlogb : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; linarith
        exact Real.sqrt_pos.mpr (by nlinarith)
      have hm_lt_n : m < n := by
        have : (m : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      have hGs_lt : Gs.card < (m + 1).choose s := by
        by_contra hge; push Not at hge
        have hmem : m + 1 ∈ Mset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
        have hle := Finset.le_max' Mset (m + 1) hmem
        omega
      have hj_le_cho : (j : ℝ) ≤ ((n + 1 : ℝ)) * ((m + 1).choose s : ℝ) := by
        have hnat : j ≤ (n + 1) * (m + 1).choose s :=
          hGs_lb.trans (Nat.mul_le_mul_left (n + 1) hGs_lt.le)
        exact_mod_cast hnat
      -- Chernoff bound on `(m + 1).choose s`
      have hcher := choose_le_two_pow_mul_exp (M := m + 1) (s := s) (by omega) (by omega)
      have h2s_sub : 4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          2 * (s : ℝ) - ((m + 1 : ℕ) : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
          have h40 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
          have hlogb : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; linarith
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        have h2sn : (n : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * s)
        push_cast; linarith
      have hexp_le : Real.exp (-(((2 * (s : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) / (2 * ((m + 1 : ℕ) : ℝ)))) ≤
          Real.exp (-((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ)))) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hm1_le_n : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
        have hsq_le : (4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 ≤
            (2 * (s : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2s_sub 2
        calc (4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ))
            ≤ (2 * (s : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 / (2 * (n : ℝ)) :=
              div_le_div_of_nonneg_right hsq_le (by positivity)
          _ ≤ (2 * (s : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hj_ub : (j : ℝ) ≤
          ((n + 1 : ℝ)) * (2 : ℝ) ^ (m + 1) *
            Real.exp (-((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ)))) := by
        calc (j : ℝ) ≤ ((n + 1 : ℝ)) * ((m + 1).choose s : ℝ) := hj_le_cho
          _ ≤ ((n + 1 : ℝ)) * ((2 : ℝ) ^ (m + 1) *
                Real.exp (-(((2 * (s : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) / (2 * ((m + 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_left hcher (by positivity)
          _ ≤ ((n + 1 : ℝ)) * ((2 : ℝ) ^ (m + 1) *
                Real.exp (-((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
          _ = ((n + 1 : ℝ)) * (2 : ℝ) ^ (m + 1) *
                Real.exp (-((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ)))) := by
              ring
      have h2m_rel : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
        have h1 : m + 1 = (m - 1) + 2 := by omega
        rw [h1, pow_add]; norm_num; ring
      have hprod_le : (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) ≤ (2 : ℝ) ^ (m - 1) := by
        set E_exp := Real.exp ((4 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 / (2 * (n : ℝ)))
        have hE_pos : 0 < E_exp := Real.exp_pos _
        have hj_ub' : (j : ℝ) * E_exp ≤ 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ (m - 1) := by
          have hmul := mul_le_mul_of_nonneg_right hj_ub hE_pos.le
          rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
            h2m_rel] at hmul
          linarith
        have hcomb : (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) * E_exp ≤ (2 : ℝ) ^ (m - 1) * E_exp := by
          calc (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) * E_exp
              = ((j : ℝ) * E_exp) * (n : ℝ) ^ ((18 : ℝ) / 5) := by ring
            _ ≤ (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ (m - 1)) * (n : ℝ) ^ ((18 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right hj_ub' (by positivity)
            _ = (2 : ℝ) ^ (m - 1) * (4 * ((n : ℝ) + 1) * (n : ℝ) ^ ((18 : ℝ) / 5)) := by ring
            _ ≤ (2 : ℝ) ^ (m - 1) * E_exp :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        exact le_of_mul_le_mul_right hcomb hE_pos
      exact hprod_le.trans hsupp_ge
  -- Conclude via `Nat.sInf_mem` on the nonempty set
  have hmem := Nat.sInf_mem hnonempty
  obtain ⟨E, hEC, hdimE, hcardE⟩ := hmem
  change (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) ≤ ((sInf _ : ℕ) : ℝ)
  rw [← hcardE]
  exact hmain E hEC hdimE

/-- **Reduction of `ThresholdDegreeUpperHalfCeilHypothesis` to `Lemma3BourgainKalaiHypothesis` alone**:
    Pillar 4 (`PSZGenHammingWeightHypothesis`) is now unconditionally proved! -/
theorem upperHalfCeil_of_lemma3 (hL3 : Lemma3BourgainKalaiHypothesis) :
    ThresholdDegreeUpperHalfCeilHypothesis :=
  upperHalfCeil_of_lemma3_and_psz hL3 pszGenHammingWeight

/-- **Two-sided Corollary 1.1 reduced to `Lemma3BourgainKalaiHypothesis` alone**. -/
theorem cor_gap_of_lemma3 (hL3 : Lemma3BourgainKalaiHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  cor_gap_of_lemma3_and_psz hL3 pszGenHammingWeight hε

end Anthony2026
