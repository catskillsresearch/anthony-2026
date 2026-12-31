module

public import Anthony2026.BooleanCube
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Concentration About the Median (Section 4)

Formalizes Section 4 of Martin Anthony (2026),
*How many Fourier levels determine a random Boolean function?* (arXiv:2612.47375v1):
- Opposite-face restrictions `f_+, f_-` of a Boolean function of `n + 1` variables.
- Fourier coefficient identities on opposite faces.
- **Lemma 4.1** (`lem:faces`): `d_max ≤ D_B(f) ≤ d_max + 1`, equality when `d_+ ≠ d_-`,
  and the necessary and sufficient conditions (i)–(ii).
- **Recurrence (4.1)** (`eq:recur`): `F_{n+1}(d) ≤ F_n(d)^2` and
  `F_{n+1}(d + 1) ≥ 2 F_n(d) F_n(d + 1) - F_n(d)^2`.
- **Theorem 2** (`thm:B`):
  - `Pr(D_n > d + 1) ≤ Pr(D_n > d)^2` for all `n ≥ 1` and `d ≥ 0`.
  - `q_{n+1} - q_n ∈ {0, 1}` for all `n ≥ 1`.
  - Doubly exponential tails `Pr(D_n > q_n + r) ≤ 2^{-2^r}` and
    `Pr(D_n < q_n - r) ≤ 2^{-2^r}` for all `r ≥ 0`.
-/

@[expose] public section

namespace Anthony2026

/-- Restriction `f_+` obtained by fixing the last coordinate to `true` (`+1`). -/
def restrictPos {n : ℕ} (f : BoolFun (n + 1)) : BoolFun n :=
  fun x => f (Fin.snoc x true)

/-- Restriction `f_-` obtained by fixing the last coordinate to `false` (`-1`). -/
def restrictNeg {n : ℕ} (f : BoolFun (n + 1)) : BoolFun n :=
  fun x => f (Fin.snoc x false)

/-- Combine two `n`-variable Boolean functions into an `(n+1)`-variable function on the two faces. -/
def combineFaces {n : ℕ} (fp fm : BoolFun n) : BoolFun (n + 1) :=
  fun y => if y (Fin.last n) then fp (Fin.init y) else fm (Fin.init y)

@[simp] lemma restrictPos_combineFaces {n : ℕ} (fp fm : BoolFun n) :
    restrictPos (combineFaces fp fm) = fp := by
  funext x
  simp [restrictPos, combineFaces]

@[simp] lemma restrictNeg_combineFaces {n : ℕ} (fp fm : BoolFun n) :
    restrictNeg (combineFaces fp fm) = fm := by
  funext x
  simp [restrictNeg, combineFaces]

@[simp] lemma combineFaces_restrict {n : ℕ} (f : BoolFun (n + 1)) :
    combineFaces (restrictPos f) (restrictNeg f) = f := by
  funext y
  simp only [combineFaces, restrictPos, restrictNeg]
  cases hy : y (Fin.last n)
  · simp only [Bool.false_eq_true, ite_false]
    congr 1
    rw [← hy, Fin.snoc_init_self]
  · simp only [ite_true]
    congr 1
    rw [← hy, Fin.snoc_init_self]

/-- Equivalence between `BoolFun (n + 1)` and pairs `BoolFun n × BoolFun n`. -/
def boolFunSplitEquiv (n : ℕ) : BoolFun (n + 1) ≃ BoolFun n × BoolFun n where
  toFun f := (restrictPos f, restrictNeg f)
  invFun p := combineFaces p.1 p.2
  left_inv f := combineFaces_restrict f
  right_inv p := by ext <;> simp

/-- Equivalence between `Cube (n + 1)` and `Cube n × Bool`. -/
def cubeSplitEquiv (n : ℕ) : Cube (n + 1) ≃ Cube n × Bool where
  toFun y := (Fin.init y, y (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := Fin.snoc_init_self y
  right_inv p := by
    ext
    · simp
    · simp

lemma chiZ_snoc_map {n : ℕ} (S : Finset (Fin n)) (x : Cube n) (b : Bool) :
    chiZ (S.map Fin.castSuccEmb) (Fin.snoc x b) = chiZ S x := by
  simp [chiZ, Finset.prod_map]

lemma chiZ_snoc_insert_last {n : ℕ} (S : Finset (Fin n)) (x : Cube n) (b : Bool) :
    chiZ (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Fin.snoc x b) =
      signInt b * chiZ S x := by
  have hnotmem : Fin.last n ∉ S.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  unfold chiZ
  rw [Finset.prod_insert hnotmem, Fin.snoc_last, Finset.prod_map]
  simp

/-- Face decomposition of Fourier coefficients without the last coordinate:
`c_S(f) = c_S(f_+) + c_S(f_-)`. -/
lemma chowCoeff_map_castSucc {n : ℕ} (f : BoolFun (n + 1)) (S : Finset (Fin n)) :
    chowCoeff f (S.map Fin.castSuccEmb) =
      chowCoeff (restrictPos f) S + chowCoeff (restrictNeg f) S := by
  unfold chowCoeff fourierCoeffZ
  rw [← (cubeSplitEquiv n).symm.sum_comp]
  rw [Fintype.sum_prod_type_right]
  simp only [cubeSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, chiZ_snoc_map]
  rfl

/-- Face decomposition of Fourier coefficients with the last coordinate:
`c_{S ∪ {n}}(f) = c_S(f_+) - c_S(f_-)`. -/
lemma chowCoeff_insert_last {n : ℕ} (f : BoolFun (n + 1)) (S : Finset (Fin n)) :
    chowCoeff f (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      chowCoeff (restrictPos f) S - chowCoeff (restrictNeg f) S := by
  unfold chowCoeff fourierCoeffZ
  rw [← (cubeSplitEquiv n).symm.sum_comp]
  rw [Fintype.sum_prod_type_right]
  simp only [cubeSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, chiZ_snoc_insert_last,
    signInt_true, signInt_false, one_mul, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
  simp only [sub_eq_add_neg]
  rfl

/-- Every subset `T ⊆ Fin (n + 1)` either misses `Fin.last n` or contains it, decomposing
via `S = {i : Fin n | i.castSucc ∈ T}`. -/
lemma finset_fin_succ_decomp {n : ℕ} (T : Finset (Fin (n + 1))) :
    let S : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ T)
    (Fin.last n ∉ T ∧ T = S.map Fin.castSuccEmb ∧ T.card = S.card) ∨
    (Fin.last n ∈ T ∧ T = insert (Fin.last n) (S.map Fin.castSuccEmb) ∧ T.card = S.card + 1) := by
  intro S
  by_cases hlast : Fin.last n ∈ T
  · right
    have hT : T = insert (Fin.last n) (S.map Fin.castSuccEmb) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply, S]
      refine Fin.lastCases ?_ ?_ j
      · simp [hlast]
      · intro i
        constructor
        · intro hi; right; exact ⟨i, hi, rfl⟩
        · rintro (h | ⟨k, hk, hki⟩)
          · exact absurd h (Fin.castSucc_ne_last i)
          · have : k = i := Fin.castSucc_injective _ hki
            subst this; exact hk
    have hnotmem : Fin.last n ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    refine ⟨hlast, hT, ?_⟩
    rw [hT, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  · left
    have hT : T = S.map Fin.castSuccEmb := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply, S]
      refine Fin.lastCases ?_ ?_ j
      · simp [hlast, Fin.castSucc_ne_last]
      · intro i
        constructor
        · intro hi; exact ⟨i, hi, rfl⟩
        · rintro ⟨k, hk, hki⟩
          have : k = i := Fin.castSucc_injective _ hki
          subst this; exact hk
    refine ⟨hlast, hT, ?_⟩
    rw [hT, Finset.card_map]

/-- If `f` and `g` agree on all Chow coefficients up to degree `d`, then their positive
and negative restrictions agree up to degree `d - 1`, and their sums agree at degree `d`. -/
lemma sameChow_restrict {n d : ℕ} {f g : BoolFun (n + 1)} (hfg : SameChowUpTo d f g) :
    (∀ S : Finset (Fin n), S.card + 1 ≤ d →
      chowCoeff (restrictPos f) S = chowCoeff (restrictPos g) S ∧
      chowCoeff (restrictNeg f) S = chowCoeff (restrictNeg g) S) ∧
    (∀ S : Finset (Fin n), S.card ≤ d →
      chowCoeff (restrictPos f) S + chowCoeff (restrictNeg f) S =
      chowCoeff (restrictPos g) S + chowCoeff (restrictNeg g) S) := by
  constructor
  · intro S hS
    have h1 : chowCoeff f (S.map Fin.castSuccEmb) = chowCoeff g (S.map Fin.castSuccEmb) :=
      hfg _ (by rw [Finset.card_map]; omega)
    have hnotmem : Fin.last n ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    have h2 : chowCoeff f (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
        chowCoeff g (insert (Fin.last n) (S.map Fin.castSuccEmb)) :=
      hfg _ (by rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]; exact hS)
    rw [chowCoeff_map_castSucc, chowCoeff_map_castSucc] at h1
    rw [chowCoeff_insert_last, chowCoeff_insert_last] at h2
    omega
  · intro S hS
    have h1 : chowCoeff f (S.map Fin.castSuccEmb) = chowCoeff g (S.map Fin.castSuccEmb) :=
      hfg _ (by rw [Finset.card_map]; exact hS)
    rwa [chowCoeff_map_castSucc, chowCoeff_map_castSucc] at h1

/-- **Lemma 4.1 (lower bound)**: `max (D_B(f_+)) (D_B(f_-)) ≤ D_B(f)`. -/
lemma max_detDeg_restrict_le {n : ℕ} (f : BoolFun (n + 1)) :
    max (detDeg (restrictPos f)) (detDeg (restrictNeg f)) ≤ detDeg f := by
  by_contra hlt
  push Not at hlt
  set d := detDeg f
  have hd : d < detDeg (restrictPos f) ∨ d < detDeg (restrictNeg f) := lt_max_iff.mp hlt
  rcases hd with hpos | hneg
  · rw [lt_detDeg_iff] at hpos
    obtain ⟨h, hne, hsame⟩ := hpos
    let g : BoolFun (n + 1) := combineFaces h (restrictNeg f)
    have hg_ne : g ≠ f := by
      intro heq
      have := congrArg restrictPos heq
      simp [g] at this
      exact hne this
    have hg_same : SameChowUpTo d f g := by
      intro T hT
      rcases finset_fin_succ_decomp T with ⟨_, hTeq, hTcard⟩ | ⟨_, hTeq, hTcard⟩
      · rw [hTeq, chowCoeff_map_castSucc, chowCoeff_map_castSucc]
        simp only [g, restrictPos_combineFaces, restrictNeg_combineFaces]
        rw [hsame _ (by omega)]
      · rw [hTeq, chowCoeff_insert_last, chowCoeff_insert_last]
        simp only [g, restrictPos_combineFaces, restrictNeg_combineFaces]
        rw [hsame _ (by omega)]
    exact hg_ne (detDeg_spec f g hg_same)
  · rw [lt_detDeg_iff] at hneg
    obtain ⟨h, hne, hsame⟩ := hneg
    let g : BoolFun (n + 1) := combineFaces (restrictPos f) h
    have hg_ne : g ≠ f := by
      intro heq
      have := congrArg restrictNeg heq
      simp [g] at this
      exact hne this
    have hg_same : SameChowUpTo d f g := by
      intro T hT
      rcases finset_fin_succ_decomp T with ⟨_, hTeq, hTcard⟩ | ⟨_, hTeq, hTcard⟩
      · rw [hTeq, chowCoeff_map_castSucc, chowCoeff_map_castSucc]
        simp only [g, restrictPos_combineFaces, restrictNeg_combineFaces]
        rw [hsame _ (by omega)]
      · rw [hTeq, chowCoeff_insert_last, chowCoeff_insert_last]
        simp only [g, restrictPos_combineFaces, restrictNeg_combineFaces]
        rw [hsame _ (by omega)]
    exact hg_ne (detDeg_spec f g hg_same)

/-- **Lemma 4.1 (ii), sufficient condition**: for `d ≥ 1`, if both `f_+` and `f_-` are
determined at degree `d` and at least one is determined at degree `d - 1`, then `f` is
determined at degree `d`. -/
lemma isDeterminedAt_of_faces {n d : ℕ} (hd : 1 ≤ d) {f : BoolFun (n + 1)}
    (hp : IsDeterminedAt d (restrictPos f))
    (hm : IsDeterminedAt d (restrictNeg f))
    (hone : IsDeterminedAt (d - 1) (restrictPos f) ∨ IsDeterminedAt (d - 1) (restrictNeg f)) :
    IsDeterminedAt d f := by
  intro g hfg
  obtain ⟨hlow, hsum⟩ := sameChow_restrict hfg
  have hlow' : ∀ S : Finset (Fin n), S.card ≤ d - 1 →
      chowCoeff (restrictPos f) S = chowCoeff (restrictPos g) S ∧
      chowCoeff (restrictNeg f) S = chowCoeff (restrictNeg g) S :=
    fun S hS => hlow S (by omega)
  have hfaces : restrictPos g = restrictPos f ∧ restrictNeg g = restrictNeg f := by
    rcases hone with hp1 | hm1
    · have hgp : restrictPos g = restrictPos f :=
        hp1 (restrictPos g) (fun S hS => (hlow' S hS).1)
      have hgm : restrictNeg g = restrictNeg f := by
        apply hm
        intro S hS
        have hs := hsum S hS
        rw [hgp] at hs
        omega
      exact ⟨hgp, hgm⟩
    · have hgm : restrictNeg g = restrictNeg f :=
        hm1 (restrictNeg g) (fun S hS => (hlow' S hS).2)
      have hgp : restrictPos g = restrictPos f := by
        apply hp
        intro S hS
        have hs := hsum S hS
        rw [hgm] at hs
        omega
      exact ⟨hgp, hgm⟩
  rw [← combineFaces_restrict g, ← combineFaces_restrict f, hfaces.1, hfaces.2]

/-- **Lemma 4.1 (complete statement)**:
`d_max ≤ D_B(f) ≤ d_max + 1`, and if `d_+ ≠ d_-` then `D_B(f) = d_max`. -/
theorem lemma_faces {n : ℕ} (f : BoolFun (n + 1)) :
    let dmax := max (detDeg (restrictPos f)) (detDeg (restrictNeg f))
    dmax ≤ detDeg f ∧ detDeg f ≤ dmax + 1 ∧
      (detDeg (restrictPos f) ≠ detDeg (restrictNeg f) → detDeg f = dmax) := by
  intro dmax
  have hlo : dmax ≤ detDeg f := max_detDeg_restrict_le f
  have hhi : detDeg f ≤ dmax + 1 := by
    rw [detDeg_le_iff]
    apply isDeterminedAt_of_faces (by omega)
    · rw [← detDeg_le_iff]; omega
    · rw [← detDeg_le_iff]; omega
    · left; rw [← detDeg_le_iff]; simp [dmax]
  refine ⟨hlo, hhi, ?_⟩
  intro hne
  apply le_antisymm _ hlo
  rw [detDeg_le_iff]
  have hdmax_pos : 1 ≤ dmax := by
    have : detDeg (restrictPos f) < detDeg (restrictNeg f) ∨
        detDeg (restrictNeg f) < detDeg (restrictPos f) := lt_or_gt_of_ne hne
    omega
  apply isDeterminedAt_of_faces hdmax_pos
  · rw [← detDeg_le_iff]; exact le_max_left _ _
  · rw [← detDeg_le_iff]; exact le_max_right _ _
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; rw [← detDeg_le_iff]; omega
    · right; rw [← detDeg_le_iff]; omega

/-- **Lemma 4.1 (i), necessary condition**: if `f` is determined at degree `d`, then both
`f_+` and `f_-` are determined at degree `d`. -/
lemma isDeterminedAt_faces_of {n d : ℕ} {f : BoolFun (n + 1)} (hf : IsDeterminedAt d f) :
    IsDeterminedAt d (restrictPos f) ∧ IsDeterminedAt d (restrictNeg f) := by
  have hle : detDeg f ≤ d := detDeg_le_iff.mpr hf
  have hmax := max_detDeg_restrict_le f
  constructor <;> rw [← detDeg_le_iff] <;> omega

/-- Number of `n`-variable Boolean functions determined at degree `d`. -/
def countDet (n d : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt d f)).card

/-- Uniform probability `F_n(d) = Pr(D_n ≤ d)`. -/
noncomputable def probDet (n d : ℕ) : ℝ :=
  (countDet n d : ℝ) / (Fintype.card (BoolFun n) : ℝ)

/-- Uniform probability `Pr(D_n > d) = 1 - F_n(d)`. -/
noncomputable def probUndet (n d : ℕ) : ℝ :=
  1 - probDet n d

/-- Uniform probability `Pr(D_n < k)`. -/
noncomputable def probLt (n k : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : BoolFun n => detDeg f < k)).card : ℝ) /
    (Fintype.card (BoolFun n) : ℝ)

lemma card_boolFun_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
  rw [card_boolFun]; positivity

lemma probDet_nonneg (n d : ℕ) : 0 ≤ probDet n d := by
  unfold probDet; positivity

lemma probDet_le_one (n d : ℕ) : probDet n d ≤ 1 := by
  unfold probDet countDet
  rw [div_le_one (card_boolFun_pos n)]
  exact_mod_cast Finset.card_filter_le _ _

lemma probDet_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : probDet n d₁ ≤ probDet n d₂ := by
  unfold probDet countDet
  apply div_le_div_of_nonneg_right _ (le_of_lt (card_boolFun_pos n))
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  exact isDeterminedAt_mono h hf

lemma probDet_n (n : ℕ) : probDet n n = 1 := by
  unfold probDet countDet
  have h : Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt n f) = Finset.univ := by
    ext f; simp [isDeterminedAt_n]
  rw [h, Finset.card_univ, div_self (ne_of_gt (card_boolFun_pos n))]

lemma probLt_zero (n : ℕ) : probLt n 0 = 0 := by
  unfold probLt; simp

lemma probLt_succ (n d : ℕ) : probLt n (d + 1) = probDet n d := by
  unfold probLt probDet countDet
  congr 2
  congr 1
  ext f
  simp [Nat.lt_succ_iff, detDeg_le_iff]

/-- Counting product formula for predicates on the two faces of `BoolFun (n + 1)`. -/
lemma card_filter_faces {n : ℕ} (P : BoolFun n → BoolFun n → Prop) [∀ a b, Decidable (P a b)] :
    (Finset.univ.filter (fun f : BoolFun (n + 1) => P (restrictPos f) (restrictNeg f))).card =
      (Finset.univ.filter (fun p : BoolFun n × BoolFun n => P p.1 p.2)).card := by
  refine Finset.card_bij (fun f _ => (restrictPos f, restrictNeg f)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf
  · intro f₁ _ f₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rw [← combineFaces_restrict f₁, ← combineFaces_restrict f₂, h1, h2]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨combineFaces p.1 p.2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        restrictPos_combineFaces, restrictNeg_combineFaces]
      exact hp
    · ext <;> simp

lemma card_boolFun_succ (n : ℕ) :
    (Fintype.card (BoolFun (n + 1)) : ℝ) = (Fintype.card (BoolFun n) : ℝ) ^ 2 := by
  rw [card_boolFun, card_boolFun]
  push_cast
  rw [pow_succ, mul_two, pow_add, sq]

/-- **Recurrence (4.1), first inequality**: `F_{n+1}(d) ≤ F_n(d)^2`. -/
theorem probDet_succ_le (n d : ℕ) : probDet (n + 1) d ≤ probDet n d ^ 2 := by
  unfold probDet
  rw [card_boolFun_succ, div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter (fun f : BoolFun (n + 1) => IsDeterminedAt d f)) ⊆
      Finset.univ.filter (fun f : BoolFun (n + 1) =>
        IsDeterminedAt d (restrictPos f) ∧ IsDeterminedAt d (restrictNeg f)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact isDeterminedAt_faces_of hf
  have hcard : countDet (n + 1) d ≤ countDet n d * countDet n d := by
    calc countDet (n + 1) d
        ≤ (Finset.univ.filter (fun f : BoolFun (n + 1) =>
            IsDeterminedAt d (restrictPos f) ∧ IsDeterminedAt d (restrictNeg f))).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
            IsDeterminedAt d p.1 ∧ IsDeterminedAt d p.2)).card :=
          card_filter_faces (fun a b => IsDeterminedAt d a ∧ IsDeterminedAt d b)
      _ = ((Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt d f)) ×ˢ
            (Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt d f))).card := by
          congr 1; ext ⟨a, b⟩; simp
      _ = countDet n d * countDet n d := by
          rw [Finset.card_product]; rfl
  rw [sq]
  have hcast : (countDet (n + 1) d : ℝ) ≤ ((countDet n d * countDet n d : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  simpa [Nat.cast_mul] using hcast

/-- **Recurrence (4.1), second inequality**:
`F_{n+1}(d + 1) ≥ 2 F_n(d) F_n(d + 1) - F_n(d)^2`. -/
theorem probDet_succ_ge (n d : ℕ) :
    2 * probDet n d * probDet n (d + 1) - probDet n d ^ 2 ≤ probDet (n + 1) (d + 1) := by
  unfold probDet
  rw [card_boolFun_succ]
  have hA : (Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt d f)) ⊆
      Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt (d + 1) f) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact isDeterminedAt_mono (Nat.le_succ d) hf
  set A := Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt d f)
  set B := Finset.univ.filter (fun f : BoolFun n => IsDeterminedAt (d + 1) f)
  -- Sufficient set of pairs: (A × B) ∪ (B × A)
  have hsub : Finset.univ.filter (fun f : BoolFun (n + 1) =>
      (IsDeterminedAt (d + 1) (restrictPos f) ∧ IsDeterminedAt (d + 1) (restrictNeg f)) ∧
      (IsDeterminedAt d (restrictPos f) ∨ IsDeterminedAt d (restrictNeg f))) ⊆
      Finset.univ.filter (fun f : BoolFun (n + 1) => IsDeterminedAt (d + 1) f) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact isDeterminedAt_of_faces (Nat.succ_pos d) hf.1.1 hf.1.2 hf.2
  have hpair_eq : Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
      (IsDeterminedAt (d + 1) p.1 ∧ IsDeterminedAt (d + 1) p.2) ∧
      (IsDeterminedAt d p.1 ∨ IsDeterminedAt d p.2)) = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, A, B]
    constructor
    · rintro ⟨⟨hx, hy⟩, hdx | hdy⟩
      · left; exact ⟨hdx, hy⟩
      · right; exact ⟨hx, hdy⟩
    · rintro (⟨hdx, hy⟩ | ⟨hx, hdy⟩)
      · exact ⟨⟨isDeterminedAt_mono (Nat.le_succ d) hdx, hy⟩, Or.inl hdx⟩
      · exact ⟨⟨hx, isDeterminedAt_mono (Nat.le_succ d) hdy⟩, Or.inr hdy⟩
  have hinter : (A ×ˢ B) ∩ (B ×ˢ A) = A ×ˢ A := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_product]
    exact ⟨fun ⟨⟨hxA, _⟩, ⟨_, hyA⟩⟩ => ⟨hxA, hyA⟩,
      fun ⟨hxA, hyA⟩ => ⟨⟨hxA, hA hyA⟩, ⟨hA hxA, hyA⟩⟩⟩
  have hunion_card : ((A ×ˢ B) ∪ (B ×ˢ A)).card + A.card * A.card =
      2 * (A.card * B.card) := by
    have hcu := Finset.card_union_add_card_inter (A ×ˢ B) (B ×ˢ A)
    rw [hinter, Finset.card_product, Finset.card_product, Finset.card_product, mul_comm B.card A.card] at hcu
    omega
  have hcard_le : ((A ×ˢ B) ∪ (B ×ˢ A)).card ≤ countDet (n + 1) (d + 1) := by
    calc ((A ×ˢ B) ∪ (B ×ˢ A)).card
        = (Finset.univ.filter (fun p : BoolFun n × BoolFun n =>
            (IsDeterminedAt (d + 1) p.1 ∧ IsDeterminedAt (d + 1) p.2) ∧
            (IsDeterminedAt d p.1 ∨ IsDeterminedAt d p.2))).card := by rw [hpair_eq]
      _ = (Finset.univ.filter (fun f : BoolFun (n + 1) =>
            (IsDeterminedAt (d + 1) (restrictPos f) ∧ IsDeterminedAt (d + 1) (restrictNeg f)) ∧
            (IsDeterminedAt d (restrictPos f) ∨ IsDeterminedAt d (restrictNeg f)))).card :=
          (card_filter_faces (fun a b =>
            (IsDeterminedAt (d + 1) a ∧ IsDeterminedAt (d + 1) b) ∧
            (IsDeterminedAt d a ∨ IsDeterminedAt d b))).symm
      _ ≤ countDet (n + 1) (d + 1) := Finset.card_le_card hsub
  have hreal : (2 : ℝ) * (countDet n d : ℝ) * (countDet n (d + 1) : ℝ) -
      (countDet n d : ℝ) ^ 2 ≤ (countDet (n + 1) (d + 1) : ℝ) := by
    have h1 : (A.card : ℝ) = (countDet n d : ℝ) := rfl
    have h2 : (B.card : ℝ) = (countDet n (d + 1) : ℝ) := rfl
    have hu : (((A ×ˢ B) ∪ (B ×ˢ A)).card : ℝ) + (A.card : ℝ) * (A.card : ℝ) =
        2 * ((A.card : ℝ) * (B.card : ℝ)) := by exact_mod_cast hunion_card
    have hle : (((A ×ˢ B) ∪ (B ×ˢ A)).card : ℝ) ≤ (countDet (n + 1) (d + 1) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    rw [← h1, ← h2]
    nlinarith
  have hC : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) ^ 2 := by
    have := card_boolFun_pos n; positivity
  calc 2 * ((countDet n d : ℝ) / (Fintype.card (BoolFun n) : ℝ)) *
          ((countDet n (d + 1) : ℝ) / (Fintype.card (BoolFun n) : ℝ)) -
        ((countDet n d : ℝ) / (Fintype.card (BoolFun n) : ℝ)) ^ 2
      = (2 * (countDet n d : ℝ) * (countDet n (d + 1) : ℝ) - (countDet n d : ℝ) ^ 2) /
          (Fintype.card (BoolFun n) : ℝ) ^ 2 := by ring
    _ ≤ (countDet (n + 1) (d + 1) : ℝ) / (Fintype.card (BoolFun n) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hreal (le_of_lt hC)

/-- **Theorem 2, part 1 (`thm:B`)**: for every `n ≥ 1` and `d ≥ 0`,
`Pr(D_n > d + 1) ≤ Pr(D_n > d)^2`. -/
theorem thm_B_square {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    probUndet n (d + 1) ≤ probUndet n d ^ 2 := by
  induction n, hn using Nat.le_induction generalizing d with
  | base =>
    have h1 : probDet 1 (d + 1) = 1 := by
      apply le_antisymm (probDet_le_one 1 (d + 1))
      calc (1 : ℝ) = probDet 1 1 := (probDet_n 1).symm
        _ ≤ probDet 1 (d + 1) := probDet_mono (by omega)
    unfold probUndet
    rw [h1, sub_self]
    positivity
  | succ m hm ih =>
    unfold probUndet
    set a := probDet m d
    set b := probDet m (d + 1)
    have hih : 1 - b ≤ (1 - a) ^ 2 := ih d
    have hb : 2 * a - a ^ 2 ≤ b := by nlinarith
    have ha0 : 0 ≤ a := probDet_nonneg m d
    have hrec1 : probDet (m + 1) d ≤ a ^ 2 := probDet_succ_le m d
    have hrec2 : 2 * a * b - a ^ 2 ≤ probDet (m + 1) (d + 1) := probDet_succ_ge m d
    have hstep : a ^ 2 * (3 - 2 * a) ≤ probDet (m + 1) (d + 1) := by
      calc a ^ 2 * (3 - 2 * a) = 2 * a * (2 * a - a ^ 2) - a ^ 2 := by ring
        _ ≤ 2 * a * b - a ^ 2 := by nlinarith
        _ ≤ probDet (m + 1) (d + 1) := hrec2
    have hmid : 1 - a ^ 2 * (3 - 2 * a) ≤ (1 - a ^ 2) ^ 2 := by
      have hid : (1 - a ^ 2) ^ 2 - (1 - a ^ 2 * (3 - 2 * a)) = a ^ 2 * (1 - a) ^ 2 := by ring
      nlinarith [sq_nonneg (a * (1 - a))]
    have hsq_le : (1 - a ^ 2) ^ 2 ≤ (1 - probDet (m + 1) d) ^ 2 := by
      have ha1 : a ≤ 1 := probDet_le_one m d
      have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
      have h2 : 1 - a ^ 2 ≤ 1 - probDet (m + 1) d := by linarith
      nlinarith
    linarith

lemma exists_probDet_ge_half (n : ℕ) : ∃ d : ℕ, (1 : ℝ) / 2 ≤ probDet n d :=
  ⟨n, by rw [probDet_n]; norm_num⟩

/-- The lower median `q_n = min {d : F_n(d) ≥ 1/2}`. -/
noncomputable def lowerMedian (n : ℕ) : ℕ :=
  by classical exact Nat.find (exists_probDet_ge_half n)

lemma probDet_lowerMedian (n : ℕ) : (1 : ℝ) / 2 ≤ probDet n (lowerMedian n) := by
  classical exact Nat.find_spec (exists_probDet_ge_half n)

lemma probDet_lt_half_of_lt_lowerMedian {n d : ℕ} (h : d < lowerMedian n) :
    probDet n d < (1 : ℝ) / 2 := by
  classical
  have hnot := Nat.find_min (exists_probDet_ge_half n) h
  linarith

lemma lowerMedian_le_iff {n d : ℕ} : lowerMedian n ≤ d ↔ (1 : ℝ) / 2 ≤ probDet n d := by
  classical
  constructor
  · intro h; exact le_trans (probDet_lowerMedian n) (probDet_mono h)
  · intro h; exact Nat.find_min' (exists_probDet_ge_half n) h

lemma lowerMedian_le_n (n : ℕ) : lowerMedian n ≤ n :=
  lowerMedian_le_iff.mpr (by rw [probDet_n]; norm_num)

/-- **Theorem 2, part 2 (`thm:B`)**: `q_{n+1} - q_n ∈ {0, 1}` for every `n ≥ 1`. -/
theorem thm_B_median_step {n : ℕ} (hn : 1 ≤ n) :
    lowerMedian n ≤ lowerMedian (n + 1) ∧ lowerMedian (n + 1) ≤ lowerMedian n + 1 := by
  constructor
  · by_contra hlt
    push Not at hlt
    have hlt_half : probDet n (lowerMedian (n + 1)) < 1 / 2 :=
      probDet_lt_half_of_lt_lowerMedian hlt
    have hrec : probDet (n + 1) (lowerMedian (n + 1)) ≤ probDet n (lowerMedian (n + 1)) ^ 2 :=
      probDet_succ_le n (lowerMedian (n + 1))
    have h0 : 0 ≤ probDet n (lowerMedian (n + 1)) := probDet_nonneg _ _
    have hge : (1 : ℝ) / 2 ≤ probDet (n + 1) (lowerMedian (n + 1)) := probDet_lowerMedian (n + 1)
    nlinarith
  · rw [lowerMedian_le_iff]
    set a := probDet n (lowerMedian n)
    set b := probDet n (lowerMedian n + 1)
    have hih : 1 - b ≤ (1 - a) ^ 2 := thm_B_square hn (lowerMedian n)
    have hb : 2 * a - a ^ 2 ≤ b := by nlinarith
    have ha_ge : (1 : ℝ) / 2 ≤ a := probDet_lowerMedian n
    have ha_le : a ≤ 1 := probDet_le_one n (lowerMedian n)
    have hrec2 : 2 * a * b - a ^ 2 ≤ probDet (n + 1) (lowerMedian n + 1) :=
      probDet_succ_ge n (lowerMedian n)
    have hstep : a ^ 2 * (3 - 2 * a) ≤ probDet (n + 1) (lowerMedian n + 1) := by
      calc a ^ 2 * (3 - 2 * a) = 2 * a * (2 * a - a ^ 2) - a ^ 2 := by ring
        _ ≤ 2 * a * b - a ^ 2 := by nlinarith
        _ ≤ probDet (n + 1) (lowerMedian n + 1) := hrec2
    have hpoly : (1 : ℝ) / 2 ≤ a ^ 2 * (3 - 2 * a) := by
      have hid : a ^ 2 * (3 - 2 * a) - 1 / 2 = (a - 1 / 2) * (1 - 2 * a ^ 2 + 2 * a) := by ring
      have hpos : 0 ≤ 1 - 2 * a ^ 2 + 2 * a := by nlinarith
      nlinarith
    linarith

/-- **Theorem 2, part 3 (upper tail, `thm:B`)**:
for every `n ≥ 1` and `r ≥ 0`, `Pr(D_n > q_n + r) ≤ 2^{-2^r}`. -/
theorem thm_B_upper_tail {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    probUndet n (lowerMedian n + r) ≤ ((2 : ℝ)⁻¹) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simp only [add_zero, pow_zero, pow_one]
    unfold probUndet
    have := probDet_lowerMedian n
    linarith
  | succ k ih =>
    have hstep : probUndet n (lowerMedian n + (k + 1)) ≤ probUndet n (lowerMedian n + k) ^ 2 := by
      rw [← add_assoc]
      exact thm_B_square hn (lowerMedian n + k)
    have hnn : 0 ≤ probUndet n (lowerMedian n + k) := by
      unfold probUndet; linarith [probDet_le_one n (lowerMedian n + k)]
    calc probUndet n (lowerMedian n + (k + 1))
        ≤ probUndet n (lowerMedian n + k) ^ 2 := hstep
      _ ≤ (((2 : ℝ)⁻¹) ^ (2 ^ k)) ^ 2 := by nlinarith
      _ = ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

lemma probDet_add_le_pow (m r d : ℕ) :
    probDet (m + r) d ≤ probDet m d ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have h1 : probDet (m + (k + 1)) d ≤ probDet (m + k) d ^ 2 := by
      rw [← add_assoc]; exact probDet_succ_le (m + k) d
    have hnn : 0 ≤ probDet (m + k) d := probDet_nonneg _ _
    calc probDet (m + (k + 1)) d
        ≤ probDet (m + k) d ^ 2 := h1
      _ ≤ (probDet m d ^ (2 ^ k)) ^ 2 := by nlinarith
      _ = probDet m d ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

lemma lowerMedian_add_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    lowerMedian (m + r) ≤ lowerMedian m + r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hstep := (thm_B_median_step (n := m + k) (by omega)).2
    rw [← add_assoc]
    omega

/-- **Theorem 2, part 4 (lower tail, `thm:B`)**:
for every `n ≥ 1` and `r ≥ 0`, `Pr(D_n < q_n - r) ≤ 2^{-2^r}`. -/
theorem thm_B_lower_tail {n : ℕ} (_hn : 1 ≤ n) (r : ℕ) :
    probLt n (lowerMedian n - r) ≤ ((2 : ℝ)⁻¹) ^ (2 ^ r) := by
  by_cases hr : lowerMedian n ≤ r
  · have hsub : lowerMedian n - r = 0 := Nat.sub_eq_zero_of_le hr
    rw [hsub, probLt_zero]
    positivity
  · push Not at hr
    have hqn_le : lowerMedian n ≤ n := lowerMedian_le_n n
    have hnr_pos : 1 ≤ n - r := by omega
    have hnr_add : (n - r) + r = n := Nat.sub_add_cancel (by omega)
    have hmed_step : lowerMedian n ≤ lowerMedian (n - r) + r := by
      have := lowerMedian_add_le hnr_pos r
      rwa [hnr_add] at this
    set d := lowerMedian n - r - 1
    have hd_succ : d + 1 = lowerMedian n - r := by omega
    have hd_lt : d < lowerMedian (n - r) := by omega
    have hlt_half : probDet (n - r) d < (1 : ℝ) / 2 :=
      probDet_lt_half_of_lt_lowerMedian hd_lt
    have hpow : probDet n d ≤ probDet (n - r) d ^ (2 ^ r) := by
      have := probDet_add_le_pow (n - r) r d
      rwa [hnr_add] at this
    rw [← hd_succ, probLt_succ]
    have hnn : 0 ≤ probDet (n - r) d := probDet_nonneg _ _
    have hle_half : probDet (n - r) d ≤ (2 : ℝ)⁻¹ := by linarith
    calc probDet n d
        ≤ probDet (n - r) d ^ (2 ^ r) := hpow
      _ ≤ ((2 : ℝ)⁻¹) ^ (2 ^ r) := pow_le_pow_left₀ hnn hle_half (2 ^ r)

end Anthony2026
