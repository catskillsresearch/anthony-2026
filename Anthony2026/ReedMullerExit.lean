module

public import Anthony2026.ZaslavskyBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# EXIT Function, Area Theorem, Generalized Hamming Weights, and Section 5 Assembly

This module formalizes Sections 3–5 of Martin Anthony, *Almost every Boolean function has central
threshold degree* (arXiv:2610.15057v2, 2026), building on Anthony2026.ZaslavskyBridge:

- **Section 1**: Elementary Beta integral identity and permutation-prefix counting.
- **Section 2**: Monotonicity of erasureProb for upward-closed events via Russo–Margulis
  differentiation.
- **Section 3**: The EXIT function exitFunc, translation invariance on rmCode n k, the
  EXIT Area Theorem (∑ x, ∫_0^1 exitFunc C x t dt = dim C), and **Lemma 4**.
- **Section 4**: Generalized Hamming weights genHammingWeight, Pfister–Sprumont–Zémor eq. (10),
  **Lemma 5**, and Markov's inequality for dimTailProb.
- **Section 5**: Assembly of ThresholdDegreeUpperHalfCeilHypothesis from the two remaining
  external pillars (Lemma3BourgainKalaiHypothesis and PSZGenHammingWeightHypothesis).
-/

open scoped BigOperators Classical
open Filter Topology MeasureTheory

namespace Anthony2026

/-! ## Section 1: Beta Integral Identity and Permutation-Prefix Counting -/

/-- Elementary Beta integral identity:
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b = (a! * b!) / (a + b + 1)!. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction a generalizing b with
  | zero =>
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -((1 - x) ^ (b + 1) / (b + 1 : ℝ))) ((1 - t) ^ b) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) t := by
        simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (b + 1))
          ((b + 1 : ℕ) * (1 - t) ^ b * (-1)) t := h1.pow (b + 1)
      have h3 : HasDerivAt (fun x : ℝ => -((1 - x) ^ (b + 1) / (b + 1 : ℝ)))
          (-(((b + 1 : ℕ) * (1 - t) ^ b * (-1)) / (b + 1 : ℝ))) t :=
        (h2.div_const (b + 1 : ℝ)).neg
      convert h3 using 1
      have hne : (b + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t) ^ b) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [pow_zero, one_mul, zero_add] at hval ⊢
    rw [hval]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_div, neg_zero, sub_zero, one_pow,
      sub_neg_eq_add, zero_add, Nat.factorial_zero, one_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  | succ a ih =>
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t := by
      intro t _; simpa using hasDerivAt_pow (a + 1) t
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -((1 - x) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)))
          ((1 - t) ^ b) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) t := by
        simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have h2 := ((h1.pow (b + 1)).div_const ((b + 1 : ℕ) : ℝ)).neg
      convert h2 using 1
      have hne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hu' : IntervalIntegrable (fun t : ℝ => ((a + 1 : ℕ) : ℝ) * t ^ a) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hv' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ b) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hibp]
    have hbdry :
        (1 : ℝ) ^ (a + 1) * -((1 - 1) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) -
        (0 : ℝ) ^ (a + 1) * -((1 - 0) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
    rw [hbdry, zero_sub]
    have hrewrite :
        (fun x : ℝ => ((a + 1 : ℕ) : ℝ) * x ^ a *
          -((1 - x) ^ (b + 1) / ((b + 1 : ℕ) : ℝ))) =
        (fun x : ℝ => -(((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          (x ^ a * (1 - x) ^ (b + 1))) := by
      ext x; ring
    rw [hrewrite, intervalIntegral.integral_const_mul, ih (b + 1)]
    have hfac_eq : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hfac_eq, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

/-- The set of elements strictly preceding x in the ordering induced by π and e. -/
def permBefore {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (π : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (fun y => e (π.symm y) < e (π.symm x))

lemma notMem_permBefore {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (π : Equiv.Perm α) (x : α) :
    x ∉ permBefore e π x := by
  simp [permBefore]

lemma card_permBefore {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (π : Equiv.Perm α) (x : α) :
    (permBefore e π x).card = (e (π.symm x)).val := by
  unfold permBefore
  have hbij : (Finset.univ.filter (fun y : α => e (π.symm y) < e (π.symm x))).card =
      (Finset.univ.filter (fun k : Fin (Fintype.card α) => k < e (π.symm x))).card := by
    refine Finset.card_bij (fun y _ => e (π.symm y)) ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ h; exact π.symm.injective (e.injective h)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨π (e.symm k), ?_, by simp⟩
      simp [hk]
  rw [hbij]
  have hcard : (Finset.univ.filter (fun k : Fin (Fintype.card α) => k < e (π.symm x))).card =
      (Finset.range (e (π.symm x)).val).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_trans hm (e (π.symm x)).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hcard, Finset.card_range]

/-- Number of permutations π whose elements strictly before x are exactly V
    is |V|! * (|α| - 1 - |V|)!. -/
theorem card_perm_before_eq {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (x : α) (V : Finset α) (hxV : x ∉ V) :
    (Finset.univ.filter (fun π : Equiv.Perm α => permBefore e π x = V)).card =
      V.card.factorial * (Fintype.card α - 1 - V.card).factorial := by
  let N := Fintype.card α
  let k := V.card
  have hVsub : V ⊆ Finset.univ.erase x := by
    intro y hy; exact Finset.mem_erase.mpr ⟨fun h => hxV (h ▸ hy), Finset.mem_univ y⟩
  have hk_lt : k < N := by
    have h1 := Finset.card_le_card hVsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h1
    have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  set W : Finset α := (Finset.univ.erase x) \ V
  have hWcard : W.card = N - 1 - k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hVsub,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  let toFun : {π : Equiv.Perm α // permBefore e π x = V} →
      (Fin k ≃ {y // y ∈ V}) × (Fin (N - 1 - k) ≃ {y // y ∈ W}) := fun ⟨π, hπ⟩ =>
    have hpos : (e (π.symm x)).val = k := by
      rw [← card_permBefore e π x, hπ]
    ( { toFun := fun i =>
          ⟨π (e.symm ⟨i.val, lt_trans i.isLt hk_lt⟩), by
            rw [← hπ]; simp only [permBefore, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply, Equiv.apply_symm_apply, Fin.lt_def, hpos]
            exact i.isLt⟩
        invFun := fun y =>
          ⟨(e (π.symm y.1)).val, by
            have hy : y.1 ∈ permBefore e π x := hπ.symm ▸ y.2
            simp only [permBefore, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              hpos] at hy
            exact hy⟩
        left_inv := fun i => by ext; simp
        right_inv := fun y => by ext; simp },
      { toFun := fun j =>
          ⟨π (e.symm ⟨k + 1 + j.val, by omega⟩), by
            have hne : π (e.symm ⟨k + 1 + j.val, by omega⟩) ≠ x := by
              intro heq
              have := congrArg (fun z => (e (π.symm z)).val) heq
              simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hpos] at this
              omega
            have hnotV : π (e.symm ⟨k + 1 + j.val, by omega⟩) ∉ V := by
              intro hmem
              have hmem' : π (e.symm ⟨k + 1 + j.val, by omega⟩) ∈ permBefore e π x := hπ.symm ▸ hmem
              simp only [permBefore, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply, Equiv.apply_symm_apply, Fin.lt_def, hpos] at hmem'
              omega
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hnotV⟩⟩
        invFun := fun y =>
          ⟨(e (π.symm y.1)).val - (k + 1), by
            have hyW := Finset.mem_sdiff.mp y.2
            have hne : y.1 ≠ x := (Finset.mem_erase.mp hyW.1).1
            have hnotV : y.1 ∉ permBefore e π x := hπ ▸ hyW.2
            simp only [permBefore, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              hpos, not_lt] at hnotV
            have hneq_pos : (e (π.symm y.1)).val ≠ k := by
              intro heq
              apply hne
              apply π.symm.injective
              apply e.injective
              exact Fin.ext (heq.trans hpos.symm)
            have hltN := (e (π.symm y.1)).isLt
            omega⟩
        left_inv := fun j => by ext; simp
        right_inv := fun y => by
          have hyW := Finset.mem_sdiff.mp y.2
          have hne : y.1 ≠ x := (Finset.mem_erase.mp hyW.1).1
          have hnotV : y.1 ∉ permBefore e π x := hπ ▸ hyW.2
          simp only [permBefore, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            hpos, not_lt] at hnotV
          have hneq_pos : (e (π.symm y.1)).val ≠ k := by
            intro heq
            apply hne
            apply π.symm.injective
            apply e.injective
            exact Fin.ext (heq.trans hpos.symm)
          ext
          have hgt : k + 1 ≤ (e (π.symm y.1)).val := by omega
          have hlt : (e (π.symm y.1)).val < N := (e (π.symm y.1)).isLt
          have hfin : (⟨k + 1 + ((e (π.symm y.1)).val - (k + 1)), by omega⟩ : Fin N) =
              e (π.symm y.1) := Fin.ext (Nat.add_sub_of_le hgt)
          simp [hfin] } )
  let invFun : (Fin k ≃ {y // y ∈ V}) × (Fin (N - 1 - k) ≃ {y // y ∈ W}) →
      {π : Equiv.Perm α // permBefore e π x = V} := fun ⟨f, g⟩ =>
    let fwd : Fin N → α := fun i =>
      if hi : i.val < k then (f ⟨i.val, hi⟩).1
      else if hi' : i.val = k then x
      else (g ⟨i.val - (k + 1), by
        have hlt : i.val < N := i.isLt
        have h1 : ¬ i.val < k := hi
        have h2 : ¬ i.val = k := hi'
        omega⟩).1
    have hfwd_inj : Function.Injective fwd := by
      intro i₁ i₂ h
      by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
      · simp only [fwd, dite_eq_left h1, dite_eq_left h2] at h
        have hsub : (f ⟨i₁.val, h1⟩ : {y // y ∈ V}) = f ⟨i₂.val, h2⟩ := Subtype.ext h
        have hfin : (⟨i₁.val, h1⟩ : Fin k) = ⟨i₂.val, h2⟩ := f.injective hsub
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      · simp only [fwd, dite_eq_left h1, dite_eq_right h2] at h
        split_ifs at h with h2'
        · exact absurd (h ▸ (f ⟨i₁.val, h1⟩).2) hxV
        · exact absurd (h ▸ (f ⟨i₁.val, h1⟩).2) (Finset.mem_sdiff.mp (g _).2).2
      · simp only [fwd, dite_eq_right h1, dite_eq_left h2] at h
        split_ifs at h with h1'
        · exact absurd (h.symm ▸ (f ⟨i₂.val, h2⟩).2) hxV
        · exact absurd (h.symm ▸ (f ⟨i₂.val, h2⟩).2) (Finset.mem_sdiff.mp (g _).2).2
      · simp only [fwd, dite_eq_right h1, dite_eq_right h2] at h
        by_cases h1' : i₁.val = k <;> by_cases h2' : i₂.val = k
        · exact Fin.ext (h1'.trans h2'.symm)
        · simp only [dite_eq_left h1', dite_eq_right h2'] at h
          exact absurd h.symm (Finset.mem_erase.mp (Finset.mem_sdiff.mp (g _).2).1).1
        · simp only [dite_eq_right h1', dite_eq_left h2'] at h
          exact absurd h (Finset.mem_erase.mp (Finset.mem_sdiff.mp (g _).2).1).1
        · simp only [dite_eq_right h1', dite_eq_right h2'] at h
          have := g.injective (Subtype.ext h)
          have hval := congrArg Fin.val this
          dsimp only at hval
          exact Fin.ext (by omega)
    let bijFin : Fin N ≃ α := Equiv.ofBijective fwd
      ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, by simp [N]⟩)
    let π : Equiv.Perm α := e.trans bijFin
    have hπx : π.symm x = e.symm ⟨k, hk_lt⟩ := by
      apply π.injective
      rw [Equiv.apply_symm_apply]
      simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply, bijFin, Equiv.ofBijective_apply, fwd]
      simp
    ⟨π, by
      ext y
      simp only [permBefore, Finset.mem_filter, Finset.mem_univ, true_and, hπx,
        Equiv.apply_symm_apply, Fin.lt_def]
      constructor
      · intro hy
        have hyeq : y = fwd (e (π.symm y)) := by
          have h1 : y = π (π.symm y) := (Equiv.apply_symm_apply π y).symm
          simpa only [π, Equiv.trans_apply, bijFin, Equiv.ofBijective_apply] using h1
        rw [hyeq]
        simp only [fwd, hy, ↓reduceDIte]
        exact (f _).2
      · intro hyV
        set i := f.symm ⟨y, hyV⟩
        have hpi : π (e.symm ⟨i.val, lt_trans i.isLt hk_lt⟩) = y := by
          simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply, bijFin, Equiv.ofBijective_apply,
            fwd, i.isLt, ↓reduceDIte]
          exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hyV⟩)
        have hsym : π.symm y = e.symm ⟨i.val, lt_trans i.isLt hk_lt⟩ := by
          rw [← hpi, Equiv.symm_apply_apply]
        rw [hsym, Equiv.apply_symm_apply]
        exact i.isLt⟩
  have hEq : {π : Equiv.Perm α // permBefore e π x = V} ≃
      (Fin k ≃ {y // y ∈ V}) × (Fin (N - 1 - k) ≃ {y // y ∈ W}) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨π, hπ⟩ => by
        ext y
        have hpos : (e (π.symm x)).val = k := by rw [← card_permBefore e π x, hπ]
        simp only [invFun, toFun, Equiv.trans_apply, Equiv.ofBijective_apply]
        split_ifs with hi hi'
        · simp
        · have : e y = e (π.symm x) := Fin.ext (hi'.trans hpos.symm)
          have hy : y = π.symm x := e.injective this
          rw [hy, Equiv.apply_symm_apply]
        · have hlt : (e y).val < N := (e y).isLt
          have hsub : k + 1 + ((e y).val - (k + 1)) = (e y).val := by omega
          have hfin : (⟨k + 1 + ((e y).val - (k + 1)), by omega⟩ : Fin N) = e y := Fin.ext hsub
          simp [hfin]
      right_inv := fun ⟨f, g⟩ => by
        refine Prod.ext (Equiv.ext fun i => Subtype.ext ?_) (Equiv.ext fun i => Subtype.ext ?_)
        · simp only [toFun, invFun, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.apply_symm_apply,
            Equiv.ofBijective_apply, i.isLt, ↓reduceDIte]
        · have h1 : ¬ (k + 1 + i.val < k) := by omega
          have h2 : ¬ (k + 1 + i.val = k) := by omega
          simp only [toFun, invFun, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.apply_symm_apply,
            Equiv.ofBijective_apply, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left] }
  have hcard1 : Fintype.card (Fin k ≃ {y // y ∈ V}) = k.factorial := by
    have eV : Fin k ≃ {y // y ∈ V} := Fintype.equivOfCardEq (by simp [k])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eV.symm),
      Fintype.card_perm, Fintype.card_fin]
  have hcard2 : Fintype.card (Fin (N - 1 - k) ≃ {y // y ∈ W}) = (N - 1 - k).factorial := by
    have eW : Fin (N - 1 - k) ≃ {y // y ∈ W} := Fintype.equivOfCardEq (by simp [hWcard])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (N - 1 - k))) eW.symm),
      Fintype.card_perm, Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr hEq, Fintype.card_prod, hcard1, hcard2]

/-- Double-counting identity between permutation prefixes and subset sums. -/
theorem sum_perm_before_card {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α))
    (P : α → Finset α → Prop) [∀ x, DecidablePred (P x)] :
    (∑ π : Equiv.Perm α, ((Finset.univ.filter (fun x => P x (permBefore e π x))).card : ℝ)) =
      ∑ x : α, ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
        ((V.card.factorial * (Fintype.card α - 1 - V.card).factorial : ℕ) : ℝ) := by
  have hnat :
      (∑ π : Equiv.Perm α, (Finset.univ.filter (fun x => P x (permBefore e π x))).card) =
        ∑ x : α, ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
          V.card.factorial * (Fintype.card α - 1 - V.card).factorial := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ π : Equiv.Perm α, (if P x (permBefore e π x) then 1 else 0)
        = ∑ V ∈ (Finset.univ.erase x).powerset,
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm α => permBefore e π x = V),
              (if P x (permBefore e π x) then 1 else 0) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm α => permBefore e π x)]
          intro π _
          rw [Finset.mem_powerset]
          intro y hy
          exact Finset.mem_erase.mpr ⟨fun h => notMem_permBefore e π x (h ▸ hy), Finset.mem_univ y⟩
      _ = ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
            (Finset.univ.filter (fun π : Equiv.Perm α => permBefore e π x = V)).card := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun V _ => ?_
          by_cases hP : P x V
          · rw [ite_eq_left hP, Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl fun π hπ => ?_
            rw [(Finset.mem_filter.mp hπ).2, ite_eq_left hP]
          · rw [ite_eq_right hP]
            refine Finset.sum_eq_zero fun π hπ => ?_
            rw [(Finset.mem_filter.mp hπ).2, ite_eq_right hP]
      _ = ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
            V.card.factorial * (Fintype.card α - 1 - V.card).factorial := by
          refine Finset.sum_congr rfl fun V hV => ?_
          have hsub : V ⊆ Finset.univ.erase x :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
          exact card_perm_before_eq e x V (fun hx => (Finset.mem_erase.mp (hsub hx)).1 rfl)
  exact_mod_cast hnat

/-! ## Section 2: Differentiability and Monotonicity of erasureEventProb -/

/-- Probability of an event `P` on `Finset (Cube n)` under independent `t`-erasure. -/
noncomputable def erasureEventProb {n : ℕ} (P : Finset (Fin n → Bool) → Prop)
    [DecidablePred P] (t : ℝ) : ℝ :=
  ∑ U ∈ Finset.univ.filter P, erasureProb t U

lemma differentiable_erasureEventProb {n : ℕ} (P : Finset (Fin n → Bool) → Prop) [DecidablePred P] :
    Differentiable ℝ (erasureEventProb P) := by
  unfold erasureEventProb erasureProb
  fun_prop

lemma continuous_erasureEventProb {n : ℕ} (P : Finset (Fin n → Bool) → Prop) [DecidablePred P] :
    Continuous (erasureEventProb P) :=
  (differentiable_erasureEventProb P).continuous

/-- Russo–Margulis derivative identity for erasureProb. -/
theorem hasDerivAt_erasureEventProb {n : ℕ} (P : Finset (Fin n → Bool) → Prop) [DecidablePred P]
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => erasureEventProb P s)
      (∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
        ((if P (insert x V) then (1 : ℝ) else 0) - (if P V then (1 : ℝ) else 0)) *
          t ^ V.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - 1 - V.card)) t := by
  set N := Fintype.card (Fin n → Bool)
  have hN2 : N = 2 ^ n := by simp [N]
  have hterm : ∀ U : Finset (Fin n → Bool),
      HasDerivAt (fun s : ℝ => s ^ U.card * (1 - s) ^ (N - U.card))
        ((U.card : ℝ) * t ^ (U.card - 1) * (1 - t) ^ (N - U.card) -
         ((N - U.card : ℕ) : ℝ) * t ^ U.card * (1 - t) ^ (N - U.card - 1)) t := by
    intro U
    have h1 : HasDerivAt (fun s : ℝ => s ^ U.card) ((U.card : ℝ) * t ^ (U.card - 1)) t := by
      cases hc : U.card with
      | zero => simpa [hc] using hasDerivAt_const t (1 : ℝ)
      | succ k => simpa [hc, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) t
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (N - U.card))
        (-(((N - U.card : ℕ) : ℝ) * (1 - t) ^ (N - U.card - 1))) t := by
      cases hc : N - U.card with
      | zero => simpa [hc] using hasDerivAt_const t (1 : ℝ)
      | succ k =>
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
          simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (1 : ℝ)
        convert hsub.pow (k + 1) using 1
        simp [Nat.cast_add, Nat.cast_one]
    convert h1.mul h2 using 1
    ring
  have hsum : HasDerivAt (fun s : ℝ => erasureEventProb P s)
      (∑ U ∈ Finset.univ.filter P,
        ((U.card : ℝ) * t ^ (U.card - 1) * (1 - t) ^ (N - U.card) -
         ((N - U.card : ℕ) : ℝ) * t ^ U.card * (1 - t) ^ (N - U.card - 1))) t := by
    unfold erasureEventProb erasureProb
    simp_rw [← hN2]
    exact HasDerivAt.fun_sum (fun U _ => hterm U)
  convert hsum using 1
  have hA : ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
      (if P (insert x V) then (1 : ℝ) else 0) * t ^ V.card * (1 - t) ^ (N - 1 - V.card) =
      ∑ U ∈ Finset.univ.filter P, (U.card : ℝ) * t ^ (U.card - 1) * (1 - t) ^ (N - U.card) := by
    calc ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
          (if P (insert x V) then (1 : ℝ) else 0) * t ^ V.card * (1 - t) ^ (N - 1 - V.card)
        = ∑ x : Fin n → Bool, ∑ U ∈ Finset.univ.filter (fun U => x ∈ U ∧ P U),
            t ^ (U.card - 1) * (1 - t) ^ (N - U.card) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter (p := fun V => P (insert x V))]
          refine Finset.sum_bij (fun V _ => insert x V) ?_ ?_ ?_ ?_
          · intro V hV
            have hP := (Finset.mem_filter.mp hV).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x V, hP⟩
          · intro V₁ hV₁ V₂ hV₂ h
            have hx1 : x ∉ V₁ := fun hx =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hV₁).1 hx)).1 rfl
            have hx2 : x ∉ V₂ := fun hx =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hV₂).1 hx)).1 rfl
            have := congrArg (fun S => S.erase x) h
            simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
          · intro U hU
            obtain ⟨hxU, hPU⟩ := (Finset.mem_filter.mp hU).2
            refine ⟨U.erase x, Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.insert_erase hxU⟩
            · rw [Finset.mem_powerset]; intro y hy
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
            · rwa [Finset.insert_erase hxU]
          · intro V hV
            have hxV : x ∉ V := fun hx =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hx)).1 rfl
            rw [Finset.card_insert_of_notMem hxV, Nat.add_sub_cancel, Nat.sub_sub, add_comm 1 V.card]
      _ = ∑ U ∈ Finset.univ.filter P, ∑ x ∈ U, t ^ (U.card - 1) * (1 - t) ^ (N - U.card) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hPU : P U
          · simp [hPU]
          · simp [hPU]
      _ = ∑ U ∈ Finset.univ.filter P, (U.card : ℝ) * t ^ (U.card - 1) * (1 - t) ^ (N - U.card) := by
          refine Finset.sum_congr rfl fun U _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hB : ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
      (if P V then (1 : ℝ) else 0) * t ^ V.card * (1 - t) ^ (N - 1 - V.card) =
      ∑ U ∈ Finset.univ.filter P, ((N - U.card : ℕ) : ℝ) * t ^ U.card * (1 - t) ^ (N - U.card - 1) := by
    calc ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
          (if P V then (1 : ℝ) else 0) * t ^ V.card * (1 - t) ^ (N - 1 - V.card)
        = ∑ x : Fin n → Bool, ∑ U ∈ Finset.univ.filter (fun U => x ∉ U ∧ P U),
            t ^ U.card * (1 - t) ^ (N - U.card - 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter (p := P)]
          refine Finset.sum_bij (fun V _ => V) ?_ ?_ ?_ ?_
          · intro V hV
            have hxV : x ∉ V := fun hx =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hx)).1 rfl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV, (Finset.mem_filter.mp hV).2⟩
          · intro _ _ _ _ h; exact h
          · intro U hU
            obtain ⟨hxU, hPU⟩ := (Finset.mem_filter.mp hU).2
            refine ⟨U, Finset.mem_filter.mpr ⟨?_, hPU⟩, rfl⟩
            rw [Finset.mem_powerset]; intro y hy
            exact Finset.mem_erase.mpr ⟨fun h => hxU (h ▸ hy), Finset.mem_univ y⟩
          · intro V _; rw [Nat.sub_sub, Nat.sub_sub, add_comm 1 V.card]
      _ = ∑ U ∈ Finset.univ.filter P, ∑ x ∈ Finset.univ \ U,
            t ^ U.card * (1 - t) ^ (N - U.card - 1) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hPU : P U
          · rw [ite_eq_left_iff.mpr (fun h => absurd hPU h)]
            have hfilt : Finset.univ \ U = Finset.univ.filter (fun x => x ∉ U) := by
              ext x; simp
            rw [hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => by simp [hPU]
          · simp [hPU]
      _ = ∑ U ∈ Finset.univ.filter P,
            ((N - U.card : ℕ) : ℝ) * t ^ U.card * (1 - t) ^ (N - U.card - 1) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            nsmul_eq_mul, mul_assoc]
  have hsplit :
      (∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
        ((if P (insert x V) then (1 : ℝ) else 0) - (if P V then (1 : ℝ) else 0)) *
          t ^ V.card * (1 - t) ^ (N - 1 - V.card)) =
      (∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
        (if P (insert x V) then (1 : ℝ) else 0) * t ^ V.card * (1 - t) ^ (N - 1 - V.card)) -
      (∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
        (if P V then (1 : ℝ) else 0) * t ^ V.card * (1 - t) ^ (N - 1 - V.card)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun V _ => by ring
  rw [hsplit, hA, hB, ← Finset.sum_sub_distrib]

theorem erasureEventProb_mono {n : ℕ} (P : Finset (Fin n → Bool) → Prop) [DecidablePred P]
    (hup : ∀ U V, U ⊆ V → P U → P V) :
    MonotoneOn (fun t : ℝ => erasureEventProb P t) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_erasureEventProb P).continuousOn
    (differentiable_erasureEventProb P).differentiableOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_erasureEventProb P t).deriv]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun V _ => ?_
  have hdiff : (0 : ℝ) ≤ (if P (insert x V) then (1 : ℝ) else 0) - (if P V then (1 : ℝ) else 0) := by
    by_cases hV : P V
    · rw [ite_eq_left hV, ite_eq_left (hup V (insert x V) (Finset.subset_insert x V) hV)]; norm_num
    · rw [ite_eq_right hV]; split_ifs <;> norm_num
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht.2)
  positivity

lemma erasureEventProb_nonneg {n : ℕ} (P : Finset (Fin n → Bool) → Prop) [DecidablePred P]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ erasureEventProb P t := by
  unfold erasureEventProb erasureProb
  refine Finset.sum_nonneg fun U _ => ?_
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

lemma erasureProb_sum_univ {n : ℕ} (t : ℝ) :
    ∑ U : Finset (Fin n → Bool),
      t ^ U.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - U.card) = 1 := by
  have h2 : (t + (1 - t)) ^ Fintype.card (Fin n → Bool) =
      ∑ U : Finset (Fin n → Bool),
        t ^ U.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - U.card) := by
    have hprod : ∏ _x : Fin n → Bool, (t + (1 - t)) =
        ∑ U ∈ (Finset.univ : Finset (Fin n → Bool)).powerset,
          (∏ _x ∈ U, t) * (∏ _x ∈ Finset.univ \ U, (1 - t)) := by
      rw [Finset.prod_add]
    simp only [Finset.prod_const, Finset.card_univ, Finset.card_sdiff, Finset.inter_univ,
      Finset.powerset_univ] at hprod
    exact hprod
  rw [← h2]; simp

lemma erasureEventProb_le_one {n : ℕ} (P : Finset (Fin n → Bool) → Prop) [DecidablePred P]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : erasureEventProb P t ≤ 1 := by
  calc erasureEventProb P t
      ≤ ∑ U : Finset (Fin n → Bool),
          t ^ U.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - U.card) := by
        unfold erasureEventProb erasureProb
        have hN2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
        simp_rw [← hN2]
        refine Finset.sum_le_univ_sum_of_nonneg fun U => ?_
        have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        positivity
    _ = 1 := erasureProb_sum_univ t

/-! ## Section 3: EXIT Function, Translation Invariance, Area Theorem, and Lemma 4 -/

noncomputable def exitFunc {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    (x : Fin n → Bool) (t : ℝ) : ℝ :=
  erasureEventProb (fun U => ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x U) t

lemma exitFunc_eq_sum_erase {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    (x : Fin n → Bool) (t : ℝ) :
    exitFunc C x t =
      ∑ V ∈ (Finset.univ.erase x).powerset.filter
        (fun V => ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x V),
        t ^ V.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - 1 - V.card) := by
  set N := Fintype.card (Fin n → Bool)
  set Q : Finset (Fin n → Bool) → Prop :=
    fun U => ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x U
  have hQ_ins : ∀ V : Finset (Fin n → Bool), Q (insert x V) ↔ Q V := by
    intro V; simp [Q]
  unfold exitFunc erasureEventProb erasureProb
  have hN2 : N = 2 ^ n := by simp [N]
  simp_rw [← hN2]
  have hpart :
      ∑ U ∈ Finset.univ.filter Q, t ^ U.card * (1 - t) ^ (N - U.card) =
      ∑ V ∈ (Finset.univ.erase x).powerset.filter Q,
        (t ^ V.card * (1 - t) ^ (N - V.card) +
         t ^ (V.card + 1) * (1 - t) ^ (N - (V.card + 1))) := by
    rw [Finset.sum_add_distrib]
    have hsplit : Finset.univ.filter Q =
        (Finset.univ.filter (fun U => Q U ∧ x ∉ U)) ∪
        (Finset.univ.filter (fun U => Q U ∧ x ∈ U)) := by
      ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x ∈ U <;> simp [hx]
    have hdisj : Disjoint (Finset.univ.filter (fun U => Q U ∧ x ∉ U))
        (Finset.univ.filter (fun U => Q U ∧ x ∈ U)) := by
      rw [Finset.disjoint_left]
      intro U h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun U _ => U) ?_ ?_ ?_ ?_
      · intro U hU
        obtain ⟨hQU, hxU⟩ := (Finset.mem_filter.mp hU).2
        refine Finset.mem_filter.mpr ⟨?_, hQU⟩
        rw [Finset.mem_powerset]; intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hxU (h ▸ hy), Finset.mem_univ y⟩
      · intro _ _ _ _ h; exact h
      · intro V hV
        have hxV : x ∉ V := fun hx =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hx)).1 rfl
        exact ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hV).2, hxV⟩, rfl⟩
      · intro _ _; rfl
    · refine Finset.sum_bij (fun U _ => U.erase x) ?_ ?_ ?_ ?_
      · intro U hU
        obtain ⟨hQU, hxU⟩ := (Finset.mem_filter.mp hU).2
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_powerset]; intro y hy
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
        · rwa [← hQ_ins (U.erase x), Finset.insert_erase hxU]
      · intro U₁ hU₁ U₂ hU₂ h
        have hx1 := (Finset.mem_filter.mp hU₁).2.2
        have hx2 := (Finset.mem_filter.mp hU₂).2.2
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, h]
      · intro V hV
        have hxV : x ∉ V := fun hx =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hx)).1 rfl
        refine ⟨insert x V, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hQ_ins V).mpr (Finset.mem_filter.mp hV).2, Finset.mem_insert_self x V⟩,
          Finset.erase_insert hxV⟩
      · intro U hU
        have hxU := (Finset.mem_filter.mp hU).2.2
        rw [Finset.card_erase_add_one hxU]
  rw [hpart]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hsub : V ⊆ Finset.univ.erase x := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
  have hVle : V.card ≤ N - 1 := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at this
  have hN1 : N - V.card = (N - 1 - V.card) + 1 := by
    have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  have hN2 : N - (V.card + 1) = N - 1 - V.card := by omega
  rw [hN1, hN2, pow_succ, pow_succ]
  ring

theorem prob_mem_supp_erasureSubcode {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    (x : Fin n → Bool) (t : ℝ) :
    erasureEventProb (fun U => ∃ w ∈ erasureSubcode C U, w x = 1) t = t * exitFunc C x t := by
  set N := Fintype.card (Fin n → Bool)
  rw [exitFunc_eq_sum_erase, Finset.mul_sum]
  unfold erasureEventProb erasureProb
  have hN2 : N = 2 ^ n := by simp [N]
  simp_rw [← hN2]
  refine Finset.sum_bij (fun U _ => U.erase x) ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨w, hw, hwx⟩ := (Finset.mem_filter.mp hU).2
    have hxU : x ∈ U := hw.2 x (by rw [hwx]; exact one_ne_zero)
    refine Finset.mem_filter.mpr ⟨?_, w, hw.1, hwx, fun y hy => ?_⟩
    · rw [Finset.mem_powerset]; intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
    · rw [Finset.insert_erase hxU]; exact hw.2 y hy
  · intro U₁ hU₁ U₂ hU₂ h
    obtain ⟨w₁, hw₁, hwx₁⟩ := (Finset.mem_filter.mp hU₁).2
    obtain ⟨w₂, hw₂, hwx₂⟩ := (Finset.mem_filter.mp hU₂).2
    have hx1 : x ∈ U₁ := hw₁.2 x (by rw [hwx₁]; exact one_ne_zero)
    have hx2 : x ∈ U₂ := hw₂.2 x (by rw [hwx₂]; exact one_ne_zero)
    rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, h]
  · intro V hV
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
    have hxV : x ∉ V := fun hx => (Finset.mem_erase.mp (hsub hx)).1 rfl
    obtain ⟨w, hwC, hwx, hsupp⟩ := (Finset.mem_filter.mp hV).2
    exact ⟨insert x V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hwC, hsupp⟩, hwx⟩,
      Finset.erase_insert hxV⟩
  · intro U hU
    obtain ⟨w, hw, hwx⟩ := (Finset.mem_filter.mp hU).2
    have hxU : x ∈ U := hw.2 x (by rw [hwx]; exact one_ne_zero)
    have hcard : U.card = (U.erase x).card + 1 := (Finset.card_erase_add_one hxU).symm
    have hN : N - ((U.erase x).card + 1) = N - 1 - (U.erase x).card := by omega
    rw [hcard, hN, pow_succ]
    ring

def xorTrans {n : ℕ} (c : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x i := xor (x i) (c i)
  invFun x i := xor (x i) (c i)
  left_inv x := by ext i; dsimp; cases x i <;> cases c i <;> rfl
  right_inv x := by ext i; dsimp; cases x i <;> cases c i <;> rfl

lemma rmCode_comp_xorTrans {n k : ℕ} (c : Fin n → Bool)
    {w : (Fin n → Bool) → ZMod 2} (hw : w ∈ rmCode n k) :
    (fun x => w (xorTrans c x)) ∈ rmCode n k := by
  let compLin : ((Fin n → Bool) → ZMod 2) →ₗ[ZMod 2] ((Fin n → Bool) → ZMod 2) :=
    { toFun := fun f x => f (xorTrans c x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change compLin w ∈ rmCode n k
  have hmap : Submodule.map compLin (rmCode n k) ≤ rmCode n k := by
    unfold rmCode
    rw [Submodule.map_span_le]
    rintro _ ⟨S, rfl⟩
    have hS : S.1.card ≤ k := S.2
    have hexp : compLin (rmMonomial S.1) =
        ∑ T ∈ S.1.powerset,
          (if ∀ i ∈ S.1 \ T, c i = true then (1 : ZMod 2) else 0) • rmMonomial T := by
      ext x
      simp only [compLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have hprod : rmMonomial S.1 (xorTrans c x) =
          ∏ i ∈ S.1, ((if x i = true then (1 : ZMod 2) else 0) +
                    (if c i = true then (1 : ZMod 2) else 0)) := by
        unfold rmMonomial
        by_cases hall : ∀ i ∈ S.1, xorTrans c x i = true
        · rw [ite_eq_left hall]
          symm
          refine Finset.prod_eq_one fun i hi => ?_
          have hxi := hall i hi
          dsimp [xorTrans] at hxi
          cases hx : x i <;> cases hc : c i <;> simp [hx, hc] at hxi ⊢
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨i₀, hi₀, hne⟩ := hall
          symm
          refine Finset.prod_eq_zero hi₀ ?_
          dsimp [xorTrans] at hne
          cases hx : x i₀ <;> cases hc : c i₀ <;> simp [hx, hc] at hne ⊢
          decide
      rw [hprod, Finset.prod_add]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT1 : ∏ i ∈ T, (if x i = true then (1 : ZMod 2) else 0) = rmMonomial T x := by
        unfold rmMonomial
        by_cases hall : ∀ i ∈ T, x i = true
        · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun i hi => by rw [ite_eq_left (hall i hi)]
        · rw [ite_eq_right hall]; push Not at hall; obtain ⟨i, hi, hne⟩ := hall
          exact Finset.prod_eq_zero hi (by rw [ite_eq_right hne])
      have hT2 : ∏ i ∈ S.1 \ T, (if c i = true then (1 : ZMod 2) else 0) =
          if ∀ i ∈ S.1 \ T, c i = true then (1 : ZMod 2) else 0 := by
        by_cases hall : ∀ i ∈ S.1 \ T, c i = true
        · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun i hi => by rw [ite_eq_left (hall i hi)]
        · rw [ite_eq_right hall]; push Not at hall; obtain ⟨i, hi, hne⟩ := hall
          exact Finset.prod_eq_zero hi (by rw [ite_eq_right hne])
      rw [hT1, hT2, mul_comm]
    rw [hexp]
    refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨T, (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS⟩, rfl⟩
  exact hmap (Submodule.mem_map_of_mem hw)

theorem exitFunc_rmCode_eq (n k : ℕ) (x y : Fin n → Bool) (t : ℝ) :
    exitFunc (rmCode n k) x t = exitFunc (rmCode n k) y t := by
  let c : Fin n → Bool := fun i => xor (x i) (y i)
  have hcy : xorTrans c y = x := by ext i; dsimp [xorTrans, c]; cases x i <;> cases y i <;> rfl
  have hcx : xorTrans c x = y := by ext i; dsimp [xorTrans, c]; cases x i <;> cases y i <;> rfl
  have hinv : ∀ z, xorTrans c (xorTrans c z) = z := fun z => (xorTrans c).left_inv z
  unfold exitFunc erasureEventProb erasureProb
  refine Finset.sum_bij (fun U _ => U.map (xorTrans c).toEmbedding) ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨w, hw, hwx, hsupp⟩ := (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => w (xorTrans c z),
      rmCode_comp_xorTrans c hw, ?_, fun z hz => ?_⟩
    · dsimp only; rw [hcy]; exact hwx
    · have hmem := hsupp (xorTrans c z) hz
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · left
        have := congrArg (xorTrans c) h
        rwa [hinv, hcx] at this
      · right
        rw [Finset.mem_map]
        exact ⟨xorTrans c z, h, by simp [hinv]⟩
  · intro U₁ _ U₂ _ h
    ext z
    have := congrArg (fun S => xorTrans c z ∈ S) h
    simpa using this
  · intro V hV
    obtain ⟨w, hw, hwy, hsupp⟩ := (Finset.mem_filter.mp hV).2
    refine ⟨V.map (xorTrans c).toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun z => w (xorTrans c z), rmCode_comp_xorTrans c hw, ?_, fun z hz => ?_⟩, ?_⟩
    · dsimp only; rw [hcx]; exact hwy
    · have hmem := hsupp (xorTrans c z) hz
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · left
        have := congrArg (xorTrans c) h
        rwa [hinv, hcy] at this
      · right
        rw [Finset.mem_map]
        exact ⟨xorTrans c z, h, by simp [hinv]⟩
    · ext z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; rwa [hinv]
      · intro hz; exact ⟨xorTrans c z, ⟨z, hz, rfl⟩, hinv z⟩
  · intro U _; rw [Finset.card_map]

noncomputable def rmExitFunc (n k : ℕ) (t : ℝ) : ℝ :=
  exitFunc (rmCode n k) (fun _ => false) t

lemma exitFunc_rmCode_eq_rmExitFunc (n k : ℕ) (x : Fin n → Bool) (t : ℝ) :
    exitFunc (rmCode n k) x t = rmExitFunc n k t :=
  exitFunc_rmCode_eq n k x (fun _ => false) t

lemma rmExitFunc_mono (n k : ℕ) : MonotoneOn (rmExitFunc n k) (Set.Icc 0 1) := by
  refine erasureEventProb_mono _ ?_
  rintro U V hUV ⟨w, hw, hwx, hsupp⟩
  exact ⟨w, hw, hwx, fun y hy => Finset.insert_subset_insert _ hUV (hsupp y hy)⟩

lemma rmExitFunc_pos (n k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < rmExitFunc n k t := by
  rw [rmExitFunc, exitFunc_eq_sum_erase]
  have h1mem : (rmMonomial (∅ : Finset (Fin n))) ∈ rmCode n k :=
    Submodule.subset_span ⟨⟨∅, by simp⟩, rfl⟩
  have hall_mem : Finset.univ.erase (fun _ : Fin n => false) ∈
      (Finset.univ.erase (fun _ : Fin n => false)).powerset.filter
        (fun V => ∃ w ∈ rmCode n k, w (fun _ => false) = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert (fun _ : Fin n => false) V) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      rmMonomial ∅, h1mem, by simp [rmMonomial], fun y _ => by
        rw [Finset.insert_erase (Finset.mem_univ _)]; exact Finset.mem_univ y⟩
  have hle := Finset.single_le_sum
    (f := fun V : Finset (Fin n → Bool) =>
      t ^ V.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - 1 - V.card))
    (fun V _ => by have : 0 ≤ 1 - t := sub_nonneg.mpr ht1; positivity) hall_mem
  have hcard : (Finset.univ.erase (fun _ : Fin n => false)).card =
      Fintype.card (Fin n → Bool) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hcard, Nat.sub_self, pow_zero, mul_one] at hle
  exact lt_of_lt_of_le (pow_pos ht0 _) hle

lemma finrank_erasureSubcode_insert {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    (V : Finset (Fin n → Bool)) (x : Fin n → Bool) (hxV : x ∉ V) :
    Module.finrank (ZMod 2) (erasureSubcode C (insert x V)) =
      Module.finrank (ZMod 2) (erasureSubcode C V) +
        (if ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x V then 1 else 0) := by
  let evalX : erasureSubcode C (insert x V) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => w.1 x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank (ZMod 2) (LinearMap.ker evalX) =
      Module.finrank (ZMod 2) (erasureSubcode C V) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun w => ⟨w.1.1, w.1.2.1, fun y hy => by
          have hmem := w.1.2.2 y hy
          rw [Finset.mem_insert] at hmem
          rcases hmem with rfl | h
          · exact absurd w.2 hy
          · exact h⟩
        invFun := fun w => ⟨⟨w.1, w.2.1, fun y hy =>
          Finset.mem_insert_of_mem (w.2.2 y hy)⟩, by
            change w.1 x = 0
            by_contra hne
            exact hxV (w.2.2 x hne)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker evalX
  rw [hker] at hrn
  by_cases hex : ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x V
  · rw [ite_eq_left hex]
    obtain ⟨w, hwC, hwx, hsupp⟩ := hex
    have htop : LinearMap.range evalX = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro a
      exact ⟨a • ⟨w, hwC, hsupp⟩, by simp [evalX, hwx]⟩
    rw [htop, finrank_top, Module.finrank_self] at hrn
    omega
  · rw [ite_eq_right hex, add_zero]
    have hbot : LinearMap.range evalX = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro a ⟨⟨w, hwC, hsupp⟩, rfl⟩
      by_contra ha
      have h1 : w x = 1 := by
        change w x ≠ 0 at ha
        generalize hwx : w x = v at ha ⊢
        fin_cases v
        · exact absurd rfl ha
        · rfl
      exact hex ⟨w, hwC, h1, hsupp⟩
    rw [hbot, finrank_bot, zero_add] at hrn
    exact hrn.symm

/-- **EXIT Area Theorem**: ∑_x ∫_0^1 h_x(t) dt = dim C. -/
private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hrest : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      have h1 : IntervalIntegrable (∑ j ∈ s, f j) volume a b :=
        IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
      convert h1 using 1; ext t; simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hrest,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem sum_integral_exitFunc_eq_finrank {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) :
    ∑ x : Fin n → Bool, ∫ t in (0 : ℝ)..1, exitFunc C x t =
      (Module.finrank (ZMod 2) C : ℝ) := by
  let N := Fintype.card (Fin n → Bool)
  let e : (Fin n → Bool) ≃ Fin N := Fintype.equivFin (Fin n → Bool)
  let P : (Fin n → Bool) → Finset (Fin n → Bool) → Prop :=
    fun x V => ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x V
  have hstep1 : ∀ x : Fin n → Bool, ∫ t in (0 : ℝ)..1, exitFunc C x t =
      ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
        ((V.card.factorial * (N - 1 - V.card).factorial : ℕ) : ℝ) / ((N.factorial : ℕ) : ℝ) := by
    intro x
    simp_rw [exitFunc_eq_sum_erase]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun V hV => ?_
      rw [integral_pow_mul_one_sub_pow]
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
      have hVle : V.card ≤ N - 1 := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at this
      have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨x⟩
      have hsum : V.card + (N - 1 - V.card) + 1 = N := by omega
      rw [hsum]
    · intro V _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [Finset.sum_congr rfl (fun x _ => hstep1 x)]
  have hdiv : (∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
        ((V.card.factorial * (N - 1 - V.card).factorial : ℕ) : ℝ) / ((N.factorial : ℕ) : ℝ)) =
      (∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset.filter (P x),
        ((V.card.factorial * (N - 1 - V.card).factorial : ℕ) : ℝ)) / ((N.factorial : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_div _ _ _).symm
  rw [hdiv, ← sum_perm_before_card e P]
  have hperm_eq : ∀ π : Equiv.Perm (Fin n → Bool),
      ((Finset.univ.filter (fun x => P x (permBefore e π x))).card : ℝ) =
        (Module.finrank (ZMod 2) C : ℝ) := by
    intro π
    let pref : ℕ → Finset (Fin n → Bool) := fun r =>
      Finset.univ.filter (fun y => (e (π.symm y)).val < r)
    have hpref0 : pref 0 = ∅ := by ext y; simp [pref]
    have hprefN : pref N = Finset.univ := by
      ext y; simp [pref]
    have hstep : ∀ r (hr : r < N),
        pref (r + 1) = insert (π (e.symm ⟨r, hr⟩)) (pref r) := by
      intro r hr
      ext y
      simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hy
        by_cases heq : (e (π.symm y)).val = r
        · left
          have hfin : e (π.symm y) = ⟨r, hr⟩ := Fin.ext heq
          rw [← hfin, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        · right; omega
      · rintro (rfl | hy)
        · simp
        · omega
    have hnotmem : ∀ r (hr : r < N), π (e.symm ⟨r, hr⟩) ∉ pref r := by
      intro r hr; simp [pref]
    have hbef : ∀ r (hr : r < N), permBefore e π (π (e.symm ⟨r, hr⟩)) = pref r := by
      intro r hr
      ext y
      simp [permBefore, pref, Fin.lt_def]
    have hdim_step : ∀ r (hr : r < N),
        Module.finrank (ZMod 2) (erasureSubcode C (pref (r + 1))) =
          Module.finrank (ZMod 2) (erasureSubcode C (pref r)) +
            (if P (π (e.symm ⟨r, hr⟩)) (permBefore e π (π (e.symm ⟨r, hr⟩))) then 1 else 0) := by
      intro r hr
      rw [hstep r hr, hbef r hr]
      exact finrank_erasureSubcode_insert C (pref r) (π (e.symm ⟨r, hr⟩)) (hnotmem r hr)
    have htel : ∀ (m : ℕ) (hm : m ≤ N),
        Module.finrank (ZMod 2) (erasureSubcode C (pref m)) =
          ∑ r : Fin m, if P (π (e.symm ⟨r.val, lt_of_lt_of_le r.isLt hm⟩))
              (permBefore e π (π (e.symm ⟨r.val, lt_of_lt_of_le r.isLt hm⟩))) then 1 else 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        have hbot : erasureSubcode C ∅ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro w hw; ext y; by_contra hne; exact Finset.notMem_empty y (hw.2 y hne)
        rw [hpref0, hbot, finrank_bot]
      | succ m ih =>
        intro hm
        rw [hdim_step m hm, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
        rfl
    have hN := htel N le_rfl
    have hCeq : erasureSubcode C Finset.univ = C := by
      ext w; simp [erasureSubcode]
    rw [hprefN, hCeq] at hN
    have hbij : (Finset.univ.filter (fun x => P x (permBefore e π x))).card =
        ∑ r : Fin N, if P (π (e.symm r)) (permBefore e π (π (e.symm r))) then 1 else 0 := by
      rw [Finset.card_filter]
      exact (Equiv.sum_comp (e.symm.trans π) (fun x => if P x (permBefore e π x) then 1 else 0)).symm
    exact_mod_cast hbij.trans hN.symm
  simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  change ((N.factorial : ℕ) : ℝ) * (Module.finrank (ZMod 2) C : ℝ) / ((N.factorial : ℕ) : ℝ) =
    (Module.finrank (ZMod 2) C : ℝ)
  have hfac : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp

theorem integral_rmExitFunc_eq (n k : ℕ) :
    ∫ t in (0 : ℝ)..1, rmExitFunc n k t =
      (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n) := by
  have hsum := sum_integral_exitFunc_eq_finrank (rmCode n k)
  simp_rw [exitFunc_rmCode_eq_rmExitFunc] at hsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
  rw [hcard] at hsum
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [eq_div_iff h2pos.ne', mul_comm]
  exact hsum

/-- **Anthony (2026) Lemma 4**: From the derivative lower bound on [1/4, 3/4] and
    g = 1/2 - dim RM(n, k) / 2^n ∈ (0, 1/6], we obtain
    rmExitFunc n k (1/2 + g/2) ≤ exp(-(c₁ / 5) * n * g * log n). -/
theorem rmExitFunc_le_exp_of_deriv_bound {n k : ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hn : 1 ≤ n)
    (hderiv : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      c₁ * (n : ℝ) * Real.log (n : ℝ) * rmExitFunc n k t * (1 - rmExitFunc n k t) ≤
        deriv (rmExitFunc n k) t)
    (hg0 : 0 < 1 / 2 - (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n))
    (hg16 : 1 / 2 - (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n) ≤ 1 / 6) :
    rmExitFunc n k (1 / 2 + (1 / 2 - (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n)) / 2) ≤
      Real.exp (-(c₁ / 5) * (n : ℝ) *
        (1 / 2 - (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n)) *
        Real.log (n : ℝ)) := by
  set h := rmExitFunc n k
  set g : ℝ := 1 / 2 - (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n)
  set q : ℝ := 1 / 2 + g / 2
  have hg0' : 0 < g := hg0
  have hg16' : g ≤ 1 / 6 := hg16
  have hq_def : q = 1 / 2 + g / 2 := rfl
  have hq_lo : (1 / 4 : ℝ) ≤ q := by linarith
  have hq_hi : q ≤ (3 / 4 : ℝ) := by linarith
  have hcont : Continuous h := continuous_erasureEventProb _
  have hcont1 : Continuous (fun t : ℝ => 1 - h t) := continuous_const.sub hcont
  have hdiff : Differentiable ℝ h := differentiable_erasureEventProb _
  have harea : ∫ t in (0 : ℝ)..1, (1 - h t) = 1 / 2 + g := by
    rw [intervalIntegral.integral_sub ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable _ _)
      (hcont.intervalIntegrable (μ := volume) _ _), intervalIntegral.integral_const, smul_eq_mul,
      integral_rmExitFunc_eq]
    dsimp [g]; ring
  have hq1_ge : g / 2 ≤ ∫ t in q..1, (1 - h t) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable (μ := volume) 0 q)
      (hcont1.intervalIntegrable (μ := volume) q 1)
    have h0q_le : ∫ t in (0 : ℝ)..q, (1 - h t) ≤ q := by
      have h1 : ∫ t in (0 : ℝ)..q, (1 - h t) ≤ ∫ _t in (0 : ℝ)..q, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcont1.intervalIntegrable _ _)
          ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable _ _) fun t ht => ?_
        have hnn : 0 ≤ h t := erasureEventProb_nonneg _ ht.1 (by linarith [ht.2])
        linarith
      simpa using h1
    linarith
  have hq34_ge : g / 5 ≤ ∫ t in q..(3 / 4 : ℝ), (1 - h t) := by
    have hI1 : ((3 / 4 : ℝ) - q) * (1 - h (3 / 4)) ≤ ∫ t in q..(3 / 4 : ℝ), (1 - h t) := by
      have hm := intervalIntegral.integral_mono_on (a := q) (b := (3 / 4 : ℝ)) hq_hi
        ((continuous_const : Continuous fun _ : ℝ => 1 - h (3 / 4)).intervalIntegrable (μ := volume) q (3 / 4))
        (hcont1.intervalIntegrable (μ := volume) q (3 / 4)) fun t ht => by
          have hle := rmExitFunc_mono n k ⟨by linarith [ht.1], by linarith [ht.2]⟩
            ⟨by norm_num, by norm_num⟩ ht.2
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm; exact hm
    have hI2 : ∫ t in (3 / 4 : ℝ)..1, (1 - h t) ≤ (1 - 3 / 4 : ℝ) * (1 - h (3 / 4)) := by
      have hm := intervalIntegral.integral_mono_on (a := (3 / 4 : ℝ)) (b := 1) (by norm_num)
        (hcont1.intervalIntegrable (μ := volume) (3 / 4) 1)
        ((continuous_const : Continuous fun _ : ℝ => 1 - h (3 / 4)).intervalIntegrable (μ := volume) (3 / 4) 1) fun t ht => by
          have hle := rmExitFunc_mono n k ⟨by norm_num, by norm_num⟩
            ⟨by linarith [ht.1], ht.2⟩ ht.1
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm; exact hm
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable (μ := volume) q (3 / 4))
      (hcont1.intervalIntegrable (μ := volume) (3 / 4) 1)
    have hcross : ((3 / 4 : ℝ) - q) * (∫ t in (3 / 4 : ℝ)..1, (1 - h t)) ≤
        (1 - 3 / 4 : ℝ) * (∫ t in q..(3 / 4 : ℝ), (1 - h t)) := by
      nlinarith [hI1, hI2]
    have hrat : ((3 / 4 : ℝ) - q) * (∫ t in q..1, (1 - h t)) ≤
        (1 - q) * (∫ t in q..(3 / 4 : ℝ), (1 - h t)) := by
      nlinarith [hadd, hcross]
    have h1mq_pos : 0 < 1 - q := by linarith
    have hcoef : (2 / 5 : ℝ) * (1 - q) ≤ (3 / 4 : ℝ) - q := by linarith
    nlinarith
  have hlog_deriv : ∀ t ∈ Set.uIcc q (3 / 4 : ℝ),
      HasDerivAt (fun s => Real.log (h s)) (deriv h t / h t) t := by
    intro t ht
    rw [Set.uIcc_of_le hq_hi] at ht
    have hpos : 0 < h t := rmExitFunc_pos n k (by linarith [ht.1]) (by linarith [ht.2])
    exact (hdiff t).hasDerivAt.log hpos.ne'
  have hlog_int : IntervalIntegrable (fun t => deriv h t / h t) volume q (3 / 4) := by
    have hcont_deriv : Continuous (deriv h) := by
      have heq : deriv h = fun t =>
          ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset,
            ((if ∃ w ∈ rmCode n k, w (fun _ => false) = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert (fun _ => false) (insert x V) then (1 : ℝ) else 0) -
             (if ∃ w ∈ rmCode n k, w (fun _ => false) = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert (fun _ => false) V then (1 : ℝ) else 0)) *
              t ^ V.card * (1 - t) ^ (Fintype.card (Fin n → Bool) - 1 - V.card) := by
        ext t; exact (hasDerivAt_erasureEventProb _ t).deriv
      rw [heq]; fun_prop
    have hco : ContinuousOn (fun t => deriv h t / h t) (Set.uIcc q (3 / 4 : ℝ)) := by
      rw [Set.uIcc_of_le hq_hi]
      refine hcont_deriv.continuousOn.div hcont.continuousOn fun t ht => ?_
      exact (rmExitFunc_pos n k (by linarith [ht.1]) (by linarith [ht.2])).ne'
    exact hco.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hlog_int
  have hmono_int :
      ∫ t in q..(3 / 4 : ℝ), c₁ * (n : ℝ) * Real.log (n : ℝ) * (1 - h t) ≤
        ∫ t in q..(3 / 4 : ℝ), deriv h t / h t := by
    refine intervalIntegral.integral_mono_on hq_hi
      ((continuous_const.mul (continuous_const.sub hcont)).intervalIntegrable _ _)
      hlog_int fun t ht => ?_
    have hpos : 0 < h t := rmExitFunc_pos n k (by linarith [ht.1]) (by linarith [ht.2])
    rw [le_div_iff₀ hpos]
    have hd := hderiv t ⟨by linarith [ht.1], ht.2⟩
    linarith
  rw [intervalIntegral.integral_const_mul, hftc] at hmono_int
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog34_le : Real.log (h (3 / 4)) ≤ 0 :=
    Real.log_nonpos (erasureEventProb_nonneg _ (by norm_num) (by norm_num))
      (erasureEventProb_le_one _ (by norm_num) (by norm_num))
  have hlogq_le : Real.log (h q) ≤ -(c₁ / 5) * (n : ℝ) * g * Real.log (n : ℝ) := by
    have hmul : (c₁ / 5) * (n : ℝ) * g * Real.log (n : ℝ) ≤
        c₁ * (n : ℝ) * Real.log (n : ℝ) * ∫ t in q..(3 / 4 : ℝ), (1 - h t) := by
      have hc : 0 ≤ c₁ * (n : ℝ) * Real.log (n : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hq34_ge hc
      linarith
    linarith
  have hq_pos : 0 < h q := rmExitFunc_pos n k (by linarith) (by linarith)
  calc h q = Real.exp (Real.log (h q)) := (Real.exp_log hq_pos).symm
    _ ≤ Real.exp (-(c₁ / 5) * (n : ℝ) * g * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlogq_le

/-! ## Section 4: Generalized Hamming Weights, PSZ eq. (10), Lemma 5, and Markov Bound -/

/-- Support of a binary linear subcode `E`: coordinates where some codeword in `E` is non-zero. -/
noncomputable def codeSupp {n : ℕ} (E : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∃ w ∈ E, w x ≠ 0)

lemma finrank_le_card_codeSupp {n : ℕ}
    (E : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) :
    Module.finrank (ZMod 2) E ≤ (codeSupp E).card := by
  let rest : E →ₗ[ZMod 2] ({x // x ∈ codeSupp E} → ZMod 2) :=
    { toFun := fun w x => w.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective rest := by
    intro w₁ w₂ h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ codeSupp E
    · exact congrFun h ⟨x, hx⟩
    · simp only [codeSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        not_not] at hx
      rw [hx w₁.1 w₁.2, hx w₂.1 w₂.2]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

/-- The `j`-th generalized Hamming weight `d_j(C)` of a binary linear code `C`. -/
noncomputable def genHammingWeight {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) (j : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ E ≤ C, Module.finrank (ZMod 2) E = j ∧ (codeSupp E).card = m}

lemma genHammingWeight_le_card_codeSupp {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    {E : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)} (hEC : E ≤ C) :
    genHammingWeight C (Module.finrank (ZMod 2) E) ≤ (codeSupp E).card :=
  Nat.sInf_le ⟨E, hEC, rfl, rfl⟩

lemma le_genHammingWeight_of_exists {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) {j : ℕ}
    (hex : ∃ E ≤ C, Module.finrank (ZMod 2) E = j) :
    j ≤ genHammingWeight C j := by
  obtain ⟨E₀, hE₀, hdim₀⟩ := hex
  refine le_csInf ⟨(codeSupp E₀).card, E₀, hE₀, hdim₀, rfl⟩ ?_
  rintro m ⟨E, _, hdim, rfl⟩
  rw [← hdim]
  exact finrank_le_card_codeSupp E

/-- `f_j(t) = Pr(dim C_{U_t} ≥ j)`. -/
noncomputable def dimTailProb {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) (j : ℕ) (t : ℝ) : ℝ :=
  erasureEventProb (fun U => j ≤ Module.finrank (ZMod 2) (erasureSubcode C U)) t

lemma dimTailProb_mono {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) (j : ℕ) :
    MonotoneOn (dimTailProb C j) (Set.Icc 0 1) := by
  refine erasureEventProb_mono _ ?_
  intro U V hUV hU
  have hle : erasureSubcode C U ≤ erasureSubcode C V := fun w hw =>
    ⟨hw.1, fun y hy => hUV (hw.2 y hy)⟩
  exact hU.trans (Submodule.finrank_mono hle)

lemma dimTailProb_one_eq_blockErasureFailProb {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) (t : ℝ) :
    dimTailProb C 1 t = blockErasureFailProb C t := by
  unfold dimTailProb erasureEventProb blockErasureFailProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hiff : 1 ≤ Module.finrank (ZMod 2) (erasureSubcode C U) ↔
      ∃ w ∈ erasureSubcode C U, w ≠ 0 := by
    constructor
    · intro h
      have hpos : 0 < Module.finrank (ZMod 2) (erasureSubcode C U) := by omega
      have : Nontrivial (erasureSubcode C U) := Module.finrank_pos_iff.mp hpos
      obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : erasureSubcode C U)
      exact ⟨w, hw, fun h0 => hne (Subtype.ext h0)⟩
    · rintro ⟨w, hw, hne⟩
      have hnt : Nontrivial (erasureSubcode C U) :=
        ⟨⟨w, hw⟩, 0, fun h => hne (congrArg Subtype.val h)⟩
      exact Module.finrank_pos_iff.mpr hnt
  by_cases h : 1 ≤ Module.finrank (ZMod 2) (erasureSubcode C U)
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
      ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp h) hn)]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
      ite_eq_right_iff.mpr (fun hp => absurd (hiff.mpr hp) h)]

lemma dimTailProb_sub_succ {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) (j : ℕ) (t : ℝ) :
    dimTailProb C j t - dimTailProb C (j + 1) t =
      erasureEventProb (fun U => Module.finrank (ZMod 2) (erasureSubcode C U) = j) t := by
  unfold dimTailProb erasureEventProb
  have hpart :
      Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        j ≤ Module.finrank (ZMod 2) (erasureSubcode C U)) =
      Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        Module.finrank (ZMod 2) (erasureSubcode C U) = j) ∪
      Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        j + 1 ≤ Module.finrank (ZMod 2) (erasureSubcode C U)) := by
    ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        Module.finrank (ZMod 2) (erasureSubcode C U) = j))
      (Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        j + 1 ≤ Module.finrank (ZMod 2) (erasureSubcode C U))) := by
    rw [Finset.disjoint_left]
    intro U h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_right]

/-- **Pfister–Sprumont–Zémor (2016) equation (10)**:
    `∫_0^1 (f_j(t) - f_{j+1}(t)) dt ≤ 1 / d_j(C)` for every `j ≥ 1`. -/
theorem integral_dimTailProb_sub_le {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2)) {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in (0 : ℝ)..1, (dimTailProb C j t - dimTailProb C (j + 1) t) ≤
      1 / (genHammingWeight C j : ℝ) := by
  set A := Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
    Module.finrank (ZMod 2) (erasureSubcode C U) = j)
  by_cases hA : A.Nonempty
  · obtain ⟨U₀, hU₀⟩ := hA
    have hdimU₀ : Module.finrank (ZMod 2) (erasureSubcode C U₀) = j := (Finset.mem_filter.mp hU₀).2
    have hEC₀ : erasureSubcode C U₀ ≤ C := fun w hw => hw.1
    have hdj_pos : 0 < (genHammingWeight C j : ℝ) := by
      have : 1 ≤ genHammingWeight C j := hj.trans (le_genHammingWeight_of_exists C ⟨_, hEC₀, hdimU₀⟩)
      exact_mod_cast (by omega : 0 < genHammingWeight C j)
    rw [le_div_iff₀ hdj_pos]
    let N := Fintype.card (Fin n → Bool)
    have hN2 : N = 2 ^ n := by simp [N]
    let e : (Fin n → Bool) ≃ Fin N := Fintype.equivFin (Fin n → Bool)
    let Q : (Fin n → Bool) → Finset (Fin n → Bool) → Prop :=
      fun x V => Module.finrank (ZMod 2) (erasureSubcode C V) = j - 1 ∧
        Module.finrank (ZMod 2) (erasureSubcode C (insert x V)) = j
    -- Step 1: Evaluate the integral via the Beta integral
    have hint_eq : ∫ t in (0 : ℝ)..1, (dimTailProb C j t - dimTailProb C (j + 1) t) =
        ∑ U ∈ A, ((U.card.factorial * (N - U.card).factorial : ℕ) : ℝ) / (((N + 1).factorial : ℕ) : ℝ) := by
      simp_rw [dimTailProb_sub_succ, erasureEventProb, erasureProb, ← hN2]
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun U _ => ?_
        rw [integral_pow_mul_one_sub_pow]
        have hUle : U.card ≤ N := Finset.card_le_univ U
        have hsum : U.card + (N - U.card) + 1 = N + 1 := by omega
        rw [hsum]
      · intro U _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hint_eq, Finset.sum_mul]
    -- Step 2: For each `U ∈ A`, bound `|U|! (N-|U|)! / (N+1)! * d_j ≤ |codeSupp C_U| * (|U|-1)! (N-|U|)! / N!`
    have hterm_le : ∀ U ∈ A,
        ((U.card.factorial * (N - U.card).factorial : ℕ) : ℝ) / (((N + 1).factorial : ℕ) : ℝ) *
          (genHammingWeight C j : ℝ) ≤
        ((codeSupp (erasureSubcode C U)).card : ℝ) *
          (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) / ((N.factorial : ℕ) : ℝ) := by
      intro U hU
      have hdimU : Module.finrank (ZMod 2) (erasureSubcode C U) = j := (Finset.mem_filter.mp hU).2
      have hEC : erasureSubcode C U ≤ C := fun w hw => hw.1
      have hdj_le : (genHammingWeight C j : ℝ) ≤ ((codeSupp (erasureSubcode C U)).card : ℝ) := by
        exact_mod_cast (hdimU ▸ genHammingWeight_le_card_codeSupp C hEC)
      have hUpos : 1 ≤ U.card := by
        have hsub : codeSupp (erasureSubcode C U) ⊆ U := by
          intro x hx
          obtain ⟨w, hw, hwx⟩ := (Finset.mem_filter.mp hx).2
          exact hw.2 x hwx
        have h1 : j ≤ (codeSupp (erasureSubcode C U)).card :=
          hdimU ▸ finrank_le_card_codeSupp (erasureSubcode C U)
        exact hj.trans (h1.trans (Finset.card_le_card hsub))
      have hUleN : U.card ≤ N := Finset.card_le_univ U
      have hfrac : ((U.card.factorial * (N - U.card).factorial : ℕ) : ℝ) / (((N + 1).factorial : ℕ) : ℝ) ≤
          (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) / ((N.factorial : ℕ) : ℝ) := by
        have hUfac : U.card.factorial = U.card * (U.card - 1).factorial := by
          cases hc : U.card with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        rw [hUfac, Nat.factorial_succ N]
        push_cast
        have hNfac : (N.factorial : ℝ) > 0 := Nat.cast_pos.mpr (Nat.factorial_pos N)
        have hN1 : ((N : ℝ) + 1) > 0 := by positivity
        rw [div_le_div_iff₀ (mul_pos hN1 hNfac) hNfac]
        have hUleN1 : (U.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : U.card ≤ N + 1)
        have hnn : 0 ≤ ((U.card - 1).factorial : ℝ) * ((N - U.card).factorial : ℝ) * (N.factorial : ℝ) := by
          positivity
        nlinarith
      calc ((U.card.factorial * (N - U.card).factorial : ℕ) : ℝ) / (((N + 1).factorial : ℕ) : ℝ) *
              (genHammingWeight C j : ℝ)
          ≤ (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) / ((N.factorial : ℕ) : ℝ) *
              ((codeSupp (erasureSubcode C U)).card : ℝ) :=
            mul_le_mul hfrac hdj_le hdj_pos.le (by positivity)
        _ = ((codeSupp (erasureSubcode C U)).card : ℝ) *
              (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) / ((N.factorial : ℕ) : ℝ) := by
            ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.sum_div]
    -- Step 3: Rewrite the numerator as `∑ x, ∑ V ⊆ univ.erase x with Q x V, |V|! (N - 1 - |V|)!`
    have hnum :
        ∑ U ∈ A, ((codeSupp (erasureSubcode C U)).card : ℝ) *
          (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) =
        ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset.filter (Q x),
          ((V.card.factorial * (N - 1 - V.card).factorial : ℕ) : ℝ) := by
      calc ∑ U ∈ A, ((codeSupp (erasureSubcode C U)).card : ℝ) *
            (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ)
          = ∑ U ∈ A, ∑ x ∈ codeSupp (erasureSubcode C U),
              (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun U _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x : Fin n → Bool, ∑ U ∈ A.filter (fun U => x ∈ codeSupp (erasureSubcode C U)),
              (((U.card - 1).factorial * (N - U.card).factorial : ℕ) : ℝ) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun U _ => by
              rw [← Finset.sum_filter]; simp
        _ = ∑ x : Fin n → Bool, ∑ V ∈ (Finset.univ.erase x).powerset.filter (Q x),
              ((V.card.factorial * (N - 1 - V.card).factorial : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_bij (fun U _ => U.erase x) ?_ ?_ ?_ ?_
            · intro U hU
              obtain ⟨hUA, hxS⟩ := Finset.mem_filter.mp hU
              have hdimU : Module.finrank (ZMod 2) (erasureSubcode C U) = j := (Finset.mem_filter.mp hUA).2
              obtain ⟨w, hw, hwx⟩ := (Finset.mem_filter.mp hxS).2
              have hxU : x ∈ U := hw.2 x hwx
              have hwx1 : w x = 1 := by
                generalize hv : w x = v at hwx ⊢
                fin_cases v
                · exact absurd rfl hwx
                · rfl
              have hstep := finrank_erasureSubcode_insert C (U.erase x) x (Finset.notMem_erase x U)
              rw [Finset.insert_erase hxU, hdimU] at hstep
              have hex : ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ U :=
                ⟨w, hw.1, hwx1, fun y hy => hw.2 y hy⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd hex hn)] at hstep
              refine Finset.mem_filter.mpr ⟨?_, by omega, by rwa [Finset.insert_erase hxU]⟩
              rw [Finset.mem_powerset]; intro y hy
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
            · intro U₁ hU₁ U₂ hU₂ h
              obtain ⟨w₁, hw₁, hwx₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hU₁).2).2
              obtain ⟨w₂, hw₂, hwx₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hU₂).2).2
              rw [← Finset.insert_erase (hw₁.2 x hwx₁), ← Finset.insert_erase (hw₂.2 x hwx₂), h]
            · intro V hV
              obtain ⟨hVsub, hQ1, hQ2⟩ := Finset.mem_filter.mp hV
              have hxV : x ∉ V := fun hx =>
                (Finset.mem_erase.mp (Finset.mem_powerset.mp hVsub hx)).1 rfl
              have hstep := finrank_erasureSubcode_insert C V x hxV
              rw [hQ1, hQ2] at hstep
              have hex : ∃ w ∈ C, w x = 1 ∧ ∀ y, w y ≠ 0 → y ∈ insert x V := by
                by_contra hno
                rw [ite_eq_right_iff.mpr (fun h => absurd h hno)] at hstep
                omega
              obtain ⟨w, hwC, hwx, hsupp⟩ := hex
              refine ⟨insert x V, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hwC, hsupp⟩, by rw [hwx]; exact one_ne_zero⟩⟩,
                Finset.erase_insert hxV⟩
            · intro U hU
              obtain ⟨w, hw, hwx⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).2).2
              have hxU : x ∈ U := hw.2 x hwx
              have hc : (U.erase x).card = U.card - 1 := Finset.card_erase_of_mem hxU
              have hsub : N - 1 - (U.card - 1) = N - U.card := by
                have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hxU⟩
                omega
              rw [hc, hsub]
    rw [hnum, ← sum_perm_before_card e Q]
    -- Step 4: For each permutation `π`, at most one `x` has `Q x (permBefore e π x)`
    have hperm_le : ∀ π : Equiv.Perm (Fin n → Bool),
        ((Finset.univ.filter (fun x => Q x (permBefore e π x))).card : ℝ) ≤ 1 := by
      intro π
      have hsub1 : (Finset.univ.filter (fun x => Q x (permBefore e π x))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hx₁).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hx₂).2
        by_contra hne
        have hlt_or : e (π.symm x₁) < e (π.symm x₂) ∨ e (π.symm x₂) < e (π.symm x₁) :=
          lt_or_gt_of_ne fun h => hne (π.symm.injective (e.injective h))
        rcases hlt_or with hlt | hlt
        · have hsub : insert x₁ (permBefore e π x₁) ⊆ permBefore e π x₂ := by
            intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.mp hy).2 hlt⟩
          have hdim_le : Module.finrank (ZMod 2) (erasureSubcode C (insert x₁ (permBefore e π x₁))) ≤
              Module.finrank (ZMod 2) (erasureSubcode C (permBefore e π x₂)) :=
            Submodule.finrank_mono fun w hw => ⟨hw.1, fun y hy => hsub (hw.2 y hy)⟩
          omega
        · have hsub : insert x₂ (permBefore e π x₂) ⊆ permBefore e π x₁ := by
            intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.mp hy).2 hlt⟩
          have hdim_le : Module.finrank (ZMod 2) (erasureSubcode C (insert x₂ (permBefore e π x₂))) ≤
              Module.finrank (ZMod 2) (erasureSubcode C (permBefore e π x₁)) :=
            Submodule.finrank_mono fun w hw => ⟨hw.1, fun y hy => hsub (hw.2 y hy)⟩
          omega
      exact_mod_cast hsub1
    have hsum_le :
        (∑ π : Equiv.Perm (Fin n → Bool),
          ((Finset.univ.filter (fun x => Q x (permBefore e π x))).card : ℝ)) ≤
        ((N.factorial : ℕ) : ℝ) := by
      calc (∑ π : Equiv.Perm (Fin n → Bool),
              ((Finset.univ.filter (fun x => Q x (permBefore e π x))).card : ℝ))
          ≤ ∑ _π : Equiv.Perm (Fin n → Bool), (1 : ℝ) := Finset.sum_le_sum fun π _ => hperm_le π
        _ = ((N.factorial : ℕ) : ℝ) := by simp [N, Fintype.card_perm]
    have hNfac_pos : (0 : ℝ) < ((N.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    exact (div_le_one hNfac_pos).mpr hsum_le
  · -- Empty case: `f_j - f_{j+1} = 0` identically
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hzero : ∀ t : ℝ, dimTailProb C j t - dimTailProb C (j + 1) t = 0 := by
      intro t
      rw [dimTailProb_sub_succ, erasureEventProb]
      change ∑ U ∈ A, erasureProb t U = 0
      rw [hA, Finset.sum_empty]
    simp_rw [hzero, intervalIntegral.integral_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- **Anthony (2026) Lemma 5**:
    `B_C(p) ≤ Pr(dim C_{U_q} ≥ K) + (1 / (q - p)) * ∑_{j=1}^{K-1} 1 / d_j(C)`. -/
theorem blockErasureFailProb_le_dimTailProb_add_sum {n : ℕ}
    (C : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    blockErasureFailProb C p ≤
      dimTailProb C K q + (1 / (q - p)) * ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) := by
  have htel : ∀ t : ℝ,
      dimTailProb C 1 t - dimTailProb C K t =
        ∑ j ∈ Finset.Ico 1 K, (dimTailProb C j t - dimTailProb C (j + 1) t) := by
    intro t
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ← ih]
      ring
  have hcont_diff : Continuous (fun t => dimTailProb C 1 t - dimTailProb C K t) :=
    (continuous_erasureEventProb _).sub (continuous_erasureEventProb _)
  have hint_01 : ∫ t in (0 : ℝ)..1, (dimTailProb C 1 t - dimTailProb C K t) ≤
      ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) := by
    simp_rw [htel]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_le_sum fun j hj =>
        integral_dimTailProb_sub_le C (Finset.mem_Ico.mp hj).1
    · intro j _
      exact ((continuous_erasureEventProb _).sub (continuous_erasureEventProb _)).intervalIntegrable 0 1
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dimTailProb C 1 t - dimTailProb C K t := by
    intro t ht
    have hsub : Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        K ≤ Module.finrank (ZMod 2) (erasureSubcode C U)) ⊆
      Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
        1 ≤ Module.finrank (ZMod 2) (erasureSubcode C U)) := by
      intro U hU
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK.trans (Finset.mem_filter.mp hU).2⟩
    have hle : dimTailProb C K t ≤ dimTailProb C 1 t := by
      unfold dimTailProb erasureEventProb
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => ?_
      unfold erasureProb
      have : 0 ≤ t := ht.1
      have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      positivity
    linarith
  have hint_pq_le : ∫ t in p..q, (dimTailProb C 1 t - dimTailProb C K t) ≤
      ∫ t in (0 : ℝ)..1, (dimTailProb C 1 t - dimTailProb C K t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable (μ := volume) 0 p)
      (hcont_diff.intervalIntegrable (μ := volume) p q)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable (μ := volume) 0 q)
      (hcont_diff.intervalIntegrable (μ := volume) q 1)
    have h0p : 0 ≤ ∫ t in (0 : ℝ)..p, (dimTailProb C 1 t - dimTailProb C K t) :=
      intervalIntegral.integral_nonneg hp0 fun t ht => hnn t ⟨ht.1, ht.2.trans (hpq.le.trans hq1)⟩
    have hq1' : 0 ≤ ∫ t in q..1, (dimTailProb C 1 t - dimTailProb C K t) :=
      intervalIntegral.integral_nonneg hq1 fun t ht => hnn t ⟨(hp0.trans hpq.le).trans ht.1, ht.2⟩
    linarith
  have hlower : (q - p) * (dimTailProb C 1 p - dimTailProb C K q) ≤
      ∫ t in p..q, (dimTailProb C 1 t - dimTailProb C K t) := by
    have hm := intervalIntegral.integral_mono_on (a := p) (b := q) hpq.le
      ((continuous_const : Continuous fun _ : ℝ => dimTailProb C 1 p - dimTailProb C K q).intervalIntegrable (μ := volume) p q)
      (hcont_diff.intervalIntegrable (μ := volume) p q) fun t ht => by
        have h1 := dimTailProb_mono C 1 ⟨hp0, hpq.le.trans hq1⟩ ⟨hp0.trans ht.1, ht.2.trans hq1⟩ ht.1
        have hK' := dimTailProb_mono C K ⟨hp0.trans ht.1, ht.2.trans hq1⟩ ⟨hp0.trans hpq.le, hq1⟩ ht.2
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm
  have hqp_pos : 0 < q - p := sub_pos.mpr hpq
  rw [← dimTailProb_one_eq_blockErasureFailProb C p]
  have hcomb : (q - p) * (dimTailProb C 1 p - dimTailProb C K q) ≤
      ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) :=
    hlower.trans (hint_pq_le.trans hint_01)
  have hdiv : dimTailProb C 1 p - dimTailProb C K q ≤
      (1 / (q - p)) * ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hqp_pos, mul_comm]
    exact hcomb
  linarith

/-- Markov's inequality for `dimTailProb` on `RM(n, k)`:
    `Pr(dim C_{U_t} ≥ K) ≤ 2^n * t * rmExitFunc n k t / K`. -/
theorem dimTailProb_rmCode_le {n k K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dimTailProb (rmCode n k) K t ≤
      ((2 : ℝ) ^ n) * t * rmExitFunc n k t / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  rw [le_div_iff₀ hKpos]
  calc dimTailProb (rmCode n k) K t * (K : ℝ)
      = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
            K ≤ Module.finrank (ZMod 2) (erasureSubcode (rmCode n k) U)),
          (K : ℝ) * erasureProb t U := by
        unfold dimTailProb erasureEventProb
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ => mul_comm _ _
    _ ≤ ∑ U : Finset (Fin n → Bool),
          ((codeSupp (erasureSubcode (rmCode n k) U)).card : ℝ) * erasureProb t U := by
        have hstep1 :
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
              K ≤ Module.finrank (ZMod 2) (erasureSubcode (rmCode n k) U)),
              (K : ℝ) * erasureProb t U ≤
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n → Bool) =>
              K ≤ Module.finrank (ZMod 2) (erasureSubcode (rmCode n k) U)),
              ((codeSupp (erasureSubcode (rmCode n k) U)).card : ℝ) * erasureProb t U := by
          refine Finset.sum_le_sum fun U hU => ?_
          have hKdim : K ≤ (codeSupp (erasureSubcode (rmCode n k) U)).card :=
            (Finset.mem_filter.mp hU).2.trans (finrank_le_card_codeSupp _)
          have hep_nn : 0 ≤ erasureProb t U := by
            unfold erasureProb; have : 0 ≤ 1 - t := sub_nonneg.mpr ht1; positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKdim) hep_nn
        refine hstep1.trans ?_
        refine Finset.sum_le_univ_sum_of_nonneg fun U => ?_
        unfold erasureProb; have : 0 ≤ 1 - t := sub_nonneg.mpr ht1; positivity
    _ = ∑ x : Fin n → Bool,
          erasureEventProb (fun U => ∃ w ∈ erasureSubcode (rmCode n k) U, w x = 1) t := by
        have hcard_eq : ∀ U : Finset (Fin n → Bool),
            ((codeSupp (erasureSubcode (rmCode n k) U)).card : ℝ) * erasureProb t U =
            ∑ x : Fin n → Bool,
              (if ∃ w ∈ erasureSubcode (rmCode n k) U, w x = 1 then erasureProb t U else 0) := by
          intro U
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; congr 1; congr 1
          ext x
          simp only [codeSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, hwx⟩
            refine ⟨w, hw, ?_⟩
            generalize hv : w x = v at hwx ⊢
            fin_cases v
            · exact absurd rfl hwx
            · rfl
          · rintro ⟨w, hw, hwx⟩
            exact ⟨w, hw, by rw [hwx]; exact one_ne_zero⟩
        simp_rw [hcard_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold erasureEventProb
        rw [Finset.sum_filter]
    _ = ((2 : ℝ) ^ n) * t * rmExitFunc n k t := by
        simp_rw [prob_mem_supp_erasureSubcode, exitFunc_rmCode_eq_rmExitFunc,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
        rw [hcard]; ring

/-! ## Section 5: Central Binomial Gap and Assembly of `ThresholdDegreeUpperHalfCeilHypothesis` -/

/-- Elementary lower bound `1 / (4m + 1) ≤ (C(2m, m) / 4^m)^2`. -/
lemma centralBinom_div_four_pow_sq_ge (m : ℕ) :
    1 / ((4 * m + 1 : ℕ) : ℝ) ≤ ((Nat.choose (2 * m) m : ℝ) / ((4 : ℝ) ^ m)) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / ((4 : ℝ) ^ (m + 1)) =
        ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) * ((Nat.choose (2 * m) m : ℝ) / ((4 : ℝ) ^ m)) := by
      have h3 : Nat.choose (2 * m + 2) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
        congr 1; omega
      have h4 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
        have := Nat.add_one_mul_choose_eq (2 * m) m
        rw [hsym] at this; linarith
      have hnat2 : (2 * m + 2) * Nat.choose (2 * (m + 1)) (m + 1) =
          4 * (2 * m + 1) * Nat.choose (2 * m) m := by
        have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [h2m, h3, hsym]; linarith
      have hR : ((2 * m + 2 : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          4 * (2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hnat2
      rw [pow_succ]
      have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      have h22 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      linarith
    rw [hrec, mul_pow]
    have hstep : 1 / ((4 * (m + 1) + 1 : ℕ) : ℝ) ≤
        ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) ^ 2 * (1 / ((4 * m + 1 : ℕ) : ℝ)) := by
      push_cast
      have h1 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < 4 * ((m : ℝ) + 1) + 1 := by positivity
      have h3 : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 := by positivity
      rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ h2 (mul_pos h3 h1)]
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

/-- Elementary upper bound `(C(2m, m) / 4^m)^2 ≤ 1 / (2m + 1)`. -/
lemma centralBinom_div_four_pow_sq_le (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ) / ((4 : ℝ) ^ m)) ^ 2 ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / ((4 : ℝ) ^ (m + 1)) =
        ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) * ((Nat.choose (2 * m) m : ℝ) / ((4 : ℝ) ^ m)) := by
      have h3 : Nat.choose (2 * m + 2) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
        congr 1; omega
      have h4 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
        have := Nat.add_one_mul_choose_eq (2 * m) m
        rw [hsym] at this; linarith
      have hnat2 : (2 * m + 2) * Nat.choose (2 * (m + 1)) (m + 1) =
          4 * (2 * m + 1) * Nat.choose (2 * m) m := by
        have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [h2m, h3, hsym]; linarith
      have hR : ((2 * m + 2 : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          4 * (2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hnat2
      rw [pow_succ]
      have h4' : (4 : ℝ) ^ m ≠ 0 := by positivity
      have h22 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp; linarith
    rw [hrec, mul_pow]
    have hstep : ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) ^ 2 * (1 / ((2 * m + 1 : ℕ) : ℝ)) ≤
        1 / ((2 * (m + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
      have h3 : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 := by positivity
      rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos h3 h1) h2]
      nlinarith
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans hstep

/-- Exact central binomial gap `g = 1/2 - dim RM(n, n - ⌈n/2⌉ - 1) / 2^n` satisfies
    `1 / (4 √n) ≤ g ≤ 1 / 6` for all `n ≥ 40`. -/
lemma rmCode_half_gap_bounds {n : ℕ} (hn : 40 ≤ n) :
    let k := n - (n + 1) / 2 - 1
    let g : ℝ := 1 / 2 - (Module.finrank (ZMod 2) (rmCode n k) : ℝ) / ((2 : ℝ) ^ n)
    1 / (4 * Real.sqrt (n : ℝ)) ≤ g ∧ g ≤ 1 / 6 := by
  intro k g
  have hk_le : k ≤ n := by omega
  have hdim : Module.finrank (ZMod 2) (rmCode n k) = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
    rw [rmCode_finrank, m_nd]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even `n = 2m`
    have hm : 20 ≤ m := by omega
    have hk_eq : k = m - 1 := by omega
    have hsum_all : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j = 2 ^ (2 * m) := by
      simpa using Nat.sum_range_choose (2 * m)
    have hsplit : 2 * (∑ j ∈ Finset.range m, Nat.choose (2 * m) j) + Nat.choose (2 * m) m =
        2 ^ (2 * m) := by
      have h1 : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j =
          (∑ j ∈ Finset.range m, Nat.choose (2 * m) j) + Nat.choose (2 * m) m +
          ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), Nat.choose (2 * m) j := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m + 1),
          Finset.sum_range_succ]
      have hsym : ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), Nat.choose (2 * m) j =
          ∑ j ∈ Finset.range m, Nat.choose (2 * m) j := by
        refine Finset.sum_bij (fun j _ => 2 * m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨2 * m - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact (Nat.choose_symm (by omega : j ≤ 2 * m)).symm
      rw [h1, hsym] at hsum_all; omega
    have hdim_eq : Module.finrank (ZMod 2) (rmCode (m + m) k) =
        ∑ j ∈ Finset.range m, Nat.choose (2 * m) j := by
      rw [hdim]
      have h1 : k + 1 = m := by omega
      have h2 : m + m = 2 * m := by ring
      rw [h1, h2]
    have hg_eq : g = (Nat.choose (2 * m) m : ℝ) / (2 * (4 : ℝ) ^ m) := by
      dsimp only [g]
      rw [hdim_eq]
      have h4m : (2 : ℝ) ^ (m + m) = (4 : ℝ) ^ m := by
        rw [show m + m = 2 * m by ring, pow_mul]; norm_num
      have hR : 2 * (∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ)) +
          (Nat.choose (2 * m) m : ℝ) = (4 : ℝ) ^ m := by
        have : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
        rw [← this]; exact_mod_cast hsplit
      rw [h4m]
      have hpos : (4 : ℝ) ^ m ≠ 0 := by positivity
      push_cast at hR ⊢
      rw [eq_div_iff (by positivity : 2 * (4 : ℝ) ^ m ≠ 0)]
      field_simp; linarith
    rw [hg_eq]
    have hsq_ge := centralBinom_div_four_pow_sq_ge m
    have hsq_le := centralBinom_div_four_pow_sq_le m
    have hnn : 0 ≤ (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by positivity
    constructor
    · have h1 : (1 / (4 * Real.sqrt ((m + m : ℕ) : ℝ))) ^ 2 ≤
          ((Nat.choose (2 * m) m : ℝ) / (2 * (4 : ℝ) ^ m)) ^ 2 := by
        have hrew : ((Nat.choose (2 * m) m : ℝ) / (2 * (4 : ℝ) ^ m)) ^ 2 =
            (1 / 4) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by ring
        rw [hrew, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ))]
        have h2 : (1 : ℝ) / (4 ^ 2 * ((m + m : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) * (1 / ((4 * m + 1 : ℕ) : ℝ)) := by
          push_cast
          have hmR : (20 : ℝ) ≤ m := by exact_mod_cast hm
          have hpos1 : (0 : ℝ) < 4 ^ 2 * ((m : ℝ) + m) := by positivity
          have hpos2 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hpos1 (by positivity)]
          nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left hsq_ge (by norm_num))
      exact le_of_sq_le_sq h1 (by positivity)
    · have h1 : ((Nat.choose (2 * m) m : ℝ) / (2 * (4 : ℝ) ^ m)) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
        have hrew : ((Nat.choose (2 * m) m : ℝ) / (2 * (4 : ℝ) ^ m)) ^ 2 =
            (1 / 4) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by ring
        rw [hrew]
        refine (mul_le_mul_of_nonneg_left hsq_le (by norm_num)).trans ?_
        have hmR : (20 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
        nlinarith
      exact le_of_sq_le_sq h1 (by norm_num)
  · -- Odd `n = 2m + 1`
    have hm : 19 ≤ m := by omega
    have hk_eq : k = m - 1 := by omega
    have hsum_all : ∑ j ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) j = 2 ^ (2 * m + 1) := by
      simpa using Nat.sum_range_choose (2 * m + 1)
    have hsplit : 2 * (∑ j ∈ Finset.range m, Nat.choose (2 * m + 1) j) +
        2 * Nat.choose (2 * m + 1) m = 2 ^ (2 * m + 1) := by
      have h1 : ∑ j ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) j =
          (∑ j ∈ Finset.range m, Nat.choose (2 * m + 1) j) +
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) +
          ∑ j ∈ Finset.Ico (m + 2) (2 * m + 2), Nat.choose (2 * m + 1) j := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 2 ≤ 2 * m + 2),
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hsym1 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
      have hsym2 : ∑ j ∈ Finset.Ico (m + 2) (2 * m + 2), Nat.choose (2 * m + 1) j =
          ∑ j ∈ Finset.range m, Nat.choose (2 * m + 1) j := by
        refine Finset.sum_bij (fun j _ => 2 * m + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨2 * m + 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact (Nat.choose_symm (by omega : j ≤ 2 * m + 1)).symm
      rw [h1, hsym1, hsym2] at hsum_all; omega
    have hdim_eq : Module.finrank (ZMod 2) (rmCode (2 * m + 1) k) =
        ∑ j ∈ Finset.range m, Nat.choose (2 * m + 1) j := by
      rw [hdim]; have h1 : k + 1 = m := by omega
      rw [h1]
    have hcho_rel : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
      have hsym1 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
      have := Nat.add_one_mul_choose_eq (2 * m) m
      rw [hsym1] at this; linarith
    have hg_eq : g = ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) *
        ((Nat.choose (2 * m) m : ℝ) / ((4 : ℝ) ^ m)) := by
      dsimp only [g]
      rw [hdim_eq]
      have h2m1 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have hR : 2 * (∑ j ∈ Finset.range m, (Nat.choose (2 * m + 1) j : ℝ)) +
          2 * (Nat.choose (2 * m + 1) m : ℝ) = 2 * (4 : ℝ) ^ m := by
        rw [← h2m1]; exact_mod_cast hsplit
      have hchoR : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
          (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hcho_rel
      rw [h2m1]
      have h4pos : (4 : ℝ) ^ m ≠ 0 := by positivity
      have h22 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      push_cast at hR ⊢
      rw [div_mul_div_comm, eq_div_iff (by positivity : (2 * (m : ℝ) + 2) * (4 : ℝ) ^ m ≠ 0)]
      field_simp; nlinarith
    rw [hg_eq]
    have hsq_ge := centralBinom_div_four_pow_sq_ge m
    have hsq_le := centralBinom_div_four_pow_sq_le m
    have hrat_ge : (1 / 2 : ℝ) ≤ (2 * m + 1 : ℝ) / (2 * m + 2 : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m + 2)]; linarith
    have hrat_le : (2 * m + 1 : ℝ) / (2 * m + 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * m + 2)]; linarith
    constructor
    · have h1 : (1 / (4 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ))) ^ 2 ≤
          (((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ))]
        have hrat2 : (1 / 4 : ℝ) ≤ ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) / (4 ^ 2 * ((2 * m + 1 : ℕ) : ℝ)) ≤
            (1 / 4 : ℝ) * (1 / ((4 * m + 1 : ℕ) : ℝ)) := by
          push_cast
          have hmR : (19 : ℝ) ≤ m := by exact_mod_cast hm
          have hpos1 : (0 : ℝ) < 4 ^ 2 * (2 * (m : ℝ) + 1) := by positivity
          have hpos2 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hpos1 (by positivity)]
          nlinarith
        exact h2.trans (mul_le_mul hrat2 hsq_ge (by positivity) (by positivity))
      exact le_of_sq_le_sq h1 (by positivity)
    · have h1 : (((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) *
          ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
        rw [mul_pow]
        have hrat2 : ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) ^ 2 ≤ 1 := by nlinarith
        have hle1 : ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) ^ 2 *
            ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
          calc _ ≤ 1 * (1 / ((2 * m + 1 : ℕ) : ℝ)) := mul_le_mul hrat2 hsq_le (sq_nonneg _) zero_le_one
            _ = 1 / ((2 * m + 1 : ℕ) : ℝ) := one_mul _
        refine hle1.trans ?_
        have hmR : (19 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)]
        nlinarith
      exact le_of_sq_le_sq h1 (by norm_num)

/-- Harmonic sum bound `∑_{j=1}^{K-1} 1/j ≤ 1 + log K` for `K ≥ 1`. -/
lemma sum_inv_Ico_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Ico 1 K, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  have hfull : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
      have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) := by
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hr1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hr1pos.ne' hrpos.ne']
        have hle := Real.one_sub_inv_le_log_of_pos (div_pos hr1pos hrpos)
        have heq : 1 - (((r + 1 : ℕ) : ℝ) / (r : ℝ))⁻¹ = 1 / ((r + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith
  have hsub : Finset.Ico 1 K ⊆ Finset.Ico 1 (K + 1) := Finset.Ico_subset_Ico_right (Nat.le_succ K)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hfull K hK)

/-- Pillar 5 (Anthony 2026, Lemma 3 / Kudekar et al. Theorem 27 / Bourgain–Kalai 1997):
    sharp-threshold derivative bound for the Reed–Muller EXIT function on `[1/4, 3/4]`. -/
def Lemma3BourgainKalaiHypothesis : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      c₁ * (n : ℝ) * Real.log (n : ℝ) * rmExitFunc n k t * (1 - rmExitFunc n k t) ≤
        deriv (rmExitFunc n k) t

/-- Pillar 4 (Pfister–Sprumont–Zémor 2016, Corollary 10 specialized at `u = 6 √(log₂ n / n)`):
    generalized Hamming weight lower bound `d_j(RM(n, k)) ≥ j · n^{18/5}` for `k ≤ n/2` and
    `1 ≤ j < 2^{n - 6 √(n log₂ n)}`. -/
def PSZGenHammingWeightHypothesis : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k ≤ n / 2, ∀ j : ℕ, 1 ≤ j →
    j ≤ Module.finrank (ZMod 2) (rmCode n k) →
    (j : ℝ) < (2 : ℝ) ^ ((n : ℝ) - 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) →
    (j : ℝ) * (n : ℝ) ^ ((18 : ℝ) / 5) ≤ (genHammingWeight (rmCode n k) j : ℝ)

set_option maxHeartbeats 800000 in
/-- **Section 5 Assembly (Anthony 2026, Theorem 1 upper bound)**:
    Combining Pillar 1 (Zaslavsky + Lemma 2), Pillar 2 (EXIT Area Theorem + Lemma 4),
    Pillar 3 (PSZ eq. (10) + Lemma 5 + Markov), Pillar 4 (`PSZGenHammingWeightHypothesis`),
    and Pillar 5 (`Lemma3BourgainKalaiHypothesis`) proves
    `ThresholdDegreeUpperHalfCeilHypothesis` (`Pr(td(f) ≤ ⌈n/2⌉) → 1`). -/
theorem upperHalfCeil_of_lemma3_and_psz
    (hL3 : Lemma3BourgainKalaiHypothesis)
    (hPSZ : PSZGenHammingWeightHypothesis) :
    ThresholdDegreeUpperHalfCeilHypothesis := by
  obtain ⟨c₁, hc₁, hL3_ev⟩ := hL3
  -- It suffices to show `B_{RM(n, n - ⌈n/2⌉ - 1)}(1/2) → 0`
  have hB_zero : Tendsto (fun n : ℕ =>
      blockErasureFailProb (rmCode n (n - (n + 1) / 2 - 1)) (1 / 2)) atTop (nhds 0) := by
    -- Term 1 upper bound: `2 * exp(6 * √(log 2) * √(n * log n) - (c₁ / 20) * √n * log n) → 0`
    have hT1 : Tendsto (fun n : ℕ =>
        2 * Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) -
          (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
      have hexp_neg : Tendsto (fun n : ℕ =>
          6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) -
            (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) atTop atBot := by
        have hsqrt_log : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        have hfac : Tendsto (fun n : ℕ =>
            (c₁ / 20) * Real.sqrt (Real.log (n : ℝ)) - 6 * Real.sqrt (Real.log 2)) atTop atTop :=
          (hsqrt_log.const_mul_atTop (by positivity : (0 : ℝ) < c₁ / 20)).atTop_add tendsto_const_nhds
        have hprod : Tendsto (fun n : ℕ =>
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) *
              ((c₁ / 20) * Real.sqrt (Real.log (n : ℝ)) - 6 * Real.sqrt (Real.log 2)))
            atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).atTop_mul_atTop₀ hfac
        have hneg : Tendsto (fun n : ℕ =>
            -(Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) *
              ((c₁ / 20) * Real.sqrt (Real.log (n : ℝ)) - 6 * Real.sqrt (Real.log 2))))
            atTop atBot := tendsto_neg_atTop_atBot.comp hprod
        refine hneg.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        rw [Real.sqrt_mul hn0]
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
          Real.mul_self_sqrt hlog0
        have hmul : Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            ((c₁ / 20) * Real.sqrt (Real.log (n : ℝ))) =
            (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
          calc _ = (c₁ / 20) * Real.sqrt (n : ℝ) *
                (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
            _ = (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by rw [hsq]
        linarith
      simpa using (Real.tendsto_exp_atBot.comp hexp_neg).const_mul 2
    -- Term 2 upper bound: `16 * (1 + n * log 2) / n^(31/10) → 0`
    have hT2 : Tendsto (fun n : ℕ =>
        16 * Real.sqrt (n : ℝ) * (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => 32 * ((n : ℝ) ^ (-(21 / 10 : ℝ)))) atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21 / 10)).comp
          tendsto_natCast_atTop_atTop |>.const_mul 32
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        have hnum : 1 + (n : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) := by nlinarith
        have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
        calc 16 * Real.sqrt (n : ℝ) * (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5))
            ≤ 16 * Real.sqrt (n : ℝ) * (2 * (n : ℝ)) / ((n : ℝ) ^ ((18 : ℝ) / 5)) := by
              gcongr
          _ = 32 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((18 : ℝ) / 5)) := by
              rw [hsqrt_eq, Real.rpow_one]; ring
          _ = 32 * ((n : ℝ) ^ (-(21 / 10 : ℝ))) := by
              rw [← Real.rpow_add hnpos, ← Real.rpow_sub hnpos]
              congr 2; norm_num
    have hsum_zero : Tendsto (fun n : ℕ =>
        2 * Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) -
          (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) +
        16 * Real.sqrt (n : ℝ) * (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5)))
        atTop (nhds 0) := by
      simpa using hT1.add hT2
    -- Eventually `n - 6 √(n log₂ n) ≥ 1`
    have hK_ev : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) ≤ (n : ℝ) - 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hrat : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2) atTop (nhds 0) := by
          simpa using (h1.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
        refine h2.congr' ?_
        filter_upwards with n
        unfold Real.logb; ring
      have hev := hrat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 144))
      filter_upwards [hev, Filter.eventually_ge_atTop 4] with n hlt hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
      have hsq : Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (n : ℝ) / 12 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hmul : Real.logb 2 (n : ℝ) < (n : ℝ) / 144 := by
          have := (div_lt_iff₀ hnpos).mp hlt
          linarith
        nlinarith
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero ?_ ?_
    · filter_upwards with n
      rw [← dimTailProb_one_eq_blockErasureFailProb]
      exact erasureEventProb_nonneg _ (by norm_num) (by norm_num)
    · filter_upwards [hL3_ev, hPSZ, hK_ev, Filter.eventually_ge_atTop 40] with n hL3n hPSZn hKn hn40
      set d := (n + 1) / 2
      set k := n - d - 1
      set C := rmCode n k
      set g : ℝ := 1 / 2 - (Module.finrank (ZMod 2) C : ℝ) / ((2 : ℝ) ^ n)
      set p : ℝ := 1 / 2 + g / 4
      set q : ℝ := 1 / 2 + g / 2
      set R : ℝ := (2 : ℝ) ^ ((n : ℝ) - 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))
      set K : ℕ := Nat.floor R
      have hg_bounds := rmCode_half_gap_bounds hn40
      have hg_lo : 1 / (4 * Real.sqrt (n : ℝ)) ≤ g := hg_bounds.1
      have hg_hi : g ≤ 1 / 6 := hg_bounds.2
      have hg_pos : 0 < g := lt_of_lt_of_le (by positivity) hg_lo
      have hp0 : 0 ≤ p := by dsimp [p]; linarith
      have hpq : p < q := by dsimp [p, q]; linarith
      have hq1 : q ≤ 1 := by dsimp [q]; linarith
      have hR_ge2 : (2 : ℝ) ≤ R := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ R := Real.rpow_le_rpow_of_exponent_le (by norm_num) hKn
      have hK_ge2 : 2 ≤ K := Nat.le_floor hR_ge2
      have hK_ge1 : 1 ≤ K := by omega
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK_gt : R / 2 ≤ (K : ℝ) := by
        have hlt := Nat.lt_floor_add_one R
        linarith
      -- Monotonicity: `B_C(1/2) ≤ B_C(p)`
      have hB_mono : blockErasureFailProb C (1 / 2) ≤ blockErasureFailProb C p := by
        rw [← dimTailProb_one_eq_blockErasureFailProb, ← dimTailProb_one_eq_blockErasureFailProb]
        exact dimTailProb_mono C 1 ⟨by norm_num, by norm_num⟩ ⟨hp0, by linarith⟩ (by dsimp [p]; linarith)
      -- Lemma 5
      have hL5 := blockErasureFailProb_le_dimTailProb_add_sum C hp0 hpq hq1 hK_ge1
      -- Bound Term 1 via Markov + Lemma 4
      have hL4 : rmExitFunc n k q ≤ Real.exp (-(c₁ / 5) * (n : ℝ) * g * Real.log (n : ℝ)) :=
        rmExitFunc_le_exp_of_deriv_bound hc₁ (by omega) (hL3n k (by omega)) hg_pos hg_hi
      have hTerm1 : dimTailProb C K q ≤
          2 * Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) -
            (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        have hmark := dimTailProb_rmCode_le (n := n) (k := k) hK_ge1 (by dsimp [q]; linarith) hq1
        have h2n_div_K : ((2 : ℝ) ^ n) / (K : ℝ) ≤
            2 * Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
          have hR_pos : 0 < R := by positivity
          have h1 : ((2 : ℝ) ^ n) / (K : ℝ) ≤ ((2 : ℝ) ^ n) / (R / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hK_gt
          have h2 : ((2 : ℝ) ^ n) / (R / 2) =
              2 * (2 : ℝ) ^ (6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) := by
            dsimp [R]
            rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
          have h3 : (2 : ℝ) ^ (6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) =
              Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
            unfold Real.logb
            rw [mul_div_assoc', Real.sqrt_div (mul_nonneg (Nat.cast_nonneg n) hlogn_nn)]
            have hsq2 : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
              Real.mul_self_sqrt hlog2_pos.le
            have hsq_ne : Real.sqrt (Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr hlog2_pos).ne'
            calc Real.log 2 * (6 * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt (Real.log 2)))
                = 6 * (Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) / Real.sqrt (Real.log 2)) *
                    Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by rw [hsq2]; ring
              _ = 6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
                  rw [mul_div_cancel_right₀ _ hsq_ne]
          linarith [h1, h2, h3]
        have hq_le1 : q ≤ 1 := hq1
        have hng : (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
            (c₁ / 5) * (n : ℝ) * g * Real.log (n : ℝ) := by
          have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hng1 : Real.sqrt (n : ℝ) / 4 ≤ (n : ℝ) * g := by
            have h1 := mul_le_mul_of_nonneg_left hg_lo (by positivity : (0 : ℝ) ≤ (n : ℝ))
            have heq : (n : ℝ) * (1 / (4 * Real.sqrt (n : ℝ))) = Real.sqrt (n : ℝ) / 4 := by
              have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt (by positivity)
              have hne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
              field_simp; linarith
            linarith
          have hc : 0 ≤ (c₁ / 5) * Real.log (n : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left hng1 hc
          linarith
        have hh_le : rmExitFunc n k q ≤
            Real.exp (-(c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
          hL4.trans (Real.exp_le_exp.mpr (by linarith))
        have hmul1 : ((2 : ℝ) ^ n) * q * rmExitFunc n k q / (K : ℝ) ≤
            (((2 : ℝ) ^ n) / (K : ℝ)) * rmExitFunc n k q := by
          have hnn : 0 ≤ rmExitFunc n k q := erasureEventProb_nonneg _ (by dsimp [q]; linarith) hq1
          have : ((2 : ℝ) ^ n) * q * rmExitFunc n k q / (K : ℝ) =
              q * ((((2 : ℝ) ^ n) / (K : ℝ)) * rmExitFunc n k q) := by ring
          rw [this]
          exact mul_le_of_le_one_left (by positivity) hq_le1
        calc dimTailProb C K q
            ≤ (((2 : ℝ) ^ n) / (K : ℝ)) * rmExitFunc n k q := hmark.trans hmul1
          _ ≤ (2 * Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) *
                Real.exp (-(c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul h2n_div_K hh_le (erasureEventProb_nonneg _ (by dsimp [q]; linarith) hq1)
                (by positivity)
          _ = 2 * Real.exp (6 * Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) -
                (c₁ / 20) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      -- Bound Term 2 via PSZ + Harmonic sum
      have hTerm2 : (1 / (q - p)) * ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) ≤
          16 * Real.sqrt (n : ℝ) * (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5)) := by
        have hqp_eq : q - p = g / 4 := by dsimp [p, q]; ring
        have hinv_qp : 1 / (q - p) ≤ 16 * Real.sqrt (n : ℝ) := by
          rw [hqp_eq]
          have hg4_pos : 0 < g / 4 := by linarith
          rw [div_le_iff₀ hg4_pos]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt (n : ℝ))).mp hg_lo
          linarith
        have hsum_le : ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) ≤
            (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5)) := by
          have hterm : ∀ j ∈ Finset.Ico 1 K,
              1 / (genHammingWeight C j : ℝ) ≤
                ((1 : ℝ) / (j : ℝ)) / ((n : ℝ) ^ ((18 : ℝ) / 5)) := by
            intro j hj
            obtain ⟨hj1, hjK⟩ := Finset.mem_Ico.mp hj
            have hjR : (j : ℝ) < R := lt_of_lt_of_le (by exact_mod_cast hjK) (Nat.floor_le (by positivity))
            have hj_dim : j ≤ Module.finrank (ZMod 2) C := by
              have hdimR : (2 : ℝ) ^ n / 3 ≤ (Module.finrank (ZMod 2) C : ℝ) := by
                have : (Module.finrank (ZMod 2) C : ℝ) / (2 : ℝ) ^ n = 1 / 2 - g := by dsimp [g]; ring
                have h1 : (1 / 3 : ℝ) ≤ (Module.finrank (ZMod 2) C : ℝ) / (2 : ℝ) ^ n := by linarith
                rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at h1
                linarith
              have hR_le : R ≤ (2 : ℝ) ^ n / 3 := by
                have hsq2 : (2 : ℝ) ≤ 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
                  have h40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
                  have hlog2 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
                    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
                    linarith
                  have h40' : (4 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
                  have : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
                    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
                  linarith
                have h22 : (2 : ℝ) ^ ((n : ℝ) - 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ≤
                    (2 : ℝ) ^ ((n : ℝ) - 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                have h2n2 : (2 : ℝ) ^ ((n : ℝ) - 2) = (2 : ℝ) ^ n / 4 := by
                  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
                  norm_num
                linarith
              have hj_lt_dim : (j : ℝ) < (Module.finrank (ZMod 2) C : ℝ) :=
                lt_of_lt_of_le hjR (hR_le.trans hdimR)
              exact_mod_cast hj_lt_dim.le
            have hpsz := hPSZn k (by omega) j hj1 hj_dim hjR
            have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
            have hn18 : (0 : ℝ) < (n : ℝ) ^ ((18 : ℝ) / 5) := by positivity
            rw [div_div]
            exact one_div_le_one_div_of_le (mul_pos hjpos hn18) hpsz
          calc ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ)
              ≤ ∑ j ∈ Finset.Ico 1 K, ((1 : ℝ) / (j : ℝ)) / ((n : ℝ) ^ ((18 : ℝ) / 5)) :=
                Finset.sum_le_sum hterm
            _ = (∑ j ∈ Finset.Ico 1 K, (1 : ℝ) / (j : ℝ)) / ((n : ℝ) ^ ((18 : ℝ) / 5)) :=
                (Finset.sum_div _ _ _).symm
            _ ≤ (1 + Real.log (K : ℝ)) / ((n : ℝ) ^ ((18 : ℝ) / 5)) :=
                div_le_div_of_nonneg_right (sum_inv_Ico_le hK_ge1) (by positivity)
            _ ≤ (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5)) := by
                have hK_le2n : (K : ℝ) ≤ (2 : ℝ) ^ n := by
                  have hR_le : R ≤ (2 : ℝ) ^ n := by
                    rw [← Real.rpow_natCast (2 : ℝ) n]
                    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                    have : 0 ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := Real.sqrt_nonneg _
                    linarith
                  exact (Nat.floor_le (by positivity)).trans hR_le
                have hlogK : Real.log (K : ℝ) ≤ (n : ℝ) * Real.log 2 := by
                  calc Real.log (K : ℝ) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hK_pos hK_le2n
                    _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
                gcongr
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ) :=
          Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
        calc (1 / (q - p)) * ∑ j ∈ Finset.Ico 1 K, 1 / (genHammingWeight C j : ℝ)
            ≤ (16 * Real.sqrt (n : ℝ)) * ((1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5))) :=
              mul_le_mul hinv_qp hsum_le hsum_nn (by positivity)
          _ = 16 * Real.sqrt (n : ℝ) * (1 + (n : ℝ) * Real.log 2) / ((n : ℝ) ^ ((18 : ℝ) / 5)) := by
              ring
      linarith [hB_mono, hL5, hTerm1, hTerm2]
  -- Convert `B_{RM(n, n - ⌈n/2⌉ - 1)}(1/2) → 0` to `Pr(td(f) ≤ ⌈n/2⌉) → 1` via Lemma 2
  have hlow : Tendsto (fun n : ℕ =>
      1 - 2 * blockErasureFailProb (rmCode n (n - (n + 1) / 2 - 1)) (1 / 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hB_zero.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hd1 : 1 ≤ (n + 1) / 2 := by omega
    have hdn : (n + 1) / 2 < n := by omega
    have hL2 := prob_threshDeg_gt_le_two_mul_blockErasureFailProb (n := n) (d := (n + 1) / 2) hd1 hdn
    have hcompl : ∀ (d1 : DecidablePred (fun f : BoolFun n => threshDeg f ≤ (n + 1) / 2))
        (d2 : DecidablePred (fun f : BoolFun n => (n + 1) / 2 < threshDeg f)),
        ((@Finset.filter (BoolFun n) _ d1 Finset.univ).card : ℝ) / (Fintype.card (BoolFun n) : ℝ) +
        ((@Finset.filter (BoolFun n) _ d2 Finset.univ).card : ℝ) / (Fintype.card (BoolFun n) : ℝ) = 1 := by
      intro d1 d2
      rw [← add_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      norm_cast
      rw [← Finset.card_union_of_disjoint]
      · have hunion : @Finset.filter (BoolFun n) _ d1 Finset.univ ∪
            @Finset.filter (BoolFun n) _ d2 Finset.univ = Finset.univ := by
          ext f
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact le_or_gt (threshDeg f) ((n + 1) / 2)
        rw [hunion, Finset.card_univ]
      · rw [Finset.disjoint_left]
        intro f h1 h2
        exact not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    unfold uniformBoolProb at hL2
    have h1 : ∀ (d1 : DecidablePred (fun f : BoolFun n => threshDeg f ≤ (n + 1) / 2))
        (d2 : DecidablePred (fun f : BoolFun n => (n + 1) / 2 < threshDeg f)),
        ((@Finset.filter (BoolFun n) _ d2 Finset.univ).card : ℝ) / (Fintype.card (BoolFun n) : ℝ) ≤
          2 * blockErasureFailProb (rmCode n (n - (n + 1) / 2 - 1)) (1 / 2) →
        1 - 2 * blockErasureFailProb (rmCode n (n - (n + 1) / 2 - 1)) (1 / 2) ≤
          ((@Finset.filter (BoolFun n) _ d1 Finset.univ).card : ℝ) / (Fintype.card (BoolFun n) : ℝ) := by
      intro d1 d2 hle; linarith [hcompl d1 d2]
    exact h1 _ _ hL2
  · filter_upwards with n
    have hpos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- Two-sided Corollary 1.1 reduced to `Lemma3BourgainKalaiHypothesis` and
    `PSZGenHammingWeightHypothesis`. -/
theorem cor_gap_of_lemma3_and_psz
    (hL3 : Lemma3BourgainKalaiHypothesis)
    (hPSZ : PSZGenHammingWeightHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  have h := cor_gap_of_upperHalfCeil (upperHalfCeil_of_lemma3_and_psz hL3 hPSZ) hε
  exact h.congr fun n => by congr 1

end Anthony2026
