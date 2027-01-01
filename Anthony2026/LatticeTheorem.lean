module

public import Anthony2026.LatticeDeterminant

/-!
# Theorem A.1: Determinant Lower Bound for Degree-Bounded Integer Lattices

This file completes Appendix A of Martin Anthony's paper
*"How many Fourier levels determine a random Boolean function?"* (arXiv:2612.47375v1):

- The recursive subset weights `setWeight P S` and functional `F_functional P`,
- The inductive determinant bound `log2_det_ge_F`: `logb 2 (latticeDet P) ≥ F_functional P`,
- Monotonicity `setWeight_le_erase` under element deletion and the mean set-size
  comparison `weighted_mean_card_le`,
- **Theorem A.1** (`thm_lattice`): for every sublattice `P ≤ degLeLattice n k` of positive
  rank `h`, `logb 2 (latticeDet P) / h ≥ A_nd n k / m_nd n k`,
- The sign-flip isometry `flipSign` transferring Theorem A.1 to the vanishing-Chow lattice
  `vanishChowLattice n d` (`thm_lattice_vanishChow`).
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real

/-! ## 1. Subset weights and the functional F(P) -/

/-- Pull back a subset of `Fin (n + 1)` to `Fin n` along `Fin.castSucc`. -/
def restrictSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)

lemma mem_restrictSet {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ restrictSet S ↔ i.castSucc ∈ S := by
  simp [restrictSet]

/-- Lift a subset of `Fin n` to `Fin (n + 1)` without `Fin.last n`. -/
def liftSet {n : ℕ} (T : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩

lemma last_not_mem_liftSet {n : ℕ} (T : Finset (Fin n)) :
    Fin.last n ∉ liftSet T := by
  simp [liftSet, Fin.castSucc_ne_last]

lemma restrictSet_liftSet {n : ℕ} (T : Finset (Fin n)) :
    restrictSet (liftSet T) = T := by
  ext i
  simp [mem_restrictSet, liftSet]

lemma restrictSet_insert_last_liftSet {n : ℕ} (T : Finset (Fin n)) :
    restrictSet (insert (Fin.last n) (liftSet T)) = T := by
  ext i
  simp [mem_restrictSet, liftSet, Fin.castSucc_ne_last]

lemma card_liftSet {n : ℕ} (T : Finset (Fin n)) :
    (liftSet T).card = T.card :=
  Finset.card_map _

lemma card_insert_last_liftSet {n : ℕ} (T : Finset (Fin n)) :
    (insert (Fin.last n) (liftSet T)).card = T.card + 1 := by
  rw [Finset.card_insert_of_notMem (last_not_mem_liftSet T), card_liftSet]

/-- Partition `Finset (Fin (n + 1))` into subsets not containing and containing `Fin.last n`. -/
lemma sum_finset_succ {n : ℕ} {α : Type*} [AddCommMonoid α]
    (g : Finset (Fin (n + 1)) → α) :
    ∑ S : Finset (Fin (n + 1)), g S =
      ∑ T : Finset (Fin n), (g (liftSet T) + g (insert (Fin.last n) (liftSet T))) := by
  classical
  let e : Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
    { toFun := Sum.elim liftSet (fun T => insert (Fin.last n) (liftSet T))
      invFun := fun S => if Fin.last n ∈ S then Sum.inr (restrictSet S) else Sum.inl (restrictSet S)
      left_inv := by
        rintro (T | T)
        · simp [last_not_mem_liftSet, restrictSet_liftSet]
        · simp [restrictSet_insert_last_liftSet]
      right_inv := by
        intro S
        dsimp only
        split_ifs with h
        · ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [h]
          · simp [liftSet, mem_restrictSet, Fin.castSucc_ne_last]
        · ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [h, last_not_mem_liftSet]
          · simp [liftSet, mem_restrictSet] }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- Recursive subset weights `w_P(S)` from Appendix A. -/
noncomputable def setWeight : {n : ℕ} → Submodule ℤ (IntFun n) → Finset (Fin n) → ℝ
  | 0, P, _ => (latticeRank P : ℝ)
  | _ + 1, P, S =>
    if Fin.last _ ∈ S then
      (setWeight (Kpos P) (restrictSet S) + setWeight (Kneg P) (restrictSet S)) / 2
    else
      (setWeight (Qpos P) (restrictSet S) + setWeight (Qneg P) (restrictSet S)) / 2

lemma setWeight_liftSet {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) (T : Finset (Fin n)) :
    setWeight P (liftSet T) = (setWeight (Qpos P) T + setWeight (Qneg P) T) / 2 := by
  simp [setWeight, last_not_mem_liftSet, restrictSet_liftSet]

lemma setWeight_insert_last {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) (T : Finset (Fin n)) :
    setWeight P (insert (Fin.last n) (liftSet T)) =
      (setWeight (Kpos P) T + setWeight (Kneg P) T) / 2 := by
  simp [setWeight, restrictSet_insert_last_liftSet]

lemma setWeight_nonneg : ∀ {n : ℕ} (P : Submodule ℤ (IntFun n)) (S : Finset (Fin n)),
    0 ≤ setWeight P S
  | 0, P, _ => Nat.cast_nonneg _
  | _ + 1, P, S => by
    unfold setWeight
    split_ifs
    · linarith [setWeight_nonneg (Kpos P) (restrictSet S), setWeight_nonneg (Kneg P) (restrictSet S)]
    · linarith [setWeight_nonneg (Qpos P) (restrictSet S), setWeight_nonneg (Qneg P) (restrictSet S)]

lemma Qpos_mono {n : ℕ} {P L : Submodule ℤ (IntFun (n + 1))} (h : P ≤ L) :
    Qpos P ≤ Qpos L :=
  Submodule.map_mono h

lemma Qneg_mono {n : ℕ} {P L : Submodule ℤ (IntFun (n + 1))} (h : P ≤ L) :
    Qneg P ≤ Qneg L :=
  Submodule.map_mono h

lemma Kpos_mono {n : ℕ} {P L : Submodule ℤ (IntFun (n + 1))} (h : P ≤ L) :
    Kpos P ≤ Kpos L :=
  Submodule.map_mono (inf_le_inf_right _ h)

lemma Kneg_mono {n : ℕ} {P L : Submodule ℤ (IntFun (n + 1))} (h : P ≤ L) :
    Kneg P ≤ Kneg L :=
  Submodule.map_mono (inf_le_inf_right _ h)

lemma setWeight_mono : ∀ {n : ℕ} {P L : Submodule ℤ (IntFun n)} (_ : P ≤ L) (S : Finset (Fin n)),
    setWeight P S ≤ setWeight L S
  | 0, _, _, h, _ => Nat.cast_le.mpr (latticeRank_mono h)
  | _ + 1, P, L, h, S => by
    unfold setWeight
    split_ifs
    · linarith [setWeight_mono (Kpos_mono h) (restrictSet S),
        setWeight_mono (Kneg_mono h) (restrictSet S)]
    · linarith [setWeight_mono (Qpos_mono h) (restrictSet S),
        setWeight_mono (Qneg_mono h) (restrictSet S)]

lemma setWeight_bot : ∀ {n : ℕ} (S : Finset (Fin n)),
    setWeight (⊥ : Submodule ℤ (IntFun n)) S = 0
  | 0, _ => by
    simp [setWeight, latticeRank]
  | n + 1, S => by
    have hQp : Qpos (⊥ : Submodule ℤ (IntFun (n + 1))) = ⊥ := by simp [Qpos]
    have hQn : Qneg (⊥ : Submodule ℤ (IntFun (n + 1))) = ⊥ := by simp [Qneg]
    have hKp : Kpos (⊥ : Submodule ℤ (IntFun (n + 1))) = ⊥ := by simp [Kpos]
    have hKn : Kneg (⊥ : Submodule ℤ (IntFun (n + 1))) = ⊥ := by simp [Kneg]
    unfold setWeight
    split_ifs
    · rw [hKp, hKn, setWeight_bot]; ring
    · rw [hQp, hQn, setWeight_bot]; ring

private lemma univ_finset_fin0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
  ext S
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Finset.eq_empty_of_isEmpty S

/-- Equation (A.weight-sum): `∑ S, setWeight P S = latticeRank P`. -/
theorem sum_setWeight_eq_rank : ∀ {n : ℕ} (P : Submodule ℤ (IntFun n)),
    ∑ S : Finset (Fin n), setWeight P S = (latticeRank P : ℝ)
  | 0, P => by
    rw [univ_finset_fin0, Finset.sum_singleton]
    rfl
  | n + 1, P => by
    rw [sum_finset_succ]
    simp_rw [setWeight_liftSet, setWeight_insert_last]
    have hsplit : ∑ T : Finset (Fin n),
        ((setWeight (Qpos P) T + setWeight (Qneg P) T) / 2 +
         (setWeight (Kpos P) T + setWeight (Kneg P) T) / 2) =
      ((∑ T, setWeight (Qpos P) T + ∑ T, setWeight (Kneg P) T) +
       (∑ T, setWeight (Qneg P) T + ∑ T, setWeight (Kpos P) T)) / 2 := by
      simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hsplit, sum_setWeight_eq_rank (Qpos P), sum_setWeight_eq_rank (Kneg P),
      sum_setWeight_eq_rank (Qneg P), sum_setWeight_eq_rank (Kpos P)]
    have h1 : (latticeRank (Qpos P) : ℝ) + (latticeRank (Kneg P) : ℝ) = (latticeRank P : ℝ) := by
      exact_mod_cast rank_Qpos_add_rank_Kneg P
    have h2 : (latticeRank (Qneg P) : ℝ) + (latticeRank (Kpos P) : ℝ) = (latticeRank P : ℝ) := by
      exact_mod_cast rank_Qneg_add_rank_Kpos P
    linarith

/-- The weighted functional `F(P) = ∑_S (n/2 - |S|) w_P(S)`. -/
noncomputable def F_functional {n : ℕ} (P : Submodule ℤ (IntFun n)) : ℝ :=
  ∑ S : Finset (Fin n), ((n : ℝ) / 2 - (S.card : ℝ)) * setWeight P S

/-- Equation (A.F-faces): `F(P) = r/2 + (F(Q_+) + F(Q_-) + F(K_+) + F(K_-)) / 2`. -/
lemma F_functional_recurrence {n : ℕ} (P : Submodule ℤ (IntFun (n + 1))) :
    F_functional P = (faceOverlapRank P : ℝ) / 2 +
      (F_functional (Qpos P) + F_functional (Qneg P) +
       F_functional (Kpos P) + F_functional (Kneg P)) / 2 := by
  unfold F_functional
  rw [sum_finset_succ]
  simp_rw [setWeight_liftSet, setWeight_insert_last, card_liftSet, card_insert_last_liftSet]
  have hterm : ∀ T : Finset (Fin n),
      (((n + 1 : ℕ) : ℝ) / 2 - (T.card : ℝ)) *
          ((setWeight (Qpos P) T + setWeight (Qneg P) T) / 2) +
      (((n + 1 : ℕ) : ℝ) / 2 - ((T.card + 1 : ℕ) : ℝ)) *
          ((setWeight (Kpos P) T + setWeight (Kneg P) T) / 2) =
      ((((n : ℝ) / 2 - (T.card : ℝ)) * setWeight (Qpos P) T +
        ((n : ℝ) / 2 - (T.card : ℝ)) * setWeight (Qneg P) T +
        ((n : ℝ) / 2 - (T.card : ℝ)) * setWeight (Kpos P) T +
        ((n : ℝ) / 2 - (T.card : ℝ)) * setWeight (Kneg P) T) / 2) +
      ((setWeight (Qpos P) T - setWeight (Kpos P) T) +
       (setWeight (Qneg P) T - setWeight (Kneg P) T)) / 4 := by
    intro T; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_setWeight_eq_rank (Qpos P), sum_setWeight_eq_rank (Kpos P),
    sum_setWeight_eq_rank (Qneg P), sum_setWeight_eq_rank (Kneg P)]
  have hr1 : (latticeRank (Qpos P) : ℝ) - (latticeRank (Kpos P) : ℝ) = (faceOverlapRank P : ℝ) := by
    have hle : latticeRank (Kpos P) ≤ latticeRank (Qpos P) := latticeRank_mono (Kpos_le_Qpos P)
    unfold faceOverlapRank
    exact (Nat.cast_sub hle).symm
  have hr2 : (latticeRank (Qneg P) : ℝ) - (latticeRank (Kneg P) : ℝ) = (faceOverlapRank P : ℝ) := by
    have hle : latticeRank (Kneg P) ≤ latticeRank (Qneg P) := latticeRank_mono (Kneg_le_Qneg P)
    rw [faceOverlapRank_eq_neg]
    exact (Nat.cast_sub hle).symm
  linarith

/-- Every sublattice of `IntFun 0 ≃ ℤ` has determinant at least 1. -/
private lemma latticeDet_ge_one_zero (P : Submodule ℤ (IntFun 0)) :
    1 ≤ latticeDet P := by
  by_cases hP : P = ⊥
  · subst hP; rw [latticeDet_bot]
  · have hrank_pos : 0 < latticeRank P := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      apply hP
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hli : Module.finrank ℤ P = 0 := h0
      have : Subsingleton P := Module.finrank_zero_iff.mp hli
      exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : P) 0)
    have hrank_le : latticeRank P ≤ 1 := by
      have hle : latticeRank P ≤ Module.finrank ℤ (IntFun 0) := Submodule.finrank_le P
      have htop : Module.finrank ℤ (IntFun 0) = 1 := by
        simp [IntFun, Cube]
      omega
    have hrank_eq : latticeRank P = 1 := by omega
    let b := Module.Free.chooseBasis ℤ P
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ P) = 1 := by
      rw [← Module.finrank_eq_card_chooseBasisIndex]; exact hrank_eq
    obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.mp hcard
    have hdet : latticeDet P = Real.sqrt (gramMatrix (fun i => intToReal 0 (b i : IntFun 0))).det :=
      latticeDet_eq_of_basis b
    rw [hdet]
    have hne : (b i0 : IntFun 0) ≠ 0 := by
      intro h0
      have hb0 : b i0 = 0 := Subtype.ext h0
      exact b.ne_zero i0 hb0
    obtain ⟨x0, hx0⟩ := Function.ne_iff.mp hne
    have hdet_eq : (gramMatrix (fun i => intToReal 0 (b i : IntFun 0))).det =
        dotR (intToReal 0 (b i0 : IntFun 0)) (intToReal 0 (b i0 : IntFun 0)) := by
      let _ : Unique (Module.Free.ChooseBasisIndex ℤ P) := ⟨⟨i0⟩, hi0⟩
      rw [Matrix.det_unique]
      rfl
    rw [hdet_eq]
    have h1 : (1 : ℝ) ≤ dotR (intToReal 0 (b i0 : IntFun 0)) (intToReal 0 (b i0 : IntFun 0)) := by
      unfold dotR intToReal
      have hsq : ∀ x : Cube 0, (0 : ℝ) ≤ ((b i0 : IntFun 0) x : ℝ) * ((b i0 : IntFun 0) x : ℝ) :=
        fun x => mul_self_nonneg _
      have hterm : (1 : ℝ) ≤ ((b i0 : IntFun 0) x0 : ℝ) * ((b i0 : IntFun 0) x0 : ℝ) := by
        have habs : (1 : ℤ) ≤ |(b i0 : IntFun 0) x0| := Int.one_le_abs hx0
        have habsR : (1 : ℝ) ≤ |((b i0 : IntFun 0) x0 : ℝ)| := by exact_mod_cast habs
        nlinarith [sq_abs ((b i0 : IntFun 0) x0 : ℝ)]
      calc (1 : ℝ) ≤ ((b i0 : IntFun 0) x0 : ℝ) * ((b i0 : IntFun 0) x0 : ℝ) := hterm
        _ ≤ ∑ x : Cube 0, ((b i0 : IntFun 0) x : ℝ) * ((b i0 : IntFun 0) x : ℝ) :=
          Finset.single_le_sum (fun x _ => hsq x) (Finset.mem_univ x0)
    rw [Real.le_sqrt (by positivity) (by linarith)]
    linarith

/-- Equation (A.weighted-det): `log_2 (det P) ≥ F(P)`. -/
theorem log2_det_ge_F : ∀ {n : ℕ} (P : Submodule ℤ (IntFun n)),
    F_functional P ≤ Real.logb 2 (latticeDet P)
  | 0, P => by
    have hF : F_functional P = 0 := by
      unfold F_functional
      rw [univ_finset_fin0, Finset.sum_singleton]
      simp
    rw [hF]
    exact Real.logb_nonneg (by norm_num) (latticeDet_ge_one_zero P)
  | n + 1, P => by
    rw [F_functional_recurrence]
    have hface := lemma_face_det P
    have hQp := latticeDet_pos (Qpos P)
    have hQn := latticeDet_pos (Qneg P)
    have hKp := latticeDet_pos (Kpos P)
    have hKn := latticeDet_pos (Kneg P)
    have hP := latticeDet_pos P
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) hface
    have hlhs : Real.logb 2 ((2 : ℝ) ^ faceOverlapRank P *
        latticeDet (Qpos P) * latticeDet (Qneg P) *
        latticeDet (Kpos P) * latticeDet (Kneg P)) =
      (faceOverlapRank P : ℝ) + Real.logb 2 (latticeDet (Qpos P)) +
      Real.logb 2 (latticeDet (Qneg P)) + Real.logb 2 (latticeDet (Kpos P)) +
      Real.logb 2 (latticeDet (Kneg P)) := by
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    have hrhs : Real.logb 2 (latticeDet P ^ 2) = 2 * Real.logb 2 (latticeDet P) := by
      rw [Real.logb_pow]; norm_num
    rw [hlhs, hrhs] at hlog
    linarith [log2_det_ge_F (Qpos P), log2_det_ge_F (Qneg P),
      log2_det_ge_F (Kpos P), log2_det_ge_F (Kneg P)]

/-! ## 2. Monotonicity under element deletion and mean set-size comparison -/

/-- Equation (A.weight-monotone): deleting an element cannot decrease `setWeight P S`. -/
theorem setWeight_le_erase : ∀ {n : ℕ} (P : Submodule ℤ (IntFun n))
    (S : Finset (Fin n)) (i : Fin n),
    setWeight P S ≤ setWeight P (S.erase i)
  | 0, _, _, i => Fin.elim0 i
  | n + 1, P, S, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · by_cases hlast : Fin.last n ∈ S
      · have hnot : Fin.last n ∉ S.erase (Fin.last n) := Finset.notMem_erase _ _
        have hres : restrictSet (S.erase (Fin.last n)) = restrictSet S := by
          ext k; simp [mem_restrictSet, Fin.castSucc_ne_last]
        simp only [setWeight, hlast, ↓reduceIte, hnot, hres]
        linarith [setWeight_mono (Kpos_le_Qpos P) (restrictSet S),
          setWeight_mono (Kneg_le_Qneg P) (restrictSet S)]
      · rw [Finset.erase_eq_of_notMem hlast]
    · have hne : Fin.last n ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
      have hlast_iff : Fin.last n ∈ S.erase j.castSucc ↔ Fin.last n ∈ S := by
        simp [hne]
      have hres : restrictSet (S.erase j.castSucc) = (restrictSet S).erase j := by
        ext k; simp [mem_restrictSet, Fin.castSucc_inj]
      unfold setWeight
      simp only [hlast_iff, hres]
      split_ifs
      · linarith [setWeight_le_erase (Kpos P) (restrictSet S) j,
          setWeight_le_erase (Kneg P) (restrictSet S) j]
      · linarith [setWeight_le_erase (Qpos P) (restrictSet S) j,
          setWeight_le_erase (Qneg P) (restrictSet S) j]

/-- Average weight `p_j` of a `j`-element subset of `Fin n`. -/
noncomputable def avgWeight {n : ℕ} (P : Submodule ℤ (IntFun n)) (j : ℕ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, setWeight P S) / (Nat.choose n j : ℝ)

/-- `avgWeight P j` is non-increasing for `0 ≤ j ≤ n`. -/
lemma avgWeight_step {n : ℕ} (P : Submodule ℤ (IntFun n)) {j : ℕ} (hj : j < n) :
    avgWeight P (j + 1) ≤ avgWeight P j := by
  classical
  set S1 : ℝ := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), setWeight P S
  set S0 : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j, setWeight P T
  have hdouble : ((j + 1 : ℕ) : ℝ) * S1 ≤ ((n - j : ℕ) : ℝ) * S0 := by
    have h1 : ((j + 1 : ℕ) : ℝ) * S1 =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∑ _i ∈ S, setWeight P S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      simp [Finset.sum_const, hS.2]
    have h2 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∑ _i ∈ S, setWeight P S ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∑ i ∈ S, setWeight P (S.erase i) := by
      apply Finset.sum_le_sum; intro S _
      apply Finset.sum_le_sum; intro i _
      exact setWeight_le_erase P S i
    have h3 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1),
        ∑ i ∈ S, setWeight P (S.erase i) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ _i ∈ (Finset.univ \ T), setWeight P T := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨S, i⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp ⊢
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase i S⟩
        rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
      · intro ⟨S₁, i₁⟩ hp₁ ⟨S₂, i₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hE, rfl⟩ := heq
        simp only [Finset.mem_sigma] at hp₁ hp₂
        have hS : S₁ = S₂ := by
          rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hE]
        subst hS; rfl
      · intro ⟨T, i⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hq
        refine ⟨⟨insert i T, i⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hq.2, hq.1.2]⟩
        · simp [Finset.erase_insert hq.2]
      · intro ⟨S, i⟩ _; rfl
    have h4 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ _i ∈ (Finset.univ \ T), setWeight P T = ((n - j : ℕ) : ℝ) * S0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hcard : (Finset.univ \ T).card = n - j := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT.2]
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  have hc1 : (0 : ℝ) < (Nat.choose n (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ n)
  have hc0 : (0 : ℝ) < (Nat.choose n j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
  have hbinom : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
      ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
    have h2 : (n - j) * Nat.choose n j = (j + 1) * Nat.choose n (j + 1) := by
      have := Nat.choose_succ_right_eq n j
      linarith
    exact_mod_cast h2.symm
  unfold avgWeight
  rw [div_le_div_iff₀ hc1 hc0]
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((j + 1 : ℕ) : ℝ) * (S1 * (Nat.choose n j : ℝ)) ≤
      ((j + 1 : ℕ) : ℝ) * (S0 * (Nat.choose n (j + 1) : ℝ)) := by
    calc ((j + 1 : ℕ) : ℝ) * (S1 * (Nat.choose n j : ℝ))
        = (((j + 1 : ℕ) : ℝ) * S1) * (Nat.choose n j : ℝ) := by ring
      _ ≤ (((n - j : ℕ) : ℝ) * S0) * (Nat.choose n j : ℝ) :=
          mul_le_mul_of_nonneg_right hdouble hc0.le
      _ = S0 * (((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := by ring
      _ = S0 * (((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ)) := by rw [← hbinom]
      _ = ((j + 1 : ℕ) : ℝ) * (S0 * (Nat.choose n (j + 1) : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hj1_pos

lemma avgWeight_antitone {n : ℕ} (P : Submodule ℤ (IntFun n)) {i j : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) :
    avgWeight P j ≤ avgWeight P i := by
  induction hij with
  | refl => exact le_refl _
  | @step m hm ih =>
    exact (avgWeight_step P (by omega)).trans (ih (by omega))

/-! ## 3. Degree-bounded lattice L_{n, k} and Theorem A.1 -/

/-- The lattice `L_{n, k}` of integer-valued functions on `Cube n` of Fourier degree at most `k`. -/
def degLeLattice (n k : ℕ) : Submodule ℤ (IntFun n) where
  carrier := {v | ∀ S : Finset (Fin n), k < S.card → ∑ x : Cube n, v x * chiZ S x = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {u v} hu hv S hS => by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hu S hS, hv S hS, add_zero]
  smul_mem' := fun c {v} hv S hS => by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hv S hS, mul_zero]

private lemma chiZ_snoc_liftSet {n : ℕ} (T : Finset (Fin n)) (x : Cube n) (b : Bool) :
    chiZ (liftSet T) (Fin.snoc x b) = chiZ T x := by
  unfold chiZ liftSet
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fin.snoc_castSucc]

private lemma chiZ_snoc_insert_last' {n : ℕ} (T : Finset (Fin n)) (x : Cube n) (b : Bool) :
    chiZ (insert (Fin.last n) (liftSet T)) (Fin.snoc x b) =
      (if b then (1 : ℤ) else -1) * chiZ T x := by
  unfold chiZ
  rw [Finset.prod_insert (last_not_mem_liftSet T), Fin.snoc_last]
  congr 1
  exact chiZ_snoc_liftSet T x b

private lemma sum_cube_succ_chiZ {n : ℕ} (w : IntFun (n + 1)) (T : Finset (Fin n)) :
    (∑ x : Cube (n + 1), w x * chiZ (liftSet T) x =
      (∑ y : Cube n, resPos n w y * chiZ T y) + (∑ y : Cube n, resNeg n w y * chiZ T y)) ∧
    (∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x =
      (∑ y : Cube n, resPos n w y * chiZ T y) - (∑ y : Cube n, resNeg n w y * chiZ T y)) := by
  have hsum : ∀ g : Cube (n + 1) → ℤ,
      ∑ x : Cube (n + 1), g x =
        (∑ y : Cube n, g (Fin.snoc y true)) + (∑ y : Cube n, g (Fin.snoc y false)) := by
    intro g
    let e : Cube n ⊕ Cube n ≃ Cube (n + 1) :=
      { toFun := Sum.elim (fun y => Fin.snoc y true) (fun y => Fin.snoc y false)
        invFun := fun x => if x (Fin.last n) then Sum.inl (Fin.init x) else Sum.inr (Fin.init x)
        left_inv := by rintro (y | y) <;> simp
        right_inv := by
          intro x
          cases hx : x (Fin.last n)
          · dsimp only
            rw [hx]
            simpa [hx] using Fin.snoc_init_self x
          · dsimp only
            rw [hx]
            simpa [hx] using Fin.snoc_init_self x }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  constructor
  · rw [hsum]
    simp_rw [chiZ_snoc_liftSet]
    rfl
  · rw [hsum]
    simp_rw [chiZ_snoc_insert_last']
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib,
      ← sub_eq_add_neg]
    rfl

lemma Qpos_degLeLattice_le (n k : ℕ) :
    Qpos (degLeLattice (n + 1) k) ≤ degLeLattice n k := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
  intro T hT
  have ⟨h1, h2⟩ := sum_cube_succ_chiZ w T
  have hw1 : ∑ x : Cube (n + 1), w x * chiZ (liftSet T) x = 0 :=
    hw (liftSet T) (by rw [card_liftSet]; exact hT)
  have hw2 : ∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x = 0 :=
    hw (insert (Fin.last n) (liftSet T)) (by rw [card_insert_last_liftSet]; omega)
  omega

lemma Qneg_degLeLattice_le (n k : ℕ) :
    Qneg (degLeLattice (n + 1) k) ≤ degLeLattice n k := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
  intro T hT
  have ⟨h1, h2⟩ := sum_cube_succ_chiZ w T
  have hw1 : ∑ x : Cube (n + 1), w x * chiZ (liftSet T) x = 0 :=
    hw (liftSet T) (by rw [card_liftSet]; exact hT)
  have hw2 : ∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x = 0 :=
    hw (insert (Fin.last n) (liftSet T)) (by rw [card_insert_last_liftSet]; omega)
  omega

lemma Kpos_degLeLattice_zero (n : ℕ) :
    Kpos (degLeLattice (n + 1) 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨w, ⟨hw, hwneg⟩, rfl⟩ := Submodule.mem_map.mp hu
  have hwneg0 : resNeg n w = 0 := LinearMap.mem_ker.mp hwneg
  have hvan : ∀ T : Finset (Fin n), ∑ y : Cube n, resPos n w y * chiZ T y = 0 := by
    intro T
    have ⟨_, h2⟩ := sum_cube_succ_chiZ w T
    have hw2 : ∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x = 0 :=
      hw (insert (Fin.last n) (liftSet T)) (by rw [card_insert_last_liftSet]; omega)
    have hneg0 : ∑ y : Cube n, resNeg n w y * chiZ T y = 0 := by
      rw [hwneg0]; simp
    omega
  funext y
  have hinv := fourier_inversion (fun z => (resPos n w z : ℝ)) y
  have hhat : ∀ T : Finset (Fin n), fourierCoeff (fun z => (resPos n w z : ℝ)) T = 0 := by
    intro T
    unfold fourierCoeff
    have : ∑ z : Cube n, (resPos n w z : ℝ) * chi T z =
        ((∑ z : Cube n, resPos n w z * chiZ T z : ℤ) : ℝ) := by
      push_cast; apply Finset.sum_congr rfl; intro z _; simp [chi]
    rw [this, hvan T]; simp
  have : (resPos n w y : ℝ) = 0 := by
    rw [← hinv]; simp [hhat]
  exact_mod_cast this

lemma Kneg_degLeLattice_zero (n : ℕ) :
    Kneg (degLeLattice (n + 1) 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨w, ⟨hw, hwpos⟩, rfl⟩ := Submodule.mem_map.mp hu
  have hwpos0 : resPos n w = 0 := LinearMap.mem_ker.mp hwpos
  have hvan : ∀ T : Finset (Fin n), ∑ y : Cube n, resNeg n w y * chiZ T y = 0 := by
    intro T
    have ⟨_, h2⟩ := sum_cube_succ_chiZ w T
    have hw2 : ∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x = 0 :=
      hw (insert (Fin.last n) (liftSet T)) (by rw [card_insert_last_liftSet]; omega)
    have hpos0 : ∑ y : Cube n, resPos n w y * chiZ T y = 0 := by
      rw [hwpos0]; simp
    omega
  funext y
  have hinv := fourier_inversion (fun z => (resNeg n w z : ℝ)) y
  have hhat : ∀ T : Finset (Fin n), fourierCoeff (fun z => (resNeg n w z : ℝ)) T = 0 := by
    intro T
    unfold fourierCoeff
    have : ∑ z : Cube n, (resNeg n w z : ℝ) * chi T z =
        ((∑ z : Cube n, resNeg n w z * chiZ T z : ℤ) : ℝ) := by
      push_cast; apply Finset.sum_congr rfl; intro z _; simp [chi]
    rw [this, hvan T]; simp
  have : (resNeg n w y : ℝ) = 0 := by
    rw [← hinv]; simp [hhat]
  exact_mod_cast this

lemma Kpos_degLeLattice_succ_le (n k : ℕ) :
    Kpos (degLeLattice (n + 1) (k + 1)) ≤ degLeLattice n k := by
  intro u hu
  obtain ⟨w, ⟨hw, hwneg⟩, rfl⟩ := Submodule.mem_map.mp hu
  have hwneg0 : resNeg n w = 0 := LinearMap.mem_ker.mp hwneg
  intro T hT
  have ⟨_, h2⟩ := sum_cube_succ_chiZ w T
  have hw2 : ∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x = 0 :=
    hw (insert (Fin.last n) (liftSet T)) (by rw [card_insert_last_liftSet]; omega)
  have hneg0 : ∑ y : Cube n, resNeg n w y * chiZ T y = 0 := by rw [hwneg0]; simp
  omega

lemma Kneg_degLeLattice_succ_le (n k : ℕ) :
    Kneg (degLeLattice (n + 1) (k + 1)) ≤ degLeLattice n k := by
  intro u hu
  obtain ⟨w, ⟨hw, hwpos⟩, rfl⟩ := Submodule.mem_map.mp hu
  have hwpos0 : resPos n w = 0 := LinearMap.mem_ker.mp hwpos
  intro T hT
  have ⟨_, h2⟩ := sum_cube_succ_chiZ w T
  have hw2 : ∑ x : Cube (n + 1), w x * chiZ (insert (Fin.last n) (liftSet T)) x = 0 :=
    hw (insert (Fin.last n) (liftSet T)) (by rw [card_insert_last_liftSet]; omega)
  have hpos0 : ∑ y : Cube n, resPos n w y * chiZ T y = 0 := by rw [hwpos0]; simp
  omega

/-- If `|S| > k`, then `setWeight (degLeLattice n k) S = 0`. -/
lemma setWeight_degLeLattice_eq_zero_of_gt :
    ∀ {n k : ℕ} (S : Finset (Fin n)), k < S.card → setWeight (degLeLattice n k) S = 0
  | 0, k, S, hS => by
    have : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst this; simp at hS
  | n + 1, k, S, hS => by
    unfold setWeight
    split_ifs with hlast
    · have hcard : (restrictSet S).card + 1 = S.card := by
        have hS_eq : S = insert (Fin.last n) (liftSet (restrictSet S)) := by
          ext x; refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [hlast]
          · simp [liftSet, mem_restrictSet, Fin.castSucc_ne_last]
        conv_rhs => rw [hS_eq]
        rw [card_insert_last_liftSet]
      cases k with
      | zero =>
        rw [Kpos_degLeLattice_zero, Kneg_degLeLattice_zero, setWeight_bot]; ring
      | succ k' =>
        have hgt : k' < (restrictSet S).card := by omega
        have h1 := setWeight_mono (Kpos_degLeLattice_succ_le n k') (restrictSet S)
        have h2 := setWeight_mono (Kneg_degLeLattice_succ_le n k') (restrictSet S)
        have h0 := setWeight_degLeLattice_eq_zero_of_gt (restrictSet S) hgt
        have hnn1 := setWeight_nonneg (Kpos (degLeLattice (n + 1) (k' + 1))) (restrictSet S)
        have hnn2 := setWeight_nonneg (Kneg (degLeLattice (n + 1) (k' + 1))) (restrictSet S)
        linarith
    · have hcard : (restrictSet S).card = S.card := by
        have hS_eq : S = liftSet (restrictSet S) := by
          ext x; refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [hlast, last_not_mem_liftSet]
          · simp [liftSet, mem_restrictSet]
        conv_rhs => rw [hS_eq]
        rw [card_liftSet]
      have hgt : k < (restrictSet S).card := by omega
      have h1 := setWeight_mono (Qpos_degLeLattice_le n k) (restrictSet S)
      have h2 := setWeight_mono (Qneg_degLeLattice_le n k) (restrictSet S)
      have h0 := setWeight_degLeLattice_eq_zero_of_gt (restrictSet S) hgt
      have hnn1 := setWeight_nonneg (Qpos (degLeLattice (n + 1) k)) (restrictSet S)
      have hnn2 := setWeight_nonneg (Qneg (degLeLattice (n + 1) k)) (restrictSet S)
      linarith

/-- **Theorem A.1** (Anthony 2026): For `0 ≤ k ≤ n` and every sublattice `P ≤ degLeLattice n k`
    of positive rank `h = latticeRank P`,
    `logb 2 (latticeDet P) / h ≥ A_nd n k / m_nd n k`. -/
theorem thm_lattice {n k : ℕ} (hk : k ≤ n) {P : Submodule ℤ (IntFun n)}
    (hPL : P ≤ degLeLattice n k) (hr : 0 < latticeRank P) :
    A_nd n k / (m_nd n k : ℝ) ≤ Real.logb 2 (latticeDet P) / (latticeRank P : ℝ) := by
  classical
  have hrR : (0 : ℝ) < (latticeRank P : ℝ) := by exact_mod_cast hr
  have hm_pos : (0 : ℝ) < (m_nd n k : ℝ) := by
    unfold m_nd
    have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have hle : 1 ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
      calc 1 = Nat.choose n 0 := (Nat.choose_zero_right n).symm
        _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  have hw0 : ∀ S : Finset (Fin n), k < S.card → setWeight P S = 0 := fun S hS => by
    have h1 := setWeight_mono hPL S
    have h2 := setWeight_degLeLattice_eq_zero_of_gt S hS
    have hnn := setWeight_nonneg P S
    linarith
  let μ : ℝ := (∑ j ∈ Finset.range (k + 1), (j : ℝ) * (Nat.choose n j : ℝ)) / (m_nd n k : ℝ)
  have hμ_nn : 0 ≤ μ := by
    apply div_nonneg _ hm_pos.le
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hμ_le_k : μ ≤ (k : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    calc ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), (k : ℝ) * (Nat.choose n j : ℝ) := by
          apply Finset.sum_le_sum; intro j hj
          have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right hjk (Nat.cast_nonneg _)
      _ = (k : ℝ) * (m_nd n k : ℝ) := by
          rw [← Finset.mul_sum]; unfold m_nd; push_cast; rfl
  let j0 : ℕ := Nat.floor μ
  have hj0_le_μ : (j0 : ℝ) ≤ μ := Nat.floor_le hμ_nn
  have hj0_le_k : j0 ≤ k := Nat.floor_le_of_le hμ_le_k
  have hsum_card : ∑ S : Finset (Fin n), ((S.card : ℝ) - μ) * setWeight P S =
      ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - μ) * (Nat.choose n j : ℝ) * avgWeight P j := by
    have hfilt : ∑ S : Finset (Fin n), ((S.card : ℝ) - μ) * setWeight P S =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
          ((S.card : ℝ) - μ) * setWeight P S := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro S _ hS
      rw [Finset.mem_filter] at hS
      push Not at hS
      rw [hw0 S (hS (Finset.mem_univ S)), mul_zero]
    rw [hfilt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
      (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc_pos : (0 : ℝ) < (Nat.choose n j : ℝ) := by
      exact_mod_cast Nat.choose_pos (hjk.trans hk)
    have hset : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)).filter
        (fun S => S.card = j) = (Finset.univ : Finset (Fin n)).powersetCard j := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hjk, h⟩⟩
    rw [hset]
    have hcongr : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ((S.card : ℝ) - μ) * setWeight P S =
      ((j : ℝ) - μ) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, setWeight P S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hcongr, avgWeight, mul_assoc, mul_div_cancel₀ _ hc_pos.ne']
  have hcheb : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - μ) * (Nat.choose n j : ℝ) * avgWeight P j ≤ 0 := by
    have hle : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - μ) * (Nat.choose n j : ℝ) * avgWeight P j ≤
        ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - μ) * (Nat.choose n j : ℝ) * avgWeight P j0 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc_nn : (0 : ℝ) ≤ (Nat.choose n j : ℝ) := Nat.cast_nonneg _
      by_cases hjm : (j : ℝ) ≤ μ
      · have hj_le_j0 : j ≤ j0 := Nat.le_floor hjm
        have hp : avgWeight P j0 ≤ avgWeight P j :=
          avgWeight_antitone P hj_le_j0 (hj0_le_k.trans hk)
        have hneg : ((j : ℝ) - μ) * (Nat.choose n j : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hjm) hc_nn
        nlinarith
      · push Not at hjm
        have hj0_le_j : j0 ≤ j := by
          have : (j0 : ℝ) < (j : ℝ) := hj0_le_μ.trans_lt hjm
          exact_mod_cast this.le
        have hp : avgWeight P j ≤ avgWeight P j0 :=
          avgWeight_antitone P hj0_le_j (hjk.trans hk)
        have hpos : 0 ≤ ((j : ℝ) - μ) * (Nat.choose n j : ℝ) :=
          mul_nonneg (sub_nonneg.mpr hjm.le) hc_nn
        nlinarith
    have hzero : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - μ) * (Nat.choose n j : ℝ) * avgWeight P j0 = 0 := by
      rw [← Finset.sum_mul]
      have hsum0 : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - μ) * (Nat.choose n j : ℝ) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose n j : ℝ) = (m_nd n k : ℝ) := by
          unfold m_nd; push_cast; rfl
        rw [h1]
        dsimp [μ]
        rw [div_mul_cancel₀ _ hm_pos.ne', sub_self]
      rw [hsum0, zero_mul]
    linarith
  have hF_le := log2_det_ge_F P
  have hF_eq : F_functional P = ((n : ℝ) / 2 - μ) * (latticeRank P : ℝ) -
      ∑ S : Finset (Fin n), ((S.card : ℝ) - μ) * setWeight P S := by
    unfold F_functional
    rw [← sum_setWeight_eq_rank P, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _; ring
  have hA_eq : A_nd n k / (m_nd n k : ℝ) = (n : ℝ) / 2 - μ := by
    unfold A_nd
    dsimp [μ]
    have h1 : (∑ j ∈ Finset.range (k + 1), ((n : ℝ) / 2 - (j : ℝ)) * (Nat.choose n j : ℝ)) =
        (n : ℝ) / 2 * (m_nd n k : ℝ) -
        ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (Nat.choose n j : ℝ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold m_nd; push_cast; rfl
    rw [h1, sub_div, mul_div_cancel_right₀ _ hm_pos.ne']
  rw [hA_eq, le_div_iff₀ hrR]
  linarith [hF_le, hF_eq, hsum_card, hcheb]

/-! ## 4. Sign-flip isometry to the vanishing-Chow lattice Λ_d -/

/-- The lattice `Λ_d` of integer-valued functions on `Cube n` whose Fourier coefficients
    of degree at most `d` vanish. -/
def vanishChowLattice (n d : ℕ) : Submodule ℤ (IntFun n) where
  carrier := {v | ∀ S : Finset (Fin n), S.card ≤ d → ∑ x : Cube n, v x * chiZ S x = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {u v} hu hv S hS => by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hu S hS, hv S hS, add_zero]
  smul_mem' := fun c {v} hv S hS => by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hv S hS, mul_zero]

/-- The sign-flip involution `(flipSign v) x = χ_{[n]}(x) * v x` on `IntFun n`. -/
def flipSign (n : ℕ) : IntFun n ≃ₗ[ℤ] IntFun n where
  toFun v x := chiZ Finset.univ x * v x
  invFun v x := chiZ Finset.univ x * v x
  left_inv v := by
    funext x; dsimp only
    rw [← mul_assoc, chiZ_mul_self, one_mul]
  right_inv v := by
    funext x; dsimp only
    rw [← mul_assoc, chiZ_mul_self, one_mul]
  map_add' u v := by funext x; simp [mul_add]
  map_smul' c v := by funext x; simp [mul_left_comm]

lemma dotR_flipSign {n : ℕ} (u v : IntFun n) :
    dotR (intToReal n (flipSign n u)) (intToReal n (flipSign n v)) =
      dotR (intToReal n u) (intToReal n v) := by
  unfold dotR intToReal flipSign
  apply Finset.sum_congr rfl
  intro x _
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_mul]
  have hsq : (chiZ Finset.univ x : ℝ) * (chiZ Finset.univ x : ℝ) = 1 := by
    exact_mod_cast chiZ_mul_self (Finset.univ : Finset (Fin n)) x
  calc ((chiZ Finset.univ x : ℝ) * (u x : ℝ)) * ((chiZ Finset.univ x : ℝ) * (v x : ℝ))
      = ((chiZ Finset.univ x : ℝ) * (chiZ Finset.univ x : ℝ)) * ((u x : ℝ) * (v x : ℝ)) := by ring
    _ = (u x : ℝ) * (v x : ℝ) := by rw [hsq, one_mul]

lemma latticeRank_map_flipSign {n : ℕ} (P : Submodule ℤ (IntFun n)) :
    latticeRank (P.map (flipSign n).toLinearMap) = latticeRank P := by
  unfold latticeRank
  exact ((flipSign n).submoduleMap P).symm.finrank_eq

lemma latticeDet_map_flipSign {n : ℕ} (P : Submodule ℤ (IntFun n)) :
    latticeDet (P.map (flipSign n).toLinearMap) = latticeDet P := by
  let b := Module.Free.chooseBasis ℤ P
  let e : P ≃ₗ[ℤ] P.map (flipSign n).toLinearMap := (flipSign n).submoduleMap P
  let b' := b.map e
  rw [latticeDet_eq_of_basis b', latticeDet_eq_of_basis b]
  congr 2
  ext i j
  simp only [gramMatrix, Matrix.of_apply, b', Module.Basis.map_apply]
  exact dotR_flipSign (b i : IntFun n) (b j : IntFun n)

lemma map_flipSign_vanishChowLattice {n d : ℕ} (hd : d < n) :
    (vanishChowLattice n d).map (flipSign n).toLinearMap ≤ degLeLattice n (n - 1 - d) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  intro S hS
  have hcomp : Sᶜ.card ≤ d := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hchi : ∀ x : Cube n, chiZ Finset.univ x * chiZ S x = chiZ Sᶜ x := by
    intro x
    rw [chiZ_mul]
    congr 1
    ext i
    simp [symmDiff]
  calc ∑ x : Cube n, flipSign n v x * chiZ S x
      = ∑ x : Cube n, v x * (chiZ Finset.univ x * chiZ S x) := by
        apply Finset.sum_congr rfl; intro x _; simp [flipSign]; ring
    _ = ∑ x : Cube n, v x * chiZ Sᶜ x := by
        apply Finset.sum_congr rfl; intro x _; rw [hchi x]
    _ = 0 := hv Sᶜ hcomp

/-- **Theorem A.1 for Λ_d**: For `d < n` and every sublattice `P ≤ vanishChowLattice n d`
    of positive rank `h = latticeRank P`,
    `logb 2 (latticeDet P) / h ≥ A_nd n d / (2^n - m_nd n d)`. -/
theorem thm_lattice_vanishChow {n d : ℕ} (hd : d < n) {P : Submodule ℤ (IntFun n)}
    (hPL : P ≤ vanishChowLattice n d) (hr : 0 < latticeRank P) :
    A_nd n d / ((2 ^ n - m_nd n d : ℕ) : ℝ) ≤
      Real.logb 2 (latticeDet P) / (latticeRank P : ℝ) := by
  let Q := P.map (flipSign n).toLinearMap
  have hQL : Q ≤ degLeLattice n (n - 1 - d) :=
    (Submodule.map_mono hPL).trans (map_flipSign_vanishChowLattice hd)
  have hrQ : 0 < latticeRank Q := by rw [latticeRank_map_flipSign]; exact hr
  have hmain := thm_lattice (by omega : n - 1 - d ≤ n) hQL hrQ
  have hm : m_nd n (n - 1 - d) = 2 ^ n - m_nd n d := by
    have := m_nd_symm hd; omega
  rw [latticeDet_map_flipSign, latticeRank_map_flipSign, A_nd_symm hd, hm] at hmain
  exact hmain

end Anthony2026
