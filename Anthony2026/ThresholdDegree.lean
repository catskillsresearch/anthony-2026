module

public import Anthony2026.ReverseMinkowskiBridge
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Threshold-Degree Lower Tail (Anthony 1995) and Upper-Tail Reduction

Formalizes the polynomial-separator counting lower bound of Martin Anthony (1995),
*Classification by polynomial surfaces*, Discrete Applied Mathematics 61 (1995) 91–103
(doi:10.1016/0166-218X(94)00008-2), and uses it to discharge the lower-tail half of
`ThresholdDegreeCentralHypothesis`:
- **Cover's function-counting theorem** (Anthony 1995, Lemma 2): `card_signPatterns_le_coverBound`,
  showing that `N ≥ 1` vectors in `ℝ^m` admit at most
  `coverBound N m = 2 * ∑_{i < m} C(N - 1, i)` linearly separable sign dichotomies.
- **Polynomial-separator count bound** (Anthony 1995, Theorem 3): `card_threshDeg_le_coverBound`,
  giving `|{f : BoolFun n | threshDeg f ≤ d}| ≤ coverBound (2^n) (m_{n, d})`.
- **Lower-tail concentration and odd-`n` half bound** (Anthony 1995, Theorem 4):
  `prob_threshDeg_le_half_odd`, `prob_threshDeg_lt_half_le`,
  `tendsto_prob_threshDeg_ge_half_floor`, and `tendsto_prob_threshDeg_lower_tail`.
- **Unconditional one-sided Corollary 1.1**: `cor_gap_lower_unconditional`, combining
  `thm_A_unconditional` with `tendsto_prob_threshDeg_lower_tail` with zero external hypotheses.
- **Upper-tail reduction**: reduces `ThresholdDegreeCentralHypothesis` and full two-sided
  `cor_gap` to the remaining upper-tail hypothesis `ThresholdDegreeUpperTailHypothesis`
  (and to Anthony 2026, arXiv:2610.15057v2's `ThresholdDegreeUpperHalfCeilHypothesis`).
-/

@[expose] public section

namespace Anthony2026

open Filter Topology

/-! ## Section 1: Cover's Function-Counting Theorem (Anthony 1995, Lemma 2) -/

/-- Cover–Schläfli central hyperplane arrangement bound:
    `C(N, m) = 2 * ∑_{i=0}^{m-1} C(N - 1, i)`. -/
def coverBound (N m : ℕ) : ℕ :=
  2 * ∑ i ∈ Finset.range m, Nat.choose (N - 1) i

lemma coverBound_zero_right (N : ℕ) : coverBound N 0 = 0 := by
  simp [coverBound]

lemma coverBound_one_left {m : ℕ} (hm : 1 ≤ m) : coverBound 1 m = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold coverBound
  simp only [Nat.sub_self]
  rw [Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range k, Nat.choose 0 (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Nat.choose_zero_succ i
  rw [hzero, Nat.choose_zero_right]
  omega

/-- Pascal recurrence for `coverBound`:
    `C(N + 1, m) = C(N, m) + C(N, m - 1)` for `N ≥ 1` and `m ≥ 1`. -/
lemma coverBound_succ_left {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    coverBound (N + 1) m = coverBound N m + coverBound N (m - 1) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold coverBound
  simp only [Nat.add_sub_cancel]
  rw [← mul_add]
  congr 1
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right]
  have hpascal : ∑ i ∈ Finset.range m', Nat.choose (N' + 1) (i + 1) =
      ∑ i ∈ Finset.range m', (Nat.choose N' (i + 1) + Nat.choose N' i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.choose_succ_succ, add_comm]
  simp only [Nat.succ_sub_one]
  rw [hpascal, Finset.sum_add_distrib]
  omega

/-- The set of sign patterns `f : Fin N → Bool` linearly separable by a homogeneous
    hyperplane on the `N` vectors `v : Fin N → (Fin m → ℝ)`. -/
noncomputable def signPatterns {N m : ℕ} (v : Fin N → (Fin m → ℝ)) : Finset (Fin N → Bool) :=
  by classical
  exact Finset.univ.filter (fun f : Fin N → Bool =>
    ∃ w : Fin m → ℝ, ∀ i : Fin N, 0 < signReal (f i) * ∑ j : Fin m, w j * v i j)

/-- **Cover's function-counting theorem** (Anthony 1995, Lemma 2):
    `N ≥ 1` points in `ℝ^m` admit at most `coverBound N m` homogeneous linear dichotomies. -/
theorem card_signPatterns_le_coverBound :
    ∀ (N : ℕ), 1 ≤ N → ∀ (m : ℕ) (v : Fin N → (Fin m → ℝ)),
      (signPatterns v).card ≤ coverBound N m := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro m v
    rcases m with _ | m'
    · rw [coverBound_zero_right]
      suffices h : signPatterns v = ∅ by simp [h]
      ext f
      simp only [signPatterns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro w h0
      have := h0 0
      simp at this
    · rw [coverBound_one_left (Nat.succ_pos m')]
      calc (signPatterns v).card
          ≤ (Finset.univ : Finset (Fin 1 → Bool)).card := Finset.card_le_univ _
        _ = Fintype.card (Fin 1 → Bool) := Finset.card_univ
        _ = 2 := by simp
  | succ N hN ih =>
    intro m v
    rcases m with _ | m'
    · rw [coverBound_zero_right]
      suffices h : signPatterns v = ∅ by simp [h]
      ext f
      simp only [signPatterns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro w h0
      have := h0 0
      simp at this
    · classical
      let v' : Fin N → (Fin (m' + 1) → ℝ) := fun i => v i.castSucc
      let u : Fin (m' + 1) → ℝ := v (Fin.last N)
      let res : (Fin (N + 1) → Bool) → (Fin N → Bool) := fun f i => f i.castSucc
      let Strue : Finset (Fin (N + 1) → Bool) :=
        (signPatterns v).filter (fun f => f (Fin.last N) = true)
      let Sfalse : Finset (Fin (N + 1) → Bool) :=
        (signPatterns v).filter (fun f => f (Fin.last N) = false)
      have hpart : (signPatterns v).card = Strue.card + Sfalse.card := by
        have hunion : signPatterns v = Strue ∪ Sfalse := by
          ext f
          simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter]
          cases hf : f (Fin.last N) <;> simp
        have hdisj : Disjoint Strue Sfalse := by
          rw [Finset.disjoint_left]
          intro f h1 h2
          simp only [Strue, Sfalse, Finset.mem_filter] at h1 h2
          rw [h1.2] at h2
          exact Bool.noConfusion h2.2
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      let A : Finset (Fin N → Bool) := Strue.image res
      let B : Finset (Fin N → Bool) := Sfalse.image res
      have hA_card : A.card = Strue.card := by
        apply Finset.card_image_of_injOn
        intro f₁ hf₁ f₂ hf₂ hres
        simp only [Finset.mem_coe, Strue, Finset.mem_filter] at hf₁ hf₂
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun hres j) i
        rw [hf₁.2, hf₂.2]
      have hB_card : B.card = Sfalse.card := by
        apply Finset.card_image_of_injOn
        intro f₁ hf₁ f₂ hf₂ hres
        simp only [Finset.mem_coe, Sfalse, Finset.mem_filter] at hf₁ hf₂
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun hres j) i
        rw [hf₁.2, hf₂.2]
      have hAB_sum : (signPatterns v).card = (A ∪ B).card + (A ∩ B).card := by
        rw [hpart, ← hA_card, ← hB_card, Finset.card_union_add_card_inter]
      have hAB_sub : A ∪ B ⊆ signPatterns v' := by
        intro g hg
        simp only [Finset.mem_union, A, B, Finset.mem_image, Strue, Sfalse,
          Finset.mem_filter, signPatterns, Finset.mem_univ, true_and] at hg ⊢
        rcases hg with ⟨f, ⟨⟨w, hw⟩, _⟩, rfl⟩ | ⟨f, ⟨⟨w, hw⟩, _⟩, rfl⟩
        · exact ⟨w, fun i => hw i.castSucc⟩
        · exact ⟨w, fun i => hw i.castSucc⟩
      have h1 : (A ∪ B).card ≤ coverBound N (m' + 1) :=
        (Finset.card_le_card hAB_sub).trans (ih (m' + 1) v')
      have h2 : (A ∩ B).card ≤ coverBound N m' := by
        by_cases hne : (A ∩ B).Nonempty
        · obtain ⟨g0, hg0⟩ := hne
          simp only [Finset.mem_inter, A, B, Finset.mem_image, Strue, Sfalse,
            Finset.mem_filter, signPatterns, Finset.mem_univ, true_and] at hg0
          obtain ⟨f0, ⟨⟨w0, hw0⟩, hf0t⟩, _⟩ := hg0.1
          let φ : (Fin (m' + 1) → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun w => ∑ j : Fin (m' + 1), w j * u j
              map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
              map_smul' := fun c x => by simp [mul_assoc, ← Finset.mul_sum] }
          have hφ_ne : φ w0 ≠ 0 := by
            have hpos := hw0 (Fin.last N)
            rw [hf0t, signReal_true, one_mul] at hpos
            exact ne_of_gt hpos
          have hrange : LinearMap.range φ = ⊤ := by
            rw [eq_top_iff]
            intro r _
            refine ⟨(r / φ w0) • w0, ?_⟩
            simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ_ne]
          let H : Submodule ℝ (Fin (m' + 1) → ℝ) := LinearMap.ker φ
          have hfin_H : Module.finrank ℝ H = m' := by
            have hrn := LinearMap.finrank_range_add_finrank_ker φ
            rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
            change 1 + Module.finrank ℝ H = m' + 1 at hrn
            omega
          let bH := Module.finBasisOfFinrankEq ℝ H hfin_H
          let e : (Fin m' → ℝ) ≃ₗ[ℝ] H := bH.equivFun.symm
          let vproj : Fin N → (Fin m' → ℝ) :=
            fun i j => ∑ k : Fin (m' + 1), (e (Pi.single j 1) : Fin (m' + 1) → ℝ) k * v' i k
          have hvproj_dot : ∀ (z : Fin m' → ℝ) (i : Fin N),
              ∑ j : Fin m', z j * vproj i j =
                ∑ k : Fin (m' + 1), (e z : Fin (m' + 1) → ℝ) k * v' i k := by
            intro z i
            have hz : z = ∑ j : Fin m', z j • Pi.single j (1 : ℝ) := by
              funext j
              simp [Finset.sum_apply, Pi.single_apply]
            have hez : (e z : Fin (m' + 1) → ℝ) =
                ∑ j : Fin m', z j • (e (Pi.single j 1) : Fin (m' + 1) → ℝ) := by
              conv_lhs => rw [hz]
              rw [map_sum]
              simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
            rw [hez]
            simp only [vproj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            ring
          have hinter_sub : A ∩ B ⊆ signPatterns vproj := by
            intro g hg
            simp only [Finset.mem_inter, A, B, Finset.mem_image, Strue, Sfalse,
              Finset.mem_filter, signPatterns, Finset.mem_univ, true_and] at hg ⊢
            obtain ⟨f₁, ⟨⟨w₁, hw₁⟩, hf₁t⟩, rfl⟩ := hg.1
            obtain ⟨f₂, ⟨⟨w₂, hw₂⟩, hf₂f⟩, hf₂eq⟩ := hg.2
            have hc₁ : 0 < φ w₁ := by
              have := hw₁ (Fin.last N)
              rwa [hf₁t, signReal_true, one_mul] at this
            have hc₂ : 0 < -(φ w₂) := by
              have := hw₂ (Fin.last N)
              rw [hf₂f, signReal_false] at this
              change 0 < -1 * φ w₂ at this
              linarith
            let w : Fin (m' + 1) → ℝ := (-(φ w₂)) • w₁ + (φ w₁) • w₂
            have hwH : w ∈ H := by
              show φ w = 0
              simp only [w, map_add, map_smul, smul_eq_mul]
              ring
            refine ⟨e.symm ⟨w, hwH⟩, fun i => ?_⟩
            rw [hvproj_dot]
            have heval : (e (e.symm ⟨w, hwH⟩) : Fin (m' + 1) → ℝ) = w := by
              simp
            rw [heval]
            have hdot : ∑ k : Fin (m' + 1), w k * v' i k =
                (-(φ w₂)) * (∑ k, w₁ k * v' i k) + (φ w₁) * (∑ k, w₂ k * v' i k) := by
              simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
                Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            rw [hdot, mul_add]
            have hterm1 : 0 < -(φ w₂) * (signReal (res f₁ i) * ∑ k, w₁ k * v' i k) :=
              mul_pos hc₂ (hw₁ i.castSucc)
            have hterm2 : 0 < φ w₁ * (signReal (res f₁ i) * ∑ k, w₂ k * v' i k) := by
              have hreq : res f₁ i = res f₂ i := (congrFun hf₂eq i).symm
              rw [hreq]
              exact mul_pos hc₁ (hw₂ i.castSucc)
            linarith
          exact (Finset.card_le_card hinter_sub).trans (ih m' vproj)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      rw [hAB_sum, coverBound_succ_left hN (Nat.succ_pos m'), Nat.succ_sub_one]
      exact Nat.add_le_add h1 h2

/-! ## Section 2: Polynomial-Separator Count Bound (Anthony 1995, Theorem 3) -/

/-- **Anthony (1995), Theorem 3**: the number of `n`-variable Boolean functions of threshold
    degree at most `d` is at most `coverBound (2^n) (m_{n, d})`. -/
theorem card_threshDeg_le_coverBound (n d : ℕ) :
    (Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)).card ≤
      coverBound (2 ^ n) (m_nd n d) := by
  classical
  let SubType := {S : Finset (Fin n) // S.card ≤ d}
  have hcard_cube : Fintype.card (Cube n) = 2 ^ n := card_cube n
  have hcard_sub : Fintype.card SubType = m_nd n d := by
    rw [Fintype.card_subtype]
    exact card_subsets_le n d
  let eX : Fin (2 ^ n) ≃ Cube n := (Fintype.equivFinOfCardEq hcard_cube).symm
  let eS : Fin (m_nd n d) ≃ SubType := (Fintype.equivFinOfCardEq hcard_sub).symm
  let v : Fin (2 ^ n) → (Fin (m_nd n d) → ℝ) := fun i j => chi (eS j).1 (eX i)
  let φ : BoolFun n → (Fin (2 ^ n) → Bool) := fun f i => f (eX i)
  have hφ_inj : Function.Injective φ := by
    intro f₁ f₂ h
    funext x
    have := congrFun h (eX.symm x)
    simpa [φ] using this
  let T : Finset (BoolFun n) := Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)
  have himage_sub : T.image φ ⊆ signPatterns v := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [signPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
    have hspec : ∃ p : Cube n → ℝ, SignRepresents (threshDeg f) p f := by
      unfold threshDeg
      exact Nat.find_spec (⟨n, exists_signRepresents_n f⟩ : ∃ d', ∃ p, SignRepresents d' p f)
    obtain ⟨p, hp_deg, hp_sign⟩ := hspec
    refine ⟨fun j => fourierCoeff p (eS j).1, fun i => ?_⟩
    have hpx : p (eX i) = ∑ j : Fin (m_nd n d), fourierCoeff p (eS j).1 * v i j := by
      rw [← fourier_inversion p (eX i)]
      have hfilt : ∑ S : Finset (Fin n), fourierCoeff p S * chi S (eX i) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
            fourierCoeff p S * chi S (eX i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro S _ hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
        rw [hp_deg S (lt_of_le_of_lt hf hS), zero_mul]
      rw [hfilt]
      calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
              fourierCoeff p S * chi S (eX i)
          = ∑ S : SubType, fourierCoeff p S.1 * chi S.1 (eX i) :=
            (Finset.sum_subtype (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d))
              (p := fun S : Finset (Fin n) => S.card ≤ d)
              (fun _ => by simp) (fun S => fourierCoeff p S * chi S (eX i)))
        _ = ∑ j : Fin (m_nd n d), fourierCoeff p (eS j).1 * v i j :=
            (Equiv.sum_comp eS (fun S : SubType => fourierCoeff p S.1 * chi S.1 (eX i))).symm
    rw [← hpx]
    exact hp_sign (eX i)
  calc T.card = (T.image φ).card := (Finset.card_image_of_injective T hφ_inj).symm
    _ ≤ (signPatterns v).card := Finset.card_le_card himage_sub
    _ ≤ coverBound (2 ^ n) (m_nd n d) :=
        card_signPatterns_le_coverBound (2 ^ n) (Nat.one_le_two_pow) (m_nd n d) v

/-! ## Section 3: Odd-`n` Half Bound and Hoeffding Lower Tail (Anthony 1995, Theorem 4) -/

/-- **Anthony (1995), Theorem 4 (odd-`n` half bound)**: for odd `n`, at most half of all
    `n`-variable Boolean functions have threshold degree at most `⌊n/2⌋`. -/
theorem prob_threshDeg_le_half_odd {n : ℕ} (hn : Odd n) :
    ((Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ n / 2)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ := hn
  have hhalf : (2 * k + 1) / 2 = k := by omega
  rw [hhalf]
  have hm_eq : m_nd (2 * k + 1) k = 2 ^ (2 * k) := by
    have hsym := m_nd_symm (n := 2 * k + 1) (d := k) (by omega)
    have hsub : 2 * k + 1 - 1 - k = k := by omega
    rw [hsub] at hsym
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
    omega
  have hcov : coverBound (2 ^ (2 * k + 1)) (m_nd (2 * k + 1) k) = 2 ^ (2 ^ (2 * k + 1) - 1) := by
    rw [hm_eq]
    unfold coverBound
    set M := 2 ^ (2 * k + 1) - 1
    have hM_odd : M = 2 * (2 ^ (2 * k) - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
      omega
    have hsymM := m_nd_symm (n := M) (d := 2 ^ (2 * k) - 1) (by omega)
    have hsubM : M - 1 - (2 ^ (2 * k) - 1) = 2 ^ (2 * k) - 1 := by omega
    rw [hsubM] at hsymM
    have hrange : 2 ^ (2 * k) - 1 + 1 = 2 ^ (2 * k) := by
      have : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
      omega
    unfold m_nd at hsymM
    rw [hrange] at hsymM
    omega
  have hle : (Finset.univ.filter (fun f : BoolFun (2 * k + 1) => threshDeg f ≤ k)).card ≤
      2 ^ (2 ^ (2 * k + 1) - 1) :=
    (card_threshDeg_le_coverBound (2 * k + 1) k).trans_eq hcov
  have hcard_bf : Fintype.card (BoolFun (2 * k + 1)) = 2 * 2 ^ (2 ^ (2 * k + 1) - 1) := by
    rw [card_boolFun]
    have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
    conv_lhs => rw [show 2 ^ (2 * k + 1) = (2 ^ (2 * k + 1) - 1) + 1 by omega]
    rw [pow_succ']
  rw [hcard_bf]
  have hleR : ((Finset.univ.filter (fun f : BoolFun (2 * k + 1) => threshDeg f ≤ k)).card : ℝ) ≤
      (2 : ℝ) ^ (2 ^ (2 * k + 1) - 1) := by exact_mod_cast hle
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Elementary Hoeffding / Chernoff tail bound for the symmetric binomial distribution
    `Bin(M, 1/2)` (reusing `half_exp_add_exp_neg_le` from `ChowCounting.lean`):
    for `1 ≤ M` and `2 * k ≤ M`, with `L = M / 2 - k`,
    `∑_{i=0}^k C(M, i) ≤ 2^M * exp(-2 L^2 / M)`. -/
lemma sum_choose_le_hoeffding {M k : ℕ} (hM : 1 ≤ M) (hk : 2 * k ≤ M) :
    (∑ i ∈ Finset.range (k + 1), (Nat.choose M i : ℝ)) ≤
      (2 : ℝ) ^ M * Real.exp (-2 * (((M : ℝ) / 2 - (k : ℝ)) ^ 2) / (M : ℝ)) := by
  set L : ℝ := (M : ℝ) / 2 - (k : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hL_nn : 0 ≤ L := by
    have : (2 : ℝ) * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    dsimp [L]; linarith
  set t : ℝ := 4 * L / (M : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hstep1 : (∑ i ∈ Finset.range (k + 1), (Nat.choose M i : ℝ)) ≤
      Real.exp (t * (k : ℝ)) * ∑ i ∈ Finset.range (M + 1), (Nat.choose M i : ℝ) * (Real.exp (-t)) ^ i := by
    rw [Finset.mul_sum]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (M + 1) :=
      Finset.range_mono (by omega)
    calc (∑ i ∈ Finset.range (k + 1), (Nat.choose M i : ℝ))
        ≤ ∑ i ∈ Finset.range (k + 1),
            Real.exp (t * (k : ℝ)) * ((Nat.choose M i : ℝ) * (Real.exp (-t)) ^ i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : (i : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hexp_ge : 1 ≤ Real.exp (t * ((k : ℝ) - (i : ℝ))) :=
            Real.one_le_exp (mul_nonneg ht_nn (sub_nonneg.mpr hik))
          have hpow : (Real.exp (-t)) ^ i = Real.exp (-(t * (i : ℝ))) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
          rw [hpow]
          have hmul : Real.exp (t * (k : ℝ)) * Real.exp (-(t * (i : ℝ))) =
              Real.exp (t * ((k : ℝ) - (i : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          have hnn : (0 : ℝ) ≤ (Nat.choose M i : ℝ) := by positivity
          calc (Nat.choose M i : ℝ)
              = (Nat.choose M i : ℝ) * 1 := (mul_one _).symm
            _ ≤ (Nat.choose M i : ℝ) * Real.exp (t * ((k : ℝ) - (i : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_ge hnn
            _ = Real.exp (t * (k : ℝ)) * ((Nat.choose M i : ℝ) * Real.exp (-(t * (i : ℝ)))) := by
                rw [← hmul]; ring
      _ ≤ ∑ i ∈ Finset.range (M + 1),
            Real.exp (t * (k : ℝ)) * ((Nat.choose M i : ℝ) * (Real.exp (-t)) ^ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hbinom : ∑ i ∈ Finset.range (M + 1), (Nat.choose M i : ℝ) * (Real.exp (-t)) ^ i =
      (Real.exp (-t) + 1) ^ M := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_comm]
  have hcosh : Real.exp (-t) + 1 ≤ 2 * Real.exp (-t / 2 + t ^ 2 / 8) := by
    have hc := half_exp_add_exp_neg_le (t / 2)
    have hfactor : Real.exp (-t) + 1 =
        2 * Real.exp (-t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by
      have h1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
        rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
      have h2 : Real.exp (-t / 2) * Real.exp (-(t / 2)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [hfactor]
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-t / 2))
    calc 2 * Real.exp (-t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2)
        ≤ 2 * Real.exp (-t / 2) * Real.exp ((t / 2) ^ 2 / 2) := hmul
      _ = 2 * Real.exp (-t / 2 + t ^ 2 / 8) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpow_le : (Real.exp (-t) + 1) ^ M ≤ (2 : ℝ) ^ M * Real.exp ((M : ℝ) * (-t / 2 + t ^ 2 / 8)) := by
    calc (Real.exp (-t) + 1) ^ M
        ≤ (2 * Real.exp (-t / 2 + t ^ 2 / 8)) ^ M :=
          pow_le_pow_left₀ (by positivity) hcosh M
      _ = (2 : ℝ) ^ M * (Real.exp (-t / 2 + t ^ 2 / 8)) ^ M := mul_pow _ _ _
      _ = (2 : ℝ) ^ M * Real.exp ((M : ℝ) * (-t / 2 + t ^ 2 / 8)) := by
          rw [← Real.exp_natCast_mul]
  calc (∑ i ∈ Finset.range (k + 1), (Nat.choose M i : ℝ))
      ≤ Real.exp (t * (k : ℝ)) * ((2 : ℝ) ^ M * Real.exp ((M : ℝ) * (-t / 2 + t ^ 2 / 8))) := by
        rw [hbinom] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    _ = (2 : ℝ) ^ M * Real.exp (t * (k : ℝ) + (M : ℝ) * (-t / 2 + t ^ 2 / 8)) := by
        rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    _ = (2 : ℝ) ^ M * Real.exp (-2 * L ^ 2 / (M : ℝ)) := by
        congr 2
        dsimp [t, L]
        field_simp [hM_pos.ne']
        ring

/-- Symmetry bound for `m_{n, ⌊n/2⌋ - 1}`:
    for `n ≥ 2`, `2 * m_{n, n/2 - 1} + C(n, n/2) ≤ 2^n`. -/
lemma two_mul_m_nd_add_choose_le {n : ℕ} (hn : 2 ≤ n) :
    2 * m_nd n (n / 2 - 1) + Nat.choose n (n / 2) ≤ 2 ^ n := by
  have hsym := m_nd_symm (n := n) (d := n / 2 - 1) (by omega)
  have hle : m_nd n (n / 2 - 1) + Nat.choose n (n / 2) ≤ m_nd n (n - 1 - (n / 2 - 1)) := by
    have hstep : m_nd n (n / 2) = m_nd n (n / 2 - 1) + Nat.choose n (n / 2) := by
      unfold m_nd
      rw [show n / 2 + 1 = (n / 2 - 1 + 1) + 1 by omega, Finset.sum_range_succ]
      congr 1
      have : n / 2 - 1 + 1 = n / 2 := by omega
      rw [this]
    rw [← hstep]
    unfold m_nd
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  omega

/-- Elementary central binomial lower bound: `2^n ≤ (n + 1) * C(n, n/2)`. -/
lemma two_pow_le_succ_mul_choose_half (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  rw [← Nat.sum_range_choose n]
  calc ∑ j ∈ Finset.range (n + 1), Nat.choose n j
      ≤ ∑ _j ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
        Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j n)
    _ = (n + 1) * Nat.choose n (n / 2) := by simp

/-- **Anthony (1995), Theorem 4 (quantitative lower-tail bound)**: for all `n ≥ 2`,
    `Pr(threshDeg f < ⌊n/2⌋) ≤ exp(-2^{n-1} / (n + 1)^2)`. -/
theorem prob_threshDeg_lt_half_le {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.univ.filter (fun f : BoolFun n => threshDeg f < n / 2)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ) ≤
        Real.exp (-((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2) := by
  have hfilt_eq : Finset.univ.filter (fun f : BoolFun n => threshDeg f < n / 2) =
      Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ n / 2 - 1) := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt_eq]
  have hcov := card_threshDeg_le_coverBound n (n / 2 - 1)
  set M := 2 ^ n - 1
  set m := m_nd n (n / 2 - 1)
  have hm_pos : 1 ≤ m := by
    unfold m m_nd
    rw [Finset.sum_range_succ']
    simp
  have hM_pos : 1 ≤ M := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have h2m_le : 2 * m + Nat.choose n (n / 2) ≤ 2 ^ n := two_mul_m_nd_add_choose_le hn
  have hk_le : 2 * (m - 1) ≤ M := by omega
  have hhoeff := sum_choose_le_hoeffding hM_pos hk_le
  have hrange_eq : m - 1 + 1 = m := by omega
  rw [hrange_eq] at hhoeff
  have hcent : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (Nat.choose n (n / 2) : ℝ) := by
    exact_mod_cast two_pow_le_succ_mul_choose_half n
  have h2mR : 2 * (m : ℝ) + (Nat.choose n (n / 2) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast h2m_le
  have hMR : (M : ℝ) = (2 : ℝ) ^ n - 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]; simp
  have hm1R : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm_pos]; simp
  have hL_ge : (2 : ℝ) ^ n / (2 * ((n : ℝ) + 1)) ≤ (M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ) := by
    rw [hMR, hm1R]
    have hdiv : (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (Nat.choose n (n / 2) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : (2 : ℝ) ^ n / (2 * ((n : ℝ) + 1)) = ((2 : ℝ) ^ n / ((n : ℝ) + 1)) / 2 := by
      rw [div_div, mul_comm]
    linarith
  have hexp_le : -2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ) ≤
      -((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2 := by
    have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ n := by rw [hMR]; linarith
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hsq_ge : ((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) ^ 2 ≤
        ((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL_ge 2
    have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ']
    have hnum : ((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2 ≤
        2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ) := by
      calc ((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2
          = 2 * ((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) ^ 2 / (2 : ℝ) ^ n := by
            rw [hpow_split]; field_simp
        _ ≤ 2 * ((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) ^ 2 / (M : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hM_posR hM_le_pow
        _ ≤ 2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hM_posR.le
    have hneg1 : -2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ) =
        -(2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ)) := by ring
    have hneg2 : -((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2 =
        -(((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2) := by ring
    rw [hneg1, hneg2]; linarith
  have hcard_bf : (Fintype.card (BoolFun n) : ℝ) = 2 * (2 : ℝ) ^ M := by
    rw [card_boolFun]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    conv_lhs => rw [show 2 ^ n = M + 1 by omega]
    rw [pow_succ']
    push_cast; ring
  have hcovR : ((Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ n / 2 - 1)).card : ℝ) ≤
      2 * ∑ i ∈ Finset.range m, (Nat.choose M i : ℝ) := by
    unfold coverBound at hcov
    exact_mod_cast hcov
  rw [hcard_bf]
  calc ((Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ n / 2 - 1)).card : ℝ) / (2 * (2 : ℝ) ^ M)
      ≤ (2 * ∑ i ∈ Finset.range m, (Nat.choose M i : ℝ)) / (2 * (2 : ℝ) ^ M) :=
        div_le_div_of_nonneg_right hcovR (by positivity)
    _ = (∑ i ∈ Finset.range m, (Nat.choose M i : ℝ)) / (2 : ℝ) ^ M := by
        rw [mul_div_mul_left _ _ (by norm_num)]
    _ ≤ ((2 : ℝ) ^ M * Real.exp (-2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ))) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hhoeff (by positivity)
    _ = Real.exp (-2 * (((M : ℝ) / 2 - ((m - 1 : ℕ) : ℝ)) ^ 2) / (M : ℝ)) :=
        mul_div_cancel_left₀ _ (by positivity)
    _ ≤ Real.exp (-((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2) :=
        Real.exp_le_exp.mpr hexp_le

/-- **Anthony (1995), Theorem 4**: almost every Boolean function has threshold degree
    at least `⌊n/2⌋`, i.e., `Pr(⌊n/2⌋ ≤ threshDeg f) → 1`. -/
theorem tendsto_prob_threshDeg_ge_half_floor :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n => n / 2 ≤ threshDeg f)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  have hexp_zero : Tendsto (fun n : ℕ => Real.exp (-((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2))
      atTop (nhds 0) := by
    rw [Real.tendsto_exp_comp_nhds_zero]
    have hdiv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop 12] with n hn
      rw [le_div_iff₀ (by positivity)]
      have hnat : n * (n + 1) ^ 2 ≤ 2 ^ (n - 1) := by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ihm =>
          have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
            rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
          rw [hpow]
          have hstep : (m + 1) * (m + 1 + 1) ^ 2 ≤ 2 * (m * (m + 1) ^ 2) := by
            nlinarith
          omega
      exact_mod_cast hnat
    have hneg : Tendsto (fun n : ℕ => -(((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    exact hneg.congr (fun n => by rw [neg_div])
  have h1m : Tendsto (fun n : ℕ => 1 - Real.exp (-((2 : ℝ) ^ (n - 1)) / ((n : ℝ) + 1) ^ 2))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1m tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlt := prob_threshDeg_lt_half_le hn
    have hcomp : (Finset.univ.filter (fun f : BoolFun n => threshDeg f < n / 2)).card +
        (Finset.univ.filter (fun f : BoolFun n => n / 2 ≤ threshDeg f)).card =
        Fintype.card (BoolFun n) := by
      have hcompl : (Finset.univ.filter (fun f : BoolFun n => n / 2 ≤ threshDeg f)) =
          (Finset.univ.filter (fun f : BoolFun n => threshDeg f < n / 2))ᶜ := by
        ext f; simp [not_lt]
      rw [hcompl, Finset.card_add_card_compl]
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    have hsum1 : ((Finset.univ.filter (fun f : BoolFun n => threshDeg f < n / 2)).card : ℝ) /
          (Fintype.card (BoolFun n) : ℝ) +
        ((Finset.univ.filter (fun f : BoolFun n => n / 2 ≤ threshDeg f)).card : ℝ) /
          (Fintype.card (BoolFun n) : ℝ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hcard_pos.ne']
      exact_mod_cast hcomp
    linarith
  · filter_upwards with n
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-! ## Section 4: Lower Tail of `ThresholdDegreeCentralHypothesis` and Unconditional One-Sided Corollary 1.1 -/

/-- The lower-tail half of `ThresholdDegreeCentralHypothesis` (proved unconditionally from
    Anthony 1995, Theorem 4): for every `ε > 0`,
    `Pr((td(f) - n/2) / √(n ln n) > -ε) → 1`. -/
theorem tendsto_prob_threshDeg_lower_tail {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          -ε < ((threshDeg f : ℝ) - (n : ℝ) / 2) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_prob_threshDeg_ge_half_floor tendsto_const_nhds ?_ ?_
  · have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop atTop := by
      have hprod : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact Filter.tendsto_atTop_atTop.mpr (fun b => by
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hprod (max b 0 ^ 2)
        refine ⟨N, fun n hn => ?_⟩
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt (hN n hn))
    have hev := hsqrt.eventually (Filter.eventually_gt_atTop (1 / ε))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with n hsq _
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      lt_trans (by positivity) hsq
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    apply div_le_div_of_nonneg_right _ hcard_pos.le
    have hsub : Finset.univ.filter (fun f : BoolFun n => n / 2 ≤ threshDeg f) ⊆
        Finset.univ.filter (fun f : BoolFun n =>
          -ε < ((threshDeg f : ℝ) - (n : ℝ) / 2) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hfloor : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n / 2) + 1 := by omega
        have hR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have htd : ((n / 2 : ℕ) : ℝ) ≤ (threshDeg f : ℝ) := by exact_mod_cast hf
      have hdiff : -1 ≤ (threshDeg f : ℝ) - (n : ℝ) / 2 := by linarith
      rw [lt_div_iff₀ hsq_pos]
      have h1 : 1 < ε * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have := (div_lt_iff₀ hε).mp hsq
        linarith
      linarith
    exact_mod_cast Finset.card_le_card hsub
  · filter_upwards with n
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- **Unconditional One-Sided Corollary 1.1** (zero external hypotheses): combining
    `thm_A_unconditional` (via Reverse Minkowski) and `tendsto_prob_threshDeg_lower_tail`
    (via Anthony 1995, Theorem 4), for every `ε > 0`,
    `Pr((td(f) - D_B(f)) / √(n ln n) > 1/2 - ε) → 1`. -/
theorem cor_gap_lower_unconditional {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          1 / 2 - ε < ((threshDeg f : ℝ) - (detDeg f : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) := by
  have h1 := thm_A_unconditional (half_pos hε)
  have h2 := tendsto_prob_threshDeg_lower_tail (half_pos hε)
  have hsum : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε / 2)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) +
      ((Finset.univ.filter (fun f : BoolFun n =>
          -(ε / 2) < ((threshDeg f : ℝ) - (n : ℝ) / 2) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) - 1) atTop (nhds 1) := by
    have h := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    let A := Finset.univ.filter (fun f : BoolFun n =>
      |((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε / 2)
    let B := Finset.univ.filter (fun f : BoolFun n =>
      -(ε / 2) < ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
    let C := Finset.univ.filter (fun f : BoolFun n =>
      1 / 2 - ε < ((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
    have hsub : A ∩ B ⊆ C := by
      intro f hf
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at hf ⊢
      have hA_lo : 1 / 2 - ε / 2 < ((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        linarith [(abs_lt.mp hf.1).1]
      have heq : ((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
          ((n : ℝ) / 2 - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
          ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    have hinc := Finset.card_union_add_card_inter A B
    have hunion : (A ∪ B).card ≤ Fintype.card (BoolFun n) :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hleC : (A ∩ B).card ≤ C.card := Finset.card_le_card hsub
    have hnat : A.card + B.card ≤ Fintype.card (BoolFun n) + C.card := by omega
    have hR : (A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ) ≤ (C.card : ℝ) := by
      have : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card (BoolFun n) : ℝ) + (C.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    show (A.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) +
        (B.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) - 1 ≤
        (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
    rw [← add_div, sub_le_iff_le_add]
    have := div_le_div_of_nonneg_right hR hcard_pos.le
    rw [sub_div, div_self hcard_pos.ne'] at this
    linarith
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-! ## Section 5: Upper-Tail Reduction of `ThresholdDegreeCentralHypothesis` -/

/-- Remaining upper-tail half of `ThresholdDegreeCentralHypothesis`: for every `ε > 0`,
    `Pr((td(f) - n/2) / √(n ln n) < ε) → 1`. -/
def ThresholdDegreeUpperTailHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1)

/-- Sharp upper-bound hypothesis of Anthony (2026), *Almost every Boolean function has central
    threshold degree* (arXiv:2610.15057v2): `Pr(td(f) ≤ ⌈n/2⌉) → 1`. -/
def ThresholdDegreeUpperHalfCeilHypothesis : Prop :=
  Tendsto (fun n : ℕ =>
    ((Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ (n + 1) / 2)).card : ℝ) /
      (Fintype.card (BoolFun n) : ℝ))
    atTop (nhds 1)

/-- Anthony (2026, arXiv:2610.15057v2)'s `⌈n/2⌉` upper bound implies
    `ThresholdDegreeUpperTailHypothesis`. -/
theorem upperTail_of_upperHalfCeil (h : ThresholdDegreeUpperHalfCeilHypothesis) :
    ThresholdDegreeUpperTailHypothesis := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop atTop := by
      have hprod : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact Filter.tendsto_atTop_atTop.mpr (fun b => by
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hprod (max b 0 ^ 2)
        refine ⟨N, fun n hn => ?_⟩
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt (hN n hn))
    have hev := hsqrt.eventually (Filter.eventually_gt_atTop (1 / ε))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with n hsq _
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      lt_trans (by positivity) hsq
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    apply div_le_div_of_nonneg_right _ hcard_pos.le
    have hsub : Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ (n + 1) / 2) ⊆
        Finset.univ.filter (fun f : BoolFun n =>
          ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < ε) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hceil : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
        have hnat : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
        have hR : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have htd : (threshDeg f : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hf
      rw [div_lt_iff₀ hsq_pos]
      have h1 : 1 < ε * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have := (div_lt_iff₀ hε).mp hsq
        linarith
      linarith
    exact_mod_cast Finset.card_le_card hsub
  · filter_upwards with n
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- Combining the unconditionally proved lower tail (Anthony 1995, Theorem 4) with
    `ThresholdDegreeUpperTailHypothesis` yields `ThresholdDegreeCentralHypothesis`. -/
theorem thresholdDegreeCentral_of_upperTail (hU : ThresholdDegreeUpperTailHypothesis) :
    ThresholdDegreeCentralHypothesis := by
  intro ε hε
  have h1 := tendsto_prob_threshDeg_lower_tail hε
  have h2 := hU ε hε
  have hsum : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          -ε < ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) +
      ((Finset.univ.filter (fun f : BoolFun n =>
          ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ) - 1) atTop (nhds 1) := by
    have h := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    let A := Finset.univ.filter (fun f : BoolFun n =>
      -ε < ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
    let B := Finset.univ.filter (fun f : BoolFun n =>
      ((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < ε)
    let C := Finset.univ.filter (fun f : BoolFun n =>
      |((threshDeg f : ℝ) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))| < ε)
    have hsub : A ∩ B ⊆ C := by
      intro f hf
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at hf ⊢
      exact abs_lt.mpr hf
    have hinc := Finset.card_union_add_card_inter A B
    have hunion : (A ∪ B).card ≤ Fintype.card (BoolFun n) :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hleC : (A ∩ B).card ≤ C.card := Finset.card_le_card hsub
    have hnat : A.card + B.card ≤ Fintype.card (BoolFun n) + C.card := by omega
    have hR : (A.card : ℝ) + (B.card : ℝ) - (Fintype.card (BoolFun n) : ℝ) ≤ (C.card : ℝ) := by
      have : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card (BoolFun n) : ℝ) + (C.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    show (A.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) +
        (B.card : ℝ) / (Fintype.card (BoolFun n) : ℝ) - 1 ≤
        (C.card : ℝ) / (Fintype.card (BoolFun n) : ℝ)
    rw [← add_div, sub_le_iff_le_add]
    have := div_le_div_of_nonneg_right hR hcard_pos.le
    rw [sub_div, div_self hcard_pos.ne'] at this
    linarith
  · intro n
    dsimp only
    have hcard_pos : (0 : ℝ) < (Fintype.card (BoolFun n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := BoolFun n)
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- **Corollary 1.1 (upper-tail reduction)**: assuming only `ThresholdDegreeUpperTailHypothesis`
    (Reverse Minkowski and Anthony 1995's lower tail are both discharged),
    `(td(f) - D_B(f)) / √(n ln n) → 1/2` in probability. -/
theorem cor_gap_of_upperTail (hU : ThresholdDegreeUpperTailHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  cor_gap_unconditional (thresholdDegreeCentral_of_upperTail hU) hε

/-- **Corollary 1.1 (sharp upper-bound reduction)**: assuming only
    `ThresholdDegreeUpperHalfCeilHypothesis` (Anthony 2026, arXiv:2610.15057v2),
    `(td(f) - D_B(f)) / √(n ln n) → 1/2` in probability. -/
theorem cor_gap_of_upperHalfCeil (hU : ThresholdDegreeUpperHalfCeilHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun f : BoolFun n =>
          |((threshDeg f : ℝ) - (detDeg f : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2| < ε)).card : ℝ) /
        (Fintype.card (BoolFun n) : ℝ))
      atTop (nhds 1) :=
  cor_gap_of_upperTail (upperTail_of_upperHalfCeil hU) hε

end Anthony2026
