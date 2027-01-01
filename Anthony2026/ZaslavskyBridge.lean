module

public import Anthony2026.ConstantFraction
public import PaperLib.Geometry.HyperplaneArrangement.Zaslavsky

/-!
# Zaslavsky–Whitney Bridge and Anthony's Lemma 2

Connects the vendored formalization of Zaslavsky's theorem
(`PaperLib.Geometry.HyperplaneArrangement.Zaslavsky`, from `google-deepmind/formal-papers`)
to binary Reed–Muller erasure recovery, proving **Lemma 2** of Martin Anthony,
*Almost every Boolean function has central threshold degree* (arXiv:2610.15057v2, 2026):

1. **Whitney–Zaslavsky region formula (`regionCount_eq_whitney_sum`)**:
   For any finite central real hyperplane arrangement `A`,
   `(regionCount A : ℤ) = ∑ U ∈ A.powerset, (-1 : ℤ) ^ (U.card + (finrank ℝ V - finrank ℝ ↥(⨅ H ∈ U, H.direction)))`.
2. **Binary Reed–Muller codes (`rmCode`)**:
   Definition of `RM(n, k) ≤ (Cube n → ZMod 2)`, exact dimension `finrank = m_nd n k`,
   and duality `(rmCode n d)ᗮ = rmCode n (n - d - 1)` for `d < n`.
3. **Anthony's Lemma 2 (`prob_threshDeg_gt_le_two_mul_blockErasureFailProb`)**:
   For `1 ≤ d < n`,
   `uniformBoolProb n (fun f => d < threshDeg f) ≤ 2 * blockErasureFailProb (rmCode n (n - d - 1)) (1 / 2)`.
-/

@[expose] public section

namespace Anthony2026

open Finset BigOperators Real Filter HyperplaneArrangement
open Module (finrank)

/-! ## Section 1: Whitney–Zaslavsky Formula for Central Arrangements -/

/-- Auxiliary alternating sum over a nonempty fiber: `∑_{∅ ≠ S ⊆ B} (-1)^{|S|} = -1`. -/
private lemma sum_powerset_nonempty_neg_one {α : Type*} [DecidableEq α] {B : Finset α}
    (hB : B.Nonempty) :
    ∑ S ∈ B.powerset.erase ∅, (-1 : ℤ) ^ S.card = -1 := by
  have hfull : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = 0 := by
    have h := Finset.prod_one_add (s := B) (f := fun _ : α => (-1 : ℤ))
    have hzero : ∏ _i ∈ B, ((1 : ℤ) + (-1 : ℤ)) = 0 := by
      obtain ⟨b, hb⟩ := hB
      exact Finset.prod_eq_zero hb (by ring)
    rw [hzero] at h
    have hrhs : ∑ S ∈ B.powerset, ∏ _i ∈ S, (-1 : ℤ) = ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card := by
      apply Finset.sum_congr rfl; intro S _; rw [Finset.prod_const]
    linarith
  have h0 : (∅ : Finset α) ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset B)
  rw [← Finset.add_sum_erase _ _ h0] at hfull
  simp only [Finset.card_empty, pow_zero] at hfull
  linarith

/-- Grouping `∑_{U ⊆ s} (-1)^{|U|} g (U.image f)` by `V = U.image f` collapses fibers:
    `∑_{U ⊆ s} (-1)^{|U|} g (U.image f) = ∑_{V ⊆ s.image f} (-1)^{|V|} g V`. -/
private lemma sum_powerset_neg_one_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (g : Finset β → ℤ) :
    ∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card * g (U.image f) =
      ∑ V ∈ (s.image f).powerset, (-1 : ℤ) ^ V.card * g V := by
  have hpart : ∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card * g (U.image f) =
      ∑ V ∈ (s.image f).powerset,
        ∑ U ∈ s.powerset.filter (fun U => U.image f = V), (-1 : ℤ) ^ U.card * g (U.image f) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun U : Finset α => U.image f)]
    intro U hU
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hU))
  rw [hpart]
  apply Finset.sum_congr rfl
  intro V hV
  have hVsub : V ⊆ s.image f := Finset.mem_powerset.mp hV
  have hconst : ∑ U ∈ s.powerset.filter (fun U => U.image f = V), (-1 : ℤ) ^ U.card * g (U.image f) =
      (∑ U ∈ s.powerset.filter (fun U => U.image f = V), (-1 : ℤ) ^ U.card) * g V := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U hU
    rw [(Finset.mem_filter.mp hU).2]
  rw [hconst]
  congr 1
  have hfiber : ∀ W : Finset β, W ⊆ s.image f →
      ∑ U ∈ s.powerset.filter (fun U => U.image f = W), (-1 : ℤ) ^ U.card = (-1 : ℤ) ^ W.card := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      have hflt : s.powerset.filter (fun U => U.image f = ∅) = {∅} := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.image_eq_empty]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset s, h⟩⟩
      rw [hflt]; simp
    | @insert b W hb ih =>
      intro hsub
      have hb_mem : b ∈ s.image f := hsub (Finset.mem_insert_self b W)
      have hW_sub : W ⊆ s.image f := (Finset.subset_insert b W).trans hsub
      let Fb : Finset α := s.filter (fun a => f a = b)
      have hFb_ne : Fb.Nonempty := by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb_mem
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hbij : ∑ U ∈ s.powerset.filter (fun U => U.image f = insert b W), (-1 : ℤ) ^ U.card =
          ∑ p ∈ (Fb.powerset.erase ∅) ×ˢ (s.powerset.filter (fun U => U.image f = W)),
            (-1 : ℤ) ^ (p.1.card + p.2.card) := by
        refine Finset.sum_bij (fun U _ => (U.filter (fun a => f a = b), U.filter (fun a => f a ≠ b)))
          ?_ ?_ ?_ ?_
        · intro U hU
          have ⟨hUs, hUim⟩ := Finset.mem_filter.mp hU
          have hUs' : U ⊆ s := Finset.mem_powerset.mp hUs
          simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter]
          refine ⟨⟨?_, ?_⟩, ⟨(Finset.filter_subset _ U).trans hUs', ?_⟩⟩
          · intro hemp
            have hbU : b ∈ U.image f := by rw [hUim]; exact Finset.mem_insert_self b W
            obtain ⟨a, haU, hfa⟩ := Finset.mem_image.mp hbU
            have : a ∈ U.filter (fun a => f a = b) := Finset.mem_filter.mpr ⟨haU, hfa⟩
            rw [hemp] at this; exact Finset.notMem_empty a this
          · intro a ha
            have ⟨haU, hfa⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨hUs' haU, hfa⟩
          · ext y
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨a, ⟨haU, hne⟩, rfl⟩
              have : f a ∈ insert b W := by rw [← hUim]; exact Finset.mem_image_of_mem f haU
              exact (Finset.mem_insert.mp this).resolve_left hne
            · intro hyW
              have hyin : y ∈ U.image f := by rw [hUim]; exact Finset.mem_insert_of_mem hyW
              obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp hyin
              exact ⟨a, ⟨haU, fun heq => hb (heq ▸ hyW)⟩, rfl⟩
        · intro U₁ _ U₂ _ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          have hU1 : U₁ = U₁.filter (fun a => f a = b) ∪ U₁.filter (fun a => f a ≠ b) := by
            ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hU2 : U₂ = U₂.filter (fun a => f a = b) ∪ U₂.filter (fun a => f a ≠ b) := by
            ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [hU1, hU2, h1, h2]
        · rintro ⟨A, B⟩ hp
          rw [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
              Finset.mem_powerset] at hp
          rcases hp with ⟨⟨hAne, hAFb⟩, ⟨hBs, hBim⟩⟩
          have hAs : A ⊆ s := hAFb.trans (Finset.filter_subset _ s)
          refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hAs hBs), ?_⟩, ?_⟩
          · rw [Finset.image_union, hBim]
            have hAim : A.image f = {b} := by
              ext y; simp only [Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨a, haA, rfl⟩; exact (Finset.mem_filter.mp (hAFb haA)).2
              · rintro rfl
                obtain ⟨a, haA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
                exact ⟨a, haA, (Finset.mem_filter.mp (hAFb haA)).2⟩
            rw [hAim, Finset.singleton_union]
          · ext a
            · simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨haA | haB, hfa⟩
                · exact haA
                · exfalso; have : f a ∈ W := by rw [← hBim]; exact Finset.mem_image_of_mem f haB
                  exact hb (hfa ▸ this)
              · intro haA; exact ⟨Or.inl haA, (Finset.mem_filter.mp (hAFb haA)).2⟩
            · simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨haA | haB, hne⟩
                · exfalso; exact hne (Finset.mem_filter.mp (hAFb haA)).2
                · exact haB
              · intro haB
                have : f a ∈ W := by rw [← hBim]; exact Finset.mem_image_of_mem f haB
                exact ⟨Or.inr haB, fun hfa => hb (hfa ▸ this)⟩
        · intro U _
          congr 1
          have hdisj : Disjoint (U.filter (fun a => f a = b)) (U.filter (fun a => f a ≠ b)) := by
            rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
          have hUeq : U.filter (fun a => f a = b) ∪ U.filter (fun a => f a ≠ b) = U := by
            ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hUeq]
      rw [hbij]
      simp_rw [pow_add]
      rw [Finset.sum_product]; dsimp only
      rw [← Finset.sum_mul_sum, sum_powerset_nonempty_neg_one hFb_ne,
          ih hW_sub, Finset.card_insert_of_notMem hb, pow_succ]; ring
  exact hfiber V hVsub

/-- **Whitney–Zaslavsky region formula for central real hyperplane arrangements**:
    for any finite collection `A` of hyperplanes through `0` in a finite-dimensional real
    normed space `V`,
    `(regionCount A : ℤ) = ∑ U ∈ A.powerset, (-1 : ℤ) ^ (U.card + (finrank ℝ V - finrank ℝ ↥(⨅ H ∈ U, H.direction)))`. -/
theorem regionCount_eq_whitney_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Finset (AffineHyperplane ℝ V))
    (hcentral : ∀ H ∈ A, (0 : V) ∈ (H : Set V)) :
    (regionCount A : ℤ) =
      ∑ U ∈ A.powerset,
        (-1 : ℤ) ^ (U.card + (finrank ℝ V - finrank ℝ ↥(⨅ H ∈ U, H.direction))) := by
  classical
  suffices ∀ (m : ℕ) {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (B : Finset (AffineHyperplane ℝ W)), B.card = m → (∀ H ∈ B, (0 : W) ∈ (H : Set W)) →
      (regionCount B : ℤ) =
        ∑ U ∈ B.powerset,
          (-1 : ℤ) ^ (U.card + (finrank ℝ W - finrank ℝ ↥(⨅ H ∈ U, H.direction))) from
    this A.card A rfl hcentral
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ _ _ B hcard hcent
    rcases B.eq_empty_or_nonempty with rfl | ⟨H₀, hH₀⟩
    · have htop : (⨅ H ∈ (∅ : Finset (AffineHyperplane ℝ W)), H.direction) = ⊤ := by simp
      simp only [regionCount_empty, Nat.cast_one, Finset.powerset_empty, Finset.sum_singleton,
        Finset.card_empty, zero_add]
      rw [htop, finrank_top, Nat.sub_self, pow_zero]
    · have h0H₀ : (0 : W) ∈ (H₀ : Set W) := hcent H₀ hH₀
      let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction :=
        { toFun := fun p => ⟨p.1, by
            have := AffineSubspace.vsub_mem_direction p.2 h0H₀
            simpa using this⟩
          invFun := fun v => ⟨v.1, by
            have h := AffineSubspace.vadd_mem_of_mem_direction v.2 h0H₀
            rw [vadd_eq_add, add_zero] at h
            exact h⟩
          left_inv := fun p => Subtype.ext rfl
          right_inv := fun v => Subtype.ext rfl
          linear := LinearEquiv.refl ℝ ↥H₀.direction
          map_vadd' := fun p v => Subtype.ext rfl }
      have hrec := regionCount_eq_add_restrictAlong hH₀ e
      have hcard_erase : (B.erase H₀).card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hH₀
      have hcent_erase : ∀ H ∈ B.erase H₀, (0 : W) ∈ (H : Set W) :=
        fun H hH => hcent H (Finset.mem_of_mem_erase hH)
      let f : ↥(B.erase H₀) → AffineHyperplane ℝ ↥H₀.direction := fun H =>
        (restrictHyperplane (Finset.ne_of_mem_erase H.2)
          ⟨0, h0H₀, hcent H.1 (Finset.mem_of_mem_erase H.2)⟩).map e
      have hf_im : (Finset.univ : Finset ↥(B.erase H₀)).image f = restrictAlong B H₀ e := by
        ext K
        rw [Finset.mem_image, mem_restrictAlong_iff, mem_restrictAffine_iff]
        constructor
        · rintro ⟨H, _, rfl⟩
          refine ⟨H.1, Finset.mem_of_mem_erase H.2, Finset.ne_of_mem_erase H.2,
            ⟨0, h0H₀, hcent H.1 (Finset.mem_of_mem_erase H.2)⟩, ?_⟩
          ext p; dsimp only [f]
          rw [AffineHyperplane.mem_map_iff, AffineHyperplane.mem_map_iff]
          simp
        · rintro ⟨H, hHB, hne, hinter, hKeq⟩
          refine ⟨⟨H, Finset.mem_erase.mpr ⟨hne, hHB⟩⟩, Finset.mem_univ _, ?_⟩
          ext q
          have h1 : q ∈ f ⟨H, Finset.mem_erase.mpr ⟨hne, hHB⟩⟩ ↔
              e.symm q ∈ restrictHyperplane hne hinter := by
            dsimp only [f]; rw [AffineHyperplane.mem_map_iff]
          have h2 : q ∈ K ↔ e.symm q ∈ K.map e.symm := by
            simp [AffineHyperplane.mem_map_iff]
          rw [h1, h2, ← hKeq]
      have hcard_rest : (restrictAlong B H₀ e).card < m := by
        rw [← hcard, ← hf_im]
        calc ((Finset.univ : Finset ↥(B.erase H₀)).image f).card
            ≤ (Finset.univ : Finset ↥(B.erase H₀)).card := Finset.card_image_le
          _ = (B.erase H₀).card := by rw [Finset.card_univ, Fintype.card_coe]
          _ < B.card := Finset.card_erase_lt_of_mem hH₀
      have hcent_rest : ∀ K ∈ restrictAlong B H₀ e, (0 : ↥H₀.direction) ∈ (K : Set ↥H₀.direction) := by
        intro K hK
        rw [mem_restrictAlong_iff, mem_restrictAffine_iff] at hK
        obtain ⟨H, hHB, hne, hinter, hKeq⟩ := hK
        have h0 : (0 : ↥H₀.direction) ∈ K ↔ e.symm 0 ∈ K.map e.symm := by
          simp [AffineHyperplane.mem_map_iff]
        change (0 : ↥H₀.direction) ∈ K
        rw [h0, ← hKeq, mem_restrictHyperplane_iff]
        exact hcent H hHB
      have ih1 := ih (B.erase H₀).card hcard_erase (B.erase H₀) rfl hcent_erase
      have ih2 := ih (restrictAlong B H₀ e).card hcard_rest (restrictAlong B H₀ e) rfl hcent_rest
      have hrecZ : (regionCount B : ℤ) =
          (regionCount (B.erase H₀) : ℤ) + (regionCount (restrictAlong B H₀ e) : ℤ) := by
        exact_mod_cast hrec
      rw [hrecZ, ih1, ih2]
      have hsplit : ∑ U ∈ B.powerset,
          (-1 : ℤ) ^ (U.card + (finrank ℝ W - finrank ℝ ↥(⨅ H ∈ U, H.direction))) =
          (∑ U ∈ (B.erase H₀).powerset,
            (-1 : ℤ) ^ (U.card + (finrank ℝ W - finrank ℝ ↥(⨅ H ∈ U, H.direction)))) +
          (∑ U ∈ (B.erase H₀).powerset,
            (-1 : ℤ) ^ ((insert H₀ U).card +
              (finrank ℝ W - finrank ℝ ↥(⨅ H ∈ insert H₀ U, H.direction)))) := by
        have hB : B = insert H₀ (B.erase H₀) := (Finset.insert_erase hH₀).symm
        conv_lhs => rw [hB, Finset.powerset_insert]
        rw [Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          intro U₁ hU₁ U₂ hU₂ heq
          have h1 : H₀ ∉ U₁ := fun hm => Finset.notMem_erase H₀ B (Finset.mem_powerset.mp hU₁ hm)
          have h2 : H₀ ∉ U₂ := fun hm => Finset.notMem_erase H₀ B (Finset.mem_powerset.mp hU₂ hm)
          have := congrArg (fun S => S.erase H₀) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro U hU1 hU2
          obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU2
          exact Finset.notMem_erase H₀ B (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self H₀ V))
      rw [hsplit]
      congr 1
      have hdimH₀ : finrank ℝ ↥H₀.direction + 1 = finrank ℝ W :=
        H₀.finrank_direction_add_one
      have hf_dir : ∀ H : ↥(B.erase H₀),
          ((f H).direction.map H₀.direction.subtype) = H.1.direction ⊓ H₀.direction := by
        intro H
        have hKmem : f H ∈ restrictAlong B H₀ e := by
          rw [← hf_im]; exact Finset.mem_image_of_mem f (Finset.mem_univ H)
        have h0K : (0 : ↥H₀.direction) ∈ ((f H : AffineHyperplane ℝ ↥H₀.direction) : Set ↥H₀.direction) :=
          hcent_rest (f H) hKmem
        ext w
        simp only [Submodule.mem_map, Submodule.mem_inf]
        constructor
        · rintro ⟨v, hv, rfl⟩
          have hvK : v ∈ (restrictHyperplane (Finset.ne_of_mem_erase H.2)
              ⟨0, h0H₀, hcent H.1 (Finset.mem_of_mem_erase H.2)⟩).map e := by
            have h := AffineSubspace.vadd_mem_of_mem_direction hv h0K
            rw [vadd_eq_add, add_zero] at h
            exact h
          rw [AffineHyperplane.mem_map_iff] at hvK
          have hvK := (mem_restrictHyperplane_iff (Finset.ne_of_mem_erase H.2)
            ⟨0, h0H₀, hcent H.1 (Finset.mem_of_mem_erase H.2)⟩).mp hvK
          have hv' : v.1 ∈ H.1.direction := by
            have h := AffineSubspace.vsub_mem_direction hvK (hcent H.1 (Finset.mem_of_mem_erase H.2))
            rw [vsub_eq_sub, sub_zero] at h
            exact h
          exact ⟨hv', v.2⟩
        · rintro ⟨hwH, hwH₀⟩
          refine ⟨⟨w, hwH₀⟩, ?_, rfl⟩
          have hwK : (⟨w, hwH₀⟩ : ↥H₀.direction) ∈ f H := by
            change (⟨w, hwH₀⟩ : ↥H₀.direction) ∈ (restrictHyperplane (Finset.ne_of_mem_erase H.2)
              ⟨0, h0H₀, hcent H.1 (Finset.mem_of_mem_erase H.2)⟩).map e
            rw [AffineHyperplane.mem_map_iff]
            refine (mem_restrictHyperplane_iff (Finset.ne_of_mem_erase H.2)
              ⟨0, h0H₀, hcent H.1 (Finset.mem_of_mem_erase H.2)⟩).mpr ?_
            have h := AffineSubspace.vadd_mem_of_mem_direction hwH (hcent H.1 (Finset.mem_of_mem_erase H.2))
            rw [vadd_eq_add, add_zero] at h
            exact h
          have := AffineSubspace.vsub_mem_direction hwK h0K
          simpa using this
      -- Reindex `(B.erase H₀).powerset` by `Finset.univ.powerset` on `↥(B.erase H₀)`
      have hsub_bij : ∑ U ∈ (B.erase H₀).powerset,
          (-1 : ℤ) ^ ((insert H₀ U).card + (finrank ℝ W - finrank ℝ ↥(⨅ H ∈ insert H₀ U, H.direction))) =
          ∑ U' ∈ (Finset.univ : Finset ↥(B.erase H₀)).powerset,
            (-1 : ℤ) ^ U'.card *
              (-1 : ℤ) ^ (finrank ℝ ↥H₀.direction - finrank ℝ ↥(⨅ K ∈ U'.image f, K.direction)) := by
        refine Finset.sum_bij (fun U hU => Finset.univ.filter (fun H : ↥(B.erase H₀) => H.1 ∈ U))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
        · intro U₁ hU₁ U₂ hU₂ heq
          ext H
          constructor <;> intro hH
          · have hmem : H ∈ B.erase H₀ := Finset.mem_powerset.mp hU₁ hH
            have : (⟨H, hmem⟩ : ↥(B.erase H₀)) ∈ Finset.univ.filter (fun x : ↥(B.erase H₀) => x.1 ∈ U₂) := by
              rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
            exact (Finset.mem_filter.mp this).2
          · have hmem : H ∈ B.erase H₀ := Finset.mem_powerset.mp hU₂ hH
            have : (⟨H, hmem⟩ : ↥(B.erase H₀)) ∈ Finset.univ.filter (fun x : ↥(B.erase H₀) => x.1 ∈ U₁) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
            exact (Finset.mem_filter.mp this).2
        · intro U' _
          refine ⟨U'.image Subtype.val, Finset.mem_powerset.mpr (fun H hH => by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hH; exact x.2), ?_⟩
          ext x; simp [Finset.mem_filter, Finset.mem_image]
        · intro U hU
          have hUs : U ⊆ B.erase H₀ := Finset.mem_powerset.mp hU
          have hH₀not : H₀ ∉ U := fun hm => Finset.notMem_erase H₀ B (hUs hm)
          set U' : Finset ↥(B.erase H₀) := Finset.univ.filter (fun H : ↥(B.erase H₀) => H.1 ∈ U)
          have hcardU' : U'.card = U.card := by
            refine Finset.card_bij (fun H _ => H.1) ?_ ?_ ?_
            · intro H hH; exact (Finset.mem_filter.mp hH).2
            · intro H₁ _ H₂ _ h; exact Subtype.ext h
            · intro H hH; exact ⟨⟨H, hUs hH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩, rfl⟩
          have hfinrank_eq : finrank ℝ ↥(⨅ H ∈ insert H₀ U, H.direction) =
              finrank ℝ ↥(⨅ K ∈ U'.image f, K.direction) := by
            have hmap : (⨅ K ∈ U'.image f, K.direction).map H₀.direction.subtype =
                (⨅ H ∈ insert H₀ U, H.direction) := by
              ext w
              simp only [Submodule.mem_map, Submodule.mem_iInf, Finset.mem_image, Finset.mem_insert]
              constructor
              · rintro ⟨v, hv, rfl⟩ H (rfl | hHU)
                · exact v.2
                · have hmemU' : (⟨H, hUs hHU⟩ : ↥(B.erase H₀)) ∈ U' :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHU⟩
                  have hvK : v ∈ (f ⟨H, hUs hHU⟩).direction :=
                    hv (f ⟨H, hUs hHU⟩) ⟨⟨H, hUs hHU⟩, hmemU', rfl⟩
                  have : v.1 ∈ (f ⟨H, hUs hHU⟩).direction.map H₀.direction.subtype :=
                    ⟨v, hvK, rfl⟩
                  rw [hf_dir] at this
                  exact this.1
              · intro hw
                have hwH₀ : w ∈ H₀.direction := hw H₀ (Or.inl rfl)
                refine ⟨⟨w, hwH₀⟩, ?_, rfl⟩
                rintro K ⟨H, hHU', rfl⟩
                have hHU : H.1 ∈ U := (Finset.mem_filter.mp hHU').2
                have hwH : w ∈ H.1.direction := hw H.1 (Or.inr hHU)
                have hmem : w ∈ (f H).direction.map H₀.direction.subtype := by
                  rw [hf_dir H]; exact ⟨hwH, hwH₀⟩
                obtain ⟨v, hv, hvw⟩ := hmem
                have : v = ⟨w, hwH₀⟩ := Subtype.ext hvw
                rwa [← this]
            rw [← hmap]
            exact (Submodule.equivMapOfInjective H₀.direction.subtype H₀.direction.subtype_injective _).finrank_eq.symm
          have hleH₀ : finrank ℝ ↥(⨅ K ∈ U'.image f, K.direction) ≤ finrank ℝ ↥H₀.direction :=
            Submodule.finrank_le _
          rw [Finset.card_insert_of_notMem hH₀not, hfinrank_eq, ← hdimH₀, ← hcardU']
          have hexp : (U'.card + 1) + (finrank ℝ ↥H₀.direction + 1 - finrank ℝ ↥(⨅ K ∈ U'.image f, K.direction)) =
              (U'.card + (finrank ℝ ↥H₀.direction - finrank ℝ ↥(⨅ K ∈ U'.image f, K.direction))) + 2 := by
            omega
          rw [hexp, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one, pow_add]
      rw [hsub_bij, sum_powerset_neg_one_image (Finset.univ : Finset ↥(B.erase H₀)) f
        (fun V => (-1 : ℤ) ^ (finrank ℝ ↥H₀.direction - finrank ℝ ↥(⨅ K ∈ V, K.direction))), hf_im]
      apply Finset.sum_congr rfl
      intro V _
      rw [pow_add]

/-! ## Section 2: Binary Reed–Muller Codes and Duality -/

/-- Indicator monomial on the Boolean cube over `ZMod 2`:
    `rmMonomial S x = 1` if `∀ i ∈ S, x i = true`, else `0`. -/
def rmMonomial {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ZMod 2 :=
  if ∀ i ∈ S, x i = true then 1 else 0

/-- Binary Reed–Muller code `RM(n, k) ≤ (Cube n → ZMod 2)`:
    the `ZMod 2`-span of all indicator monomials of degree `≤ k`. -/
def rmCode (n k : ℕ) : Submodule (ZMod 2) (Cube n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun S : SubsetsLe n k => rmMonomial S.1))

lemma rmMonomial_linearIndependent (n k : ℕ) :
    LinearIndependent (ZMod 2) (fun S : SubsetsLe n k => rmMonomial S.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Strong induction on `|S|`: evaluate `∑ c_T rmMonomial T` at `indCube S`
  suffices ∀ (m : ℕ) (S : SubsetsLe n k), S.1.card = m → c S = 0 from
    fun S => this S.1.card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hcard
    have hev := congrFun hc (indCube S.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    have hterm : ∀ T : SubsetsLe n k, T ≠ S → c T * rmMonomial T.1 (indCube S.1) = 0 := by
      intro T hTS
      by_cases hsub : T.1 ⊆ S.1
      · have hlt : T.1.card < S.1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hTS (Subtype.ext h)⟩)
        rw [ih T.1.card (hcard ▸ hlt) T rfl, zero_mul]
      · have hzero : rmMonomial T.1 (indCube S.1) = 0 := by
          unfold rmMonomial
          refine ite_eq_right_iff.mpr (fun hall => ?_)
          exfalso
          apply hsub
          intro i hi
          have := hall i hi
          simpa [indCube] using this
        rw [hzero, mul_zero]
    rw [Finset.sum_eq_single S (fun T _ hne => hterm T hne) (fun h => absurd (Finset.mem_univ S) h)] at hev
    have hself : rmMonomial S.1 (indCube S.1) = 1 := by
      unfold rmMonomial; refine ite_eq_left_iff.mpr (fun h => absurd (fun i hi => by simp [indCube, hi]) h)
    rw [hself, mul_one] at hev
    exact hev

/-- Exact dimension of `RM(n, k)`: `finrank (ZMod 2) (rmCode n k) = m_nd n k`. -/
theorem rmCode_finrank (n k : ℕ) :
    finrank (ZMod 2) (rmCode n k) = m_nd n k := by
  unfold rmCode
  rw [finrank_span_eq_card (rmMonomial_linearIndependent n k)]
  exact card_subsetsLe n k

/-- Standard Euclidean dot-product orthogonal complement of a binary linear code `C`. -/
def binDual {n : ℕ} (C : Submodule (ZMod 2) (Cube n → ZMod 2)) :
    Submodule (ZMod 2) (Cube n → ZMod 2) where
  carrier := {w | ∀ v ∈ C, ∑ x : Cube n, v x * w x = 0}
  add_mem' ha hb v hv := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha v hv, hb v hv, add_zero]
  zero_mem' v _ := by simp
  smul_mem' c w hw v hv := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ x : Cube n, v x * (c * w x) = c * ∑ x : Cube n, v x * w x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = 0 := by rw [hw v hv, mul_zero]

lemma finrank_binDual_add {n : ℕ} (C : Submodule (ZMod 2) (Cube n → ZMod 2)) :
    finrank (ZMod 2) C + finrank (ZMod 2) (binDual C) = 2 ^ n := by
  let L : (Cube n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) C :=
    { toFun := fun w =>
        { toFun := fun v => ∑ x : Cube n, v.1 x * w x
          map_add' := fun v₁ v₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring }
      map_add' := fun w₁ w₂ => by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring }
  have hker : LinearMap.ker L = binDual C := by
    ext w
    simp only [LinearMap.mem_ker, binDual, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h v hv
      have := LinearMap.congr_fun h ⟨v, hv⟩
      simpa [L] using this
    · intro h
      ext ⟨v, hv⟩
      simpa [L] using h v hv
  have hsurj : Function.Surjective L := by
    -- Every linear functional on `C` extends to `Cube n → ZMod 2`, hence is a dot product
    intro φ
    obtain ⟨L_C, hLC⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
    let ψ : (Cube n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp L_C
    have hψ : ψ.comp C.subtype = φ := by
      rw [LinearMap.comp_assoc, hLC, LinearMap.comp_id]
    refine ⟨fun x => ψ (Pi.single x 1), ?_⟩
    ext ⟨v, hv⟩
    have hv_eq : v = ∑ x : Cube n, v x • Pi.single x (1 : ZMod 2) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : φ ⟨v, hv⟩ = ψ v := by
      have := LinearMap.congr_fun hψ ⟨v, hv⟩
      simpa using this.symm
    rw [h1]
    conv_rhs => rw [hv_eq]
    rw [map_sum]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
      Module.finrank_pi, Fintype.card_pi, Fintype.card_bool] at hrn
  simpa using hrn

/-- **Reed–Muller duality**: for `d < n`, `binDual (rmCode n d) = rmCode n (n - d - 1)`. -/
theorem binDual_rmCode {n d : ℕ} (hd : d < n) :
    binDual (rmCode n d) = rmCode n (n - d - 1) := by
  classical
  have hle : rmCode n (n - d - 1) ≤ binDual (rmCode n d) := by
    unfold rmCode
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    show ∀ v ∈ Submodule.span (ZMod 2) (Set.range (fun S : SubsetsLe n d => rmMonomial S.1)),
      ∑ x : Cube n, v x * rmMonomial T.1 x = 0
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨S, rfl⟩
      have hcard : (S.1 ∪ T.1).card < n := by
        calc (S.1 ∪ T.1).card ≤ S.1.card + T.1.card := Finset.card_union_le S.1 T.1
          _ ≤ d + (n - d - 1) := add_le_add S.2 T.2
          _ < n := by omega
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ S.1 ∪ T.1 := by
        by_contra hall
        push Not at hall
        have : (S.1 ∪ T.1) = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hcard
        exact lt_irrefl n hcard
      have hiS : i₀ ∉ S.1 := fun h => hi₀ (Finset.mem_union_left _ h)
      have hiT : i₀ ∉ T.1 := fun h => hi₀ (Finset.mem_union_right _ h)
      -- Pairing `x` with `flipCoord i₀ x` cancels every term in `ZMod 2`
      have hpair : ∀ x : Cube n,
          rmMonomial S.1 (flipCoord i₀ x) * rmMonomial T.1 (flipCoord i₀ x) =
            rmMonomial S.1 x * rmMonomial T.1 x := by
        intro x
        have hS : rmMonomial S.1 (flipCoord i₀ x) = rmMonomial S.1 x := by
          unfold rmMonomial
          congr 1; apply propext; constructor <;> intro h i hi
          · have hne : i ≠ i₀ := fun heq => hiS (heq ▸ hi)
            simpa [flipCoord, hne] using h i hi
          · have hne : i ≠ i₀ := fun heq => hiS (heq ▸ hi)
            simpa [flipCoord, hne] using h i hi
        have hT : rmMonomial T.1 (flipCoord i₀ x) = rmMonomial T.1 x := by
          unfold rmMonomial
          congr 1; apply propext; constructor <;> intro h i hi
          · have hne : i ≠ i₀ := fun heq => hiT (heq ▸ hi)
            simpa [flipCoord, hne] using h i hi
          · have hne : i ≠ i₀ := fun heq => hiT (heq ▸ hi)
            simpa [flipCoord, hne] using h i hi
        rw [hS, hT]
      have hsplit : ∑ x : Cube n, rmMonomial S.1 x * rmMonomial T.1 x =
          (∑ x ∈ Finset.univ.filter (fun x : Cube n => x i₀ = true), rmMonomial S.1 x * rmMonomial T.1 x) +
          (∑ x ∈ Finset.univ.filter (fun x : Cube n => x i₀ = false), rmMonomial S.1 x * rmMonomial T.1 x) := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp
        · rw [Finset.disjoint_filter]; intro _ _ h1 h2; rw [h1] at h2; cases h2
      have hhalf : ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i₀ = false), rmMonomial S.1 x * rmMonomial T.1 x =
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i₀ = true), rmMonomial S.1 x * rmMonomial T.1 x := by
        refine Finset.sum_bij (fun x _ => flipCoord i₀ x) ?_ ?_ ?_ ?_
        · intro x hx
          have hxf : x i₀ = false := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoord, hxf]⟩
        · intro x₁ _ x₂ _ h
          exact (flipCoord_involutive i₀).injective h
        · intro y hy
          have hyt : y i₀ = true := (Finset.mem_filter.mp hy).2
          exact ⟨flipCoord i₀ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoord, hyt]⟩,
            flipCoord_involutive i₀ y⟩
        · intro x _; exact (hpair x).symm
      rw [hsplit, hhalf]
      exact CharTwo.add_self_eq_zero _
    · simp
    · intro u w _ _ hu hw
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hw, add_zero]
    · intro c u _ hu
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ x : Cube n, c * u x * rmMonomial T.1 x = c * ∑ x : Cube n, u x * rmMonomial T.1 x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        _ = 0 := by rw [hu, mul_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdual_dim := finrank_binDual_add (rmCode n d)
  rw [rmCode_finrank n d] at hdual_dim
  rw [rmCode_finrank n (n - d - 1)]
  -- Show `m_nd n d + m_nd n (n - d - 1) = 2 ^ n`
  have hsum_m : m_nd n d + m_nd n (n - d - 1) = 2 ^ n := by
    unfold m_nd
    have hrev : ∑ j ∈ Finset.range (n - d), Nat.choose n j =
        ∑ j ∈ Finset.Ico (d + 1) (n + 1), Nat.choose n j := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; have := Finset.mem_range.mp hj; rw [Finset.mem_Ico]; omega
      · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; have := Finset.mem_range.mp hj; exact (Nat.choose_symm (by omega)).symm
    have hsub1 : n - d - 1 + 1 = n - d := by omega
    rw [hsub1, hrev, Finset.sum_range_add_sum_Ico _ (by omega : d + 1 ≤ n + 1),
        Nat.sum_range_choose]
  omega

/-! ## Section 3: Erasure Subcodes, Block Erasure Probability, and Anthony's Lemma 2 -/

/-- Subcode `C_U = {w ∈ C : supp w ⊆ U}` of codewords supported inside erased set `U`. -/
def erasureSubcode {n : ℕ} (C : Submodule (ZMod 2) (Cube n → ZMod 2)) (U : Finset (Cube n)) :
    Submodule (ZMod 2) (Cube n → ZMod 2) where
  carrier := {w | w ∈ C ∧ ∀ x : Cube n, w x ≠ 0 → x ∈ U}
  add_mem' {a b} ha hb := ⟨C.add_mem ha.1 hb.1, fun x hx => by
    by_contra hxU
    have h1 : a x = 0 := not_not.mp (fun h => hxU (ha.2 x h))
    have h2 : b x = 0 := not_not.mp (fun h => hxU (hb.2 x h))
    exact hx (by simp [Pi.add_apply, h1, h2])⟩
  zero_mem' := ⟨C.zero_mem, fun _ h => absurd rfl h⟩
  smul_mem' c w hw := ⟨C.smul_mem c hw.1, fun x hx => hw.2 x (fun h0 => hx (by simp [h0]))⟩

/-- Probability of drawing erased set `U ⊆ Cube n` under i.i.d. erasure probability `p`. -/
noncomputable def erasureProb {n : ℕ} (p : ℝ) (U : Finset (Cube n)) : ℝ :=
  p ^ U.card * (1 - p) ^ (2 ^ n - U.card)

/-- Block erasure recovery failure probability `B_C(p) = Pr(C_{U_p} ≠ {0})`. -/
noncomputable def blockErasureFailProb {n : ℕ} (C : Submodule (ZMod 2) (Cube n → ZMod 2)) (p : ℝ) : ℝ :=
  by classical
  exact ∑ U : Finset (Cube n), if ∃ w ∈ erasureSubcode C U, w ≠ 0 then erasureProb p U else 0

/-- Evaluation linear functional on degree-`≤ d` indicator coefficients at `x : Cube n`. -/
def evalFunctional (n d : ℕ) (x : Cube n) : Module.Dual ℝ (SubsetsLe n d → ℝ) where
  toFun a := ∑ S : SubsetsLe n d, if ∀ i ∈ S.1, x i = true then a S else 0
  map_add' a b := by
    simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring

lemma evalFunctional_ne_zero (n d : ℕ) (x : Cube n) : evalFunctional n d x ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun h0 (Pi.single ⟨∅, Nat.zero_le d⟩ (1 : ℝ))
  simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h1
  have hsum : (∑ S : SubsetsLe n d,
      if ∀ i ∈ S.1, x i = true then Pi.single (⟨∅, Nat.zero_le d⟩ : SubsetsLe n d) (1 : ℝ) S else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨∅, Nat.zero_le d⟩ : SubsetsLe n d)]
    · simp
    · intro S _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

/-- Central hyperplane `H_x = {a : evalFunctional n d x a = 0}`. -/
noncomputable def evalHyperplane (n d : ℕ) (x : Cube n) : AffineHyperplane ℝ (SubsetsLe n d → ℝ) :=
  AffineHyperplane.mkOfDual (evalFunctional_ne_zero n d x) 0

lemma evalHyperplane_injective {n d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (evalHyperplane n d) := by
  intro x y hxy
  have hdir : (evalHyperplane n d x).direction = (evalHyperplane n d y).direction :=
    congrArg (fun H => H.direction) hxy
  have hker : LinearMap.ker (evalFunctional n d x) = LinearMap.ker (evalFunctional n d y) := by
    simpa [evalHyperplane, AffineHyperplane.direction_mkOfDual] using hdir
  -- Since both functionals evaluate to `1` on `δ_∅`, identical kernels imply identical functionals
  have hfeq : evalFunctional n d x = evalFunctional n d y := by
    apply LinearMap.ext; intro a
    let e0 : SubsetsLe n d := ⟨∅, Nat.zero_le d⟩
    have hx0 : evalFunctional n d x (Pi.single e0 1) = 1 := by
      simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single e0]
      · simp [e0]
      · intro S _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy0 : evalFunctional n d y (Pi.single e0 1) = 1 := by
      simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single e0]
      · simp [e0]
      · intro S _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem : a - (evalFunctional n d x a) • Pi.single e0 1 ∈ LinearMap.ker (evalFunctional n d x) := by
      simp [LinearMap.mem_ker, hx0]
    rw [hker, LinearMap.mem_ker] at hmem
    simp only [map_sub, map_smul, smul_eq_mul, hy0, mul_one, sub_eq_zero] at hmem
    exact hmem.symm
  funext i
  let ei : SubsetsLe n d := ⟨{i}, by simpa using hd⟩
  have hev := LinearMap.congr_fun hfeq (Pi.single ei 1)
  have hval : ∀ z : Cube n, evalFunctional n d z (Pi.single ei 1) = if z i = true then 1 else 0 := by
    intro z
    simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ei]
    · simp [ei]
    · intro S _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval x, hval y] at hev
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- Indicator-basis characterization of `HasFourierDegLe d`:
    `HasFourierDegLe d p ↔ ∃ a : SubsetsLe n d → ℝ, ∀ x, p x = evalFunctional n d x a`. -/
lemma hasFourierDegLe_iff_exists_evalFunctional {n d : ℕ} (p : Cube n → ℝ) :
    HasFourierDegLe d p ↔ ∃ a : SubsetsLe n d → ℝ, ∀ x : Cube n, p x = evalFunctional n d x a := by
  classical
  constructor
  · intro hp
    -- Expand `p x = ∑_{|S| ≤ d} p̂(S) chi S x` using `chi_eq_sum_indicator`
    refine ⟨fun T => ∑ S : SubsetsLe n d,
        if T.1 ⊆ S.1 then fourierCoeff p S.1 * (-1 : ℝ) ^ (S.1.card - T.1.card) * (2 : ℝ) ^ T.1.card
        else 0, fun x => ?_⟩
    have hinv : p x = ∑ S : SubsetsLe n d, fourierCoeff p S.1 * chi S.1 x := by
      rw [← fourier_inversion p x]
      have h1 : (∑ S : Finset (Fin n), fourierCoeff p S * chi S x) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d), fourierCoeff p S * chi S x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : S.card ≤ d
        · simp [hS]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hS), hp S (by omega), zero_mul]
      rw [h1]
      symm
      refine Finset.sum_bij (fun S _ => S.1) (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hinv]
    simp_rw [chi_eq_sum_indicator, Finset.mul_sum]
    simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ S : SubsetsLe n d, ∑ T ∈ S.1.powerset,
          fourierCoeff p S.1 * ((-1 : ℝ) ^ (S.1.card - T.card) * (2 : ℝ) ^ T.card *
            (if ∀ i ∈ T, x i = true then (1 : ℝ) else 0))
        = ∑ S : SubsetsLe n d, ∑ T : SubsetsLe n d,
            if T.1 ⊆ S.1 then
              if ∀ i ∈ T.1, x i = true then
                fourierCoeff p S.1 * (-1 : ℝ) ^ (S.1.card - T.1.card) * (2 : ℝ) ^ T.1.card
              else 0
            else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun T hT => ⟨T, (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans S.2⟩)
            ?_ ?_ ?_ ?_
          · intro T hT; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hT⟩
          · intro T₁ _ T₂ _ h; exact congrArg Subtype.val h
          · intro T hT; exact ⟨T.1, Finset.mem_powerset.mpr (Finset.mem_filter.mp hT).2, Subtype.ext rfl⟩
          · intro T _; split_ifs <;> ring
      _ = ∑ T : SubsetsLe n d, ∑ S : SubsetsLe n d,
            if T.1 ⊆ S.1 then
              if ∀ i ∈ T.1, x i = true then
                fourierCoeff p S.1 * (-1 : ℝ) ^ (S.1.card - T.1.card) * (2 : ℝ) ^ T.1.card
              else 0
            else 0 := Finset.sum_comm
      _ = ∑ T : SubsetsLe n d,
            if ∀ i ∈ T.1, x i = true then
              ∑ S : SubsetsLe n d, if T.1 ⊆ S.1 then
                fourierCoeff p S.1 * (-1 : ℝ) ^ (S.1.card - T.1.card) * (2 : ℝ) ^ T.1.card else 0
            else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          split_ifs with hx
          · apply Finset.sum_congr rfl; intro S _; split_ifs <;> rfl
          · exact Finset.sum_eq_zero (fun S _ => by split_ifs <;> rfl)
  · rintro ⟨a, ha⟩ S hS
    -- Show `fourierCoeff (fun x => evalFunctional n d x a) S = 0` when `d < S.card`
    have hp_eq : p = fun x => evalFunctional n d x a := funext ha
    rw [hp_eq]
    unfold fourierCoeff
    simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    rw [Finset.sum_comm]
    suffices ∀ T : SubsetsLe n d,
        ∑ x : Cube n, (if ∀ i ∈ T.1, x i = true then a T else 0) * chi S x = 0 by
      rw [Finset.sum_eq_zero (fun T _ => this T), mul_zero]
    intro T
    have hnot : ¬ S ⊆ T.1 := fun hsub => by
      have := Finset.card_le_card hsub; have := T.2; omega
    obtain ⟨i₀, hi₀S, hi₀T⟩ := Finset.not_subset.mp hnot
    have hbij : ∑ x : Cube n, (if ∀ i ∈ T.1, x i = true then a T else 0) * chi S x =
        ∑ x : Cube n, (if ∀ i ∈ T.1, flipCoord i₀ x i = true then a T else 0) * chi S (flipCoord i₀ x) :=
      (Fintype.sum_equiv (Equiv.ofBijective _ (flipCoord_involutive i₀).bijective) _ _ (fun _ => rfl)).symm
    have hneg : ∑ x : Cube n, (if ∀ i ∈ T.1, flipCoord i₀ x i = true then a T else 0) * chi S (flipCoord i₀ x) =
        -(∑ x : Cube n, (if ∀ i ∈ T.1, x i = true then a T else 0) * chi S x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hchi : chi S (flipCoord i₀ x) = -chi S x := by
        have hZ := chiZ_flipCoord hi₀S x
        have := congrArg (fun z : ℤ => (z : ℝ)) hZ
        simpa [chi, chiZ] using this
      have hind : (∀ i ∈ T.1, flipCoord i₀ x i = true) ↔ (∀ i ∈ T.1, x i = true) := by
        constructor <;> intro h i hi
        · have hne : i ≠ i₀ := fun heq => hi₀T (heq ▸ hi)
          simpa [flipCoord, hne] using h i hi
        · have hne : i ≠ i₀ := fun heq => hi₀T (heq ▸ hi)
          simpa [flipCoord, hne] using h i hi
      simp only [hchi, hind]; split_ifs <;> ring
    linarith

/-- Integer linear dependence implies `ZMod 2` linear dependence:
    if a finite family of `{0, 1}`-valued vectors over `ℝ` is linearly dependent over `ℝ`,
    then the corresponding family over `ZMod 2` is linearly dependent over `ZMod 2`. -/
private lemma linDep_zmod2_of_linDep_real {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : ι → κ → Bool)
    (hdep : ¬ LinearIndependent ℝ (fun i : ι => fun j : κ => if M i j then (1 : ℝ) else 0)) :
    ¬ LinearIndependent (ZMod 2) (fun i : ι => fun j : κ => if M i j then (1 : ZMod 2) else 0) := by
  -- Contrapositive: if linearly independent over `ZMod 2`, then linearly independent over `ℝ`.
  -- Actually even simpler: linear dependence over `ℝ` of a rational matrix implies a nonzero
  -- rational kernel vector (via `Matrix.rank` / `LinearIndependent` over `ℚ`), clear denominators
  -- to get a primitive integer kernel vector, then reduce mod 2!
  intro hind2
  apply hdep
  -- Wait: use `Fintype.linearIndependent_iff` on `ℚ` vs `ℝ` via `Matrix.mulVec`!
  -- If `f : ι → κ → ℚ` is linearly independent over `ℚ`, its columns are linearly independent
  -- over `ℝ` because the `ℚ`-linear map `(ι → ℚ) →ₗ[ℚ] (κ → ℚ)` is injective iff its base
  -- change to `ℝ` is injective (by `finrank` / `Matrix.rank`, or equivalently a left inverse
  -- exists over `ℚ` and lifts to `ℝ`!).
  have hindQ : LinearIndependent ℚ (fun i : ι => fun j : κ => if M i j then (1 : ℚ) else 0) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    -- Clear denominators of `c : ι → ℚ` to get a nonzero integer vector `z : ι → ℤ`
    let D : ℕ := ∏ i : ι, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (c i).pos)
    let z0 : ι → ℤ := fun i => (c i).num * ((D / (c i).den : ℕ) : ℤ)
    have hz0_cast : ∀ i : ι, (z0 i : ℚ) = (D : ℚ) * c i := by
      intro i
      dsimp [z0]
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast (c i).pos.ne'
      have hdiv : (((D / (c i).den : ℕ) : ℤ) : ℚ) = (D : ℚ) / ((c i).den : ℚ) := by
        rw [Int.cast_natCast, Nat.cast_div hdvd hden_ne]
      rw [Int.cast_mul]
      change ((c i).num : ℚ) * (((D / (c i).den : ℕ) : ℤ) : ℚ) = (D : ℚ) * c i
      rw [hdiv]
      have hrat := Rat.num_div_den (c i)
      calc ((c i).num : ℚ) * ((D : ℚ) / ((c i).den : ℚ))
          = (D : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by ring
        _ = (D : ℚ) * c i := by rw [hrat]
    have hz0_sum : ∀ j : κ, ∑ i : ι, z0 i * (if M i j then (1 : ℤ) else 0) = 0 := by
      intro j
      have hq : ((∑ i : ι, z0 i * (if M i j then (1 : ℤ) else 0) : ℤ) : ℚ) = 0 := by
        push_cast
        have hj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        calc ∑ i : ι, (z0 i : ℚ) * (if M i j then (1 : ℚ) else 0)
            = ∑ i : ι, ((D : ℚ) * c i) * (if M i j then (1 : ℚ) else 0) := by
              apply Finset.sum_congr rfl; intro i _; rw [hz0_cast i]
          _ = (D : ℚ) * ∑ i : ι, c i * (if M i j then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ = 0 := by rw [hj, mul_zero]
      exact_mod_cast hq
    have hz0_ne : ∃ i : ι, z0 i ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, fun h0 => hi ?_⟩
      have h := hz0_cast i
      rw [h0, Int.cast_zero] at h
      have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      exact (mul_eq_zero.mp h.symm).resolve_left hD_ne
    -- Factor out the highest power of 2 dividing all `z0 i` by strong induction on `∑ |z i|`
    have hex_odd : ∃ z : ι → ℤ, (∀ j : κ, ∑ i : ι, z i * (if M i j then (1 : ℤ) else 0) = 0) ∧
        ∃ i : ι, ¬ (2 : ℤ) ∣ z i := by
      suffices ∀ (S : ℕ) (z : ι → ℤ), (∑ i : ι, (z i).natAbs) = S →
          (∃ i : ι, z i ≠ 0) →
          (∀ j : κ, ∑ i : ι, z i * (if M i j then (1 : ℤ) else 0) = 0) →
          ∃ z' : ι → ℤ, (∀ j : κ, ∑ i : ι, z' i * (if M i j then (1 : ℤ) else 0) = 0) ∧
            ∃ i : ι, ¬ (2 : ℤ) ∣ z' i from
        this (∑ i : ι, (z0 i).natAbs) z0 rfl hz0_ne hz0_sum
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ih =>
        intro z hS hzne hzsum
        by_cases hodd : ∃ i : ι, ¬ (2 : ℤ) ∣ z i
        · exact ⟨z, hzsum, hodd⟩
        · push Not at hodd
          let z' : ι → ℤ := fun i => z i / 2
          have hz_eq : ∀ i : ι, z i = 2 * z' i := fun i => (Int.mul_ediv_cancel' (hodd i)).symm
          have hz'ne : ∃ i : ι, z' i ≠ 0 := by
            obtain ⟨i, hi⟩ := hzne
            exact ⟨i, fun h0 => hi (by rw [hz_eq i, h0, mul_zero])⟩
          have hz'sum : ∀ j : κ, ∑ i : ι, z' i * (if M i j then (1 : ℤ) else 0) = 0 := by
            intro j
            have h := hzsum j
            have h2 : 2 * ∑ i : ι, z' i * (if M i j then (1 : ℤ) else 0) = 0 := by
              calc 2 * ∑ i : ι, z' i * (if M i j then (1 : ℤ) else 0)
                  = ∑ i : ι, z i * (if M i j then (1 : ℤ) else 0) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [hz_eq i]; ring
                _ = 0 := h
            omega
          have hS_lt : (∑ i : ι, (z' i).natAbs) < S := by
            rw [← hS]
            have h2S : 2 * (∑ i : ι, (z' i).natAbs) = ∑ i : ι, (z i).natAbs := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _; rw [hz_eq i, Int.natAbs_mul]; change 2 * (z' i).natAbs = (2 : ℤ).natAbs * (z' i).natAbs; rfl
            have hpos : 0 < ∑ i : ι, (z' i).natAbs := by
              obtain ⟨i, hi⟩ := hz'ne
              exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
                ⟨i, Finset.mem_univ i, Int.natAbs_pos.mpr hi⟩
            omega
          exact ih _ hS_lt z' rfl hz'ne hz'sum
    obtain ⟨z, hzsum, i₀, hi₀⟩ := hex_odd
    have hmod2 : ∑ i : ι, (z i : ZMod 2) • (fun j : κ => if M i j then (1 : ZMod 2) else 0) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcast := congrArg (fun t : ℤ => (t : ZMod 2)) (hzsum j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hcast
      calc ∑ i : ι, (z i : ZMod 2) * (if M i j = true then (1 : ZMod 2) else 0)
          = ∑ i : ι, (z i : ZMod 2) * ((if M i j = true then (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
            apply Finset.sum_congr rfl; intro i _; cases hM : M i j <;> simp
        _ = 0 := hcast
    have hzero := (Fintype.linearIndependent_iff.mp hind2) (fun i => (z i : ZMod 2)) hmod2 i₀
    exact hi₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (z i₀) 2).mp hzero)
  -- Lift `LinearIndependent ℚ` to `LinearIndependent ℝ` via a `ℚ`-linear left inverse
  let T_Q : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) :=
    { toFun := fun c j => ∑ i : ι, c i * (if M i j then (1 : ℚ) else 0)
      map_add' := fun a b => by ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  have hT_Q_inj : Function.Injective T_Q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    ext i
    apply (Fintype.linearIndependent_iff.mp hindQ) c _ i
    ext j
    have h1 := congrFun (LinearMap.mem_ker.mp hc) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h1
  obtain ⟨L_Q, hLQ⟩ := T_Q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT_Q_inj)
  -- Write `L_Q` as a matrix `B : ι → κ → ℚ` satisfying `∑ j, B i j * M i' j = δ_{i, i'}`
  let B : ι → κ → ℚ := fun i j => L_Q (Pi.single j 1) i
  have hBI : ∀ i i' : ι, ∑ j : κ, B i j * (if M i' j then (1 : ℚ) else 0) = if i = i' then 1 else 0 := by
    intro i i'
    have h1 := congrFun (LinearMap.congr_fun hLQ (Pi.single i' 1)) i
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hT : T_Q (Pi.single i' 1) = ∑ j : κ, (if M i' j then (1 : ℚ) else 0) • Pi.single j (1 : ℚ) := by
      ext j
      simp only [T_Q, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i']
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hT, map_sum] at h1
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
    calc ∑ j : κ, B i j * (if M i' j then (1 : ℚ) else 0)
        = ∑ j : κ, (if M i' j then (1 : ℚ) else 0) * L_Q (Pi.single j 1) i := by
          apply Finset.sum_congr rfl; intro j _; dsimp [B]; ring
      _ = (Pi.single i' (1 : ℚ) : ι → ℚ) i := h1
      _ = if i = i' then 1 else 0 := by rw [Pi.single_apply]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero : ∑ j : κ, (B i j : ℝ) * (∑ i' : ι, c i' * (if M i' j then (1 : ℝ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [hj, mul_zero]
  have hswap : ∑ j : κ, (B i j : ℝ) * (∑ i' : ι, c i' * (if M i' j then (1 : ℝ) else 0)) = c i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i' : ι, ∑ j : κ, (B i j : ℝ) * (c i' * (if M i' j then (1 : ℝ) else 0))
        = ∑ i' : ι, c i' * (∑ j : κ, (B i j : ℝ) * (if M i' j then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl; intro i' _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ i' : ι, c i' * (if i = i' then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro i' _
          congr 1
          have hcast := congrArg (fun q : ℚ => (q : ℝ)) (hBI i i')
          push_cast at hcast
          convert hcast using 1
          · apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
          · split_ifs <;> simp
      _ = c i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  linarith

/-- **Anthony's Lemma 2 (arXiv:2610.15057v2)**:
    For every `1 ≤ d < n` and a uniformly random Boolean function `f` on `n` variables,
    `Pr(td(f) > d) ≤ 2 · B_{RM(n, n - d - 1)}(1 / 2)`. -/
theorem prob_threshDeg_gt_le_two_mul_blockErasureFailProb {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    uniformBoolProb n (fun f => d < threshDeg f) ≤
      2 * blockErasureFailProb (rmCode n (n - d - 1)) (1 / 2) := by
  classical
  let A : Finset (AffineHyperplane ℝ (SubsetsLe n d → ℝ)) :=
    Finset.univ.image (evalHyperplane n d)
  have hcentral : ∀ H ∈ A, (0 : SubsetsLe n d → ℝ) ∈ (H : Set (SubsetsLe n d → ℝ)) := by
    intro H hH
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hH
    exact SetLike.mem_coe.mpr ((AffineHyperplane.mem_mkOfDual_iff (f := evalFunctional n d x)
      (hf := evalFunctional_ne_zero n d x) (c := 0)).mpr (map_zero _))
  -- Step 1: `|{f : BoolFun n | threshDeg f ≤ d}| = regionCount A`
  have hcard_td : (Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)).card = regionCount A := by
    -- Bijection between `{f : BoolFun n // threshDeg f ≤ d}` and `{σ : ↥A → Bool // (openSignChamber A σ).Nonempty}`
    -- For each `x : Cube n`, `(evalHyperplane n d x).toDualPair.1 = u_x • evalFunctional n d x`
    -- for a nonzero scalar `u_x : ℝ`.
    have hunit : ∀ x : Cube n, ∃ u : ℝ, u ≠ 0 ∧
        (evalHyperplane n d x).toDualPair.1 = u • evalFunctional n d x ∧
        (evalHyperplane n d x).toDualPair.2 = 0 := by
      intro x
      set H := evalHyperplane n d x
      have h0H : (0 : SubsetsLe n d → ℝ) ∈ (H : Set (SubsetsLe n d → ℝ)) := by
        exact SetLike.mem_coe.mpr ((AffineHyperplane.mem_mkOfDual_iff (f := evalFunctional n d x)
          (hf := evalFunctional_ne_zero n d x) (c := 0)).mpr (map_zero _))
      have hc0 : H.toDualPair.2 = 0 := by
        have h0H' : (0 : SubsetsLe n d → ℝ) ∈ AffineHyperplane.mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2 := by
          rwa [AffineHyperplane.mkOfDual_toDualPair]
        have := (AffineHyperplane.mem_mkOfDual_iff (f := H.toDualPair.1)
          (hf := H.toDualPair_fst_ne_zero) (c := H.toDualPair.2)).mp h0H'
        simpa using this.symm
      have hker : LinearMap.ker H.toDualPair.1 = LinearMap.ker (evalFunctional n d x) := by
        have h1 : H.direction = LinearMap.ker H.toDualPair.1 := by
          conv_lhs => rw [← H.mkOfDual_toDualPair]
          exact AffineHyperplane.direction_mkOfDual _ _
        have h2 : H.direction = LinearMap.ker (evalFunctional n d x) :=
          AffineHyperplane.direction_mkOfDual _ _
        rw [← h1, h2]
      let e0 : SubsetsLe n d := ⟨∅, Nat.zero_le d⟩
      have hx0 : evalFunctional n d x (Pi.single e0 1) = 1 := by
        simp only [evalFunctional, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single e0]
        · simp [e0]
        · intro S _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      let u : ℝ := H.toDualPair.1 (Pi.single e0 1)
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hmem : Pi.single e0 (1 : ℝ) ∈ LinearMap.ker H.toDualPair.1 := hu0
        rw [hker, LinearMap.mem_ker, hx0] at hmem
        norm_num at hmem
      refine ⟨u, hu_ne, ?_, hc0⟩
      apply LinearMap.ext; intro a
      have hmem : a - (evalFunctional n d x a) • Pi.single e0 1 ∈ LinearMap.ker (evalFunctional n d x) := by
        simp [LinearMap.mem_ker, hx0]
      rw [← hker, LinearMap.mem_ker] at hmem
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
      simp only [LinearMap.smul_apply, smul_eq_mul, u]
      linarith
    choose u hu_ne hu_eq hu_c using hunit
    -- Bijection `eA : Cube n ≃ ↥A`
    let eA : Cube n ≃ ↥A :=
      Equiv.ofBijective (fun x => ⟨evalHyperplane n d x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        ⟨fun x y h => evalHyperplane_injective hd1 (congrArg Subtype.val h),
         fun ⟨H, hH⟩ => by
           obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hH
           exact ⟨x, rfl⟩⟩
    -- Equivalence between `{f : BoolFun n // threshDeg f ≤ d}` and `{σ : ↥A → Bool // (openSignChamber A σ).Nonempty}`
    let equiv : {f : BoolFun n // threshDeg f ≤ d} ≃ {σ : ↥A → Bool // (openSignChamber A σ).Nonempty} :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨fun H => if 0 < u (eA.symm H) then f (eA.symm H) else !(f (eA.symm H)), by
            have hsr : ∃ p, SignRepresents d p f := by
              have hspec := Nat.find_spec (⟨n, exists_signRepresents_n f⟩ : ∃ k, ∃ p, SignRepresents k p f)
              obtain ⟨p, hp⟩ := hspec
              exact ⟨p, fun S hS => hp.1 S (lt_of_le_of_lt hf hS), hp.2⟩
            obtain ⟨p, hp_deg, hp_sign⟩ := hsr
            obtain ⟨a, ha⟩ := (hasFourierDegLe_iff_exists_evalFunctional p).mp hp_deg
            refine ⟨a, mem_openSignChamber_iff.mpr (fun H => ?_)⟩
            set x := eA.symm H
            have hHx : H.1 = evalHyperplane n d x := by
              have := eA.apply_symm_apply H
              exact (congrArg Subtype.val this).symm
            rw [hHx, hu_c x, hu_eq x]
            simp only [LinearMap.smul_apply, smul_eq_mul]
            have hsign : 0 < boolVal f x * evalFunctional n d x a := by
              rw [← ha x]; exact hp_sign x
            by_cases hu : 0 < u x
            · cases hfx : f x
              · simp only [hu, hfx, ↓reduceIte, Bool.false_eq_true, boolVal, signReal_false,
                  neg_mul, one_mul] at hsign ⊢
                nlinarith
              · simp only [hu, hfx, ↓reduceIte, boolVal, signReal_true, one_mul] at hsign ⊢
                nlinarith
            · have hu_neg : u x < 0 := lt_of_le_of_ne (not_lt.mp hu) (hu_ne x)
              cases hfx : f x
              · simp only [hu, hfx, ↓reduceIte, Bool.not_false, boolVal, signReal_false,
                  neg_mul, one_mul] at hsign ⊢
                nlinarith
              · simp only [hu, hfx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, boolVal,
                  signReal_true, one_mul] at hsign ⊢
                nlinarith⟩
        invFun := fun ⟨σ, hne⟩ =>
          ⟨fun x => if 0 < u x then σ (eA x) else !(σ (eA x)), by
            obtain ⟨a, ha⟩ := hne
            have hsr : SignRepresents d (fun x => evalFunctional n d x a)
                (fun x => if 0 < u x then σ (eA x) else !(σ (eA x))) := by
              refine ⟨(hasFourierDegLe_iff_exists_evalFunctional _).mpr ⟨a, fun _ => rfl⟩, fun x => ?_⟩
              have hH := mem_openSignChamber_iff.mp ha (eA x)
              have hHx : (eA x).1 = evalHyperplane n d x := rfl
              rw [hHx, hu_c x, hu_eq x] at hH
              simp only [LinearMap.smul_apply, smul_eq_mul] at hH
              by_cases hu : 0 < u x
              · cases hσ : σ (eA x)
                · rw [hσ] at hH; simp only [Bool.false_eq_true, ↓reduceIte] at hH
                  simp only [hu, hσ, ↓reduceIte, boolVal, signReal_false, neg_mul, one_mul]
                  nlinarith
                · rw [hσ] at hH; simp only [↓reduceIte] at hH
                  simp only [hu, hσ, ↓reduceIte, boolVal, signReal_true, one_mul]
                  nlinarith
              · have hu_neg : u x < 0 := lt_of_le_of_ne (not_lt.mp hu) (hu_ne x)
                cases hσ : σ (eA x)
                · rw [hσ] at hH; simp only [Bool.false_eq_true, ↓reduceIte] at hH
                  simp only [hu, hσ, ↓reduceIte, Bool.not_false, boolVal, signReal_true, one_mul]
                  nlinarith
                · rw [hσ] at hH; simp only [↓reduceIte] at hH
                  simp only [hu, hσ, ↓reduceIte, Bool.not_true, boolVal, signReal_false, neg_mul, one_mul]
                  nlinarith
            exact Nat.find_min' (⟨n, exists_signRepresents_n _⟩ : ∃ k, ∃ p, SignRepresents k p _)
              ⟨fun x => evalFunctional n d x a, hsr⟩⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; funext x
          dsimp only; rw [Equiv.symm_apply_apply]; split_ifs <;> simp
        right_inv := fun ⟨σ, _⟩ => by
          apply Subtype.ext; funext H
          dsimp only; rw [Equiv.apply_symm_apply]; split_ifs <;> simp }
    have hcard_eq : Fintype.card {f : BoolFun n // threshDeg f ≤ d} = Fintype.card (Region A) :=
      Fintype.card_congr (equiv.trans (regionEquivSignChamber A).symm)
    rw [Fintype.card_subtype] at hcard_eq
    rw [regionCount_def, Nat.card_eq_fintype_card]
    exact hcard_eq
  -- Step 2: Apply Whitney–Zaslavsky to `regionCount A` and reindex over `U : Finset (Cube n)`
  have hwhit := regionCount_eq_whitney_sum A hcentral
  have hrew : ∑ U ∈ A.powerset,
      (-1 : ℤ) ^ (U.card + (finrank ℝ (SubsetsLe n d → ℝ) - finrank ℝ ↥(⨅ H ∈ U, H.direction))) =
      ∑ U : Finset (Cube n),
        (-1 : ℤ) ^ (U.card + (finrank ℝ (SubsetsLe n d → ℝ) -
          finrank ℝ ↥(⨅ x ∈ U, LinearMap.ker (evalFunctional n d x)))) := by
    refine Finset.sum_bij (fun V _ => Finset.univ.filter (fun x : Cube n => evalHyperplane n d x ∈ V))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro V₁ hV₁ V₂ hV₂ heq
      ext H
      constructor <;> intro hH
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hV₁ hH)
        have : x ∈ Finset.univ.filter (fun x => evalHyperplane n d x ∈ V₂) := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
        exact (Finset.mem_filter.mp this).2
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hV₂ hH)
        have : x ∈ Finset.univ.filter (fun x => evalHyperplane n d x ∈ V₁) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
        exact (Finset.mem_filter.mp this).2
    · intro U _
      refine ⟨U.image (evalHyperplane n d),
        Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ U)), ?_⟩
      ext x; simp [(evalHyperplane_injective hd1).eq_iff]
    · intro V hV
      set U : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => evalHyperplane n d x ∈ V)
      have hcardV : V.card = U.card := by
        refine Finset.card_bij (fun H hH => (Finset.mem_image.mp (Finset.mem_powerset.mp hV hH)).choose)
          ?_ ?_ ?_
        · intro H hH
          have hspec := (Finset.mem_image.mp (Finset.mem_powerset.mp hV hH)).choose_spec
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hH⟩
        · intro H₁ hH₁ H₂ hH₂ heq
          have h1 := (Finset.mem_image.mp (Finset.mem_powerset.mp hV hH₁)).choose_spec.2
          have h2 := (Finset.mem_image.mp (Finset.mem_powerset.mp hV hH₂)).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro x hx
          have hxV : evalHyperplane n d x ∈ V := (Finset.mem_filter.mp hx).2
          refine ⟨evalHyperplane n d x, hxV, ?_⟩
          have hspec := (Finset.mem_image.mp (Finset.mem_powerset.mp hV hxV)).choose_spec.2
          exact evalHyperplane_injective hd1 hspec
      have hinf : (⨅ H ∈ V, H.direction) = (⨅ x ∈ U, LinearMap.ker (evalFunctional n d x)) := by
        ext a
        simp only [Submodule.mem_iInf, U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h x hx
          have := h (evalHyperplane n d x) hx
          simpa [evalHyperplane, AffineHyperplane.direction_mkOfDual] using this
        · intro h H hH
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hV hH)
          have := h x hH
          simpa [evalHyperplane, AffineHyperplane.direction_mkOfDual] using this
      rw [hcardV, hinf]
  rw [hrew] at hwhit
  -- Step 3: For each `U`, if `U.card + rank_ℝ(U)` is odd then `rank_ℝ(U) < U.card`,
  -- hence `{evalFunctional n d x | x ∈ U}` is linearly dependent over `ℝ`,
  -- hence `∃ w ∈ erasureSubcode (rmCode n (n - d - 1)) U, w ≠ 0`.
  have hodd_imp : ∀ U : Finset (Cube n),
      Odd (U.card + (finrank ℝ (SubsetsLe n d → ℝ) -
        finrank ℝ ↥(⨅ x ∈ U, LinearMap.ker (evalFunctional n d x)))) →
      ∃ w ∈ erasureSubcode (rmCode n (n - d - 1)) U, w ≠ 0 := by
    intro U hodd
    let L_U : (SubsetsLe n d → ℝ) →ₗ[ℝ] (↥U → ℝ) :=
      { toFun := fun a x => evalFunctional n d x.1 a
        map_add' := fun a b => by ext x; exact map_add _ a b
        map_smul' := fun c a => by ext x; exact map_smul _ c a }
    have hkerU : LinearMap.ker L_U = ⨅ x ∈ U, LinearMap.ker (evalFunctional n d x) := by
      ext a
      simp only [LinearMap.mem_ker, Submodule.mem_iInf]
      constructor
      · intro h x hx; exact congrFun h ⟨x, hx⟩
      · intro h; ext ⟨x, hx⟩; exact h x hx
    have hrn := LinearMap.finrank_range_add_finrank_ker L_U
    have hrk_eq : finrank ℝ (LinearMap.range L_U) =
        finrank ℝ (SubsetsLe n d → ℝ) - finrank ℝ ↥(⨅ x ∈ U, LinearMap.ker (evalFunctional n d x)) := by
      rw [← hkerU]; omega
    have hrk_le : finrank ℝ (LinearMap.range L_U) ≤ U.card := by
      calc finrank ℝ (LinearMap.range L_U) ≤ finrank ℝ (↥U → ℝ) := Submodule.finrank_le _
        _ = U.card := by rw [Module.finrank_pi, Fintype.card_coe]
    have hrk_lt : finrank ℝ (LinearMap.range L_U) < U.card := by
      rcases lt_or_eq_of_le hrk_le with hlt | heq
      · exact hlt
      · exfalso
        rw [← hrk_eq, heq] at hodd
        exact (Nat.not_odd_iff_even.mpr (even_two_mul U.card)) (by simpa [two_mul] using hodd)
    -- So the `U.card` functionals `evalFunctional n d x` (`x ∈ U`) are linearly dependent over `ℝ`
    have hdepR : ¬ LinearIndependent ℝ (fun x : ↥U => fun S : SubsetsLe n d =>
        if ∀ i ∈ S.1, x.1 i = true then (1 : ℝ) else 0) := by
      intro hind
      have hcard_le : U.card ≤ finrank ℝ (LinearMap.range L_U) := by
        -- Linear independence of `U`-rows implies `L_U` is surjective (its dual is injective)!
        -- Equivalently, the transpose `L_U^T : (↥U → ℝ) →ₗ[ℝ] (SubsetsLe n d → ℝ)` is injective,
        -- so `finrank (range L_U) = finrank (range L_U^T) = U.card`.
        let T : (↥U → ℝ) →ₗ[ℝ] (SubsetsLe n d → ℝ) :=
          { toFun := fun c S => ∑ x : ↥U, c x * (if ∀ i ∈ S.1, x.1 i = true then (1 : ℝ) else 0)
            map_add' := fun a b => by ext S; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun r a => by
              ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro x _; ring }
        have hT_inj : Function.Injective T := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro c hc; ext x
          apply (Fintype.linearIndependent_iff.mp hind) c _ x
          ext S
          have h1 := congrFun (LinearMap.mem_ker.mp hc) S
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact h1
        -- Every `c ∈ ker (L_U^T)` is orthogonal to `range L_U`, so `L_U` is surjective!
        have hsurj : Function.Surjective L_U := by
          -- If `range L_U ≠ ⊤`, there is a nonzero functional `c : ↥U → ℝ` vanishing on `range L_U`,
          -- which lies in `ker T`, contradicting `hT_inj`.
          by_contra hnsurj
          have hne : LinearMap.range L_U ≠ ⊤ := fun htop => hnsurj (LinearMap.range_eq_top.mp htop)
          obtain ⟨φ, hφ0, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range L_U) (lt_top_iff_ne_top.mpr hne)
          let c : ↥U → ℝ := fun x => φ (Pi.single x 1)
          have hc0 : c = 0 := by
            apply hT_inj
            rw [map_zero]
            ext S
            have hS : L_U (Pi.single S 1) ∈ LinearMap.range L_U := ⟨Pi.single S 1, rfl⟩
            have hφS : φ (L_U (Pi.single S 1)) = 0 := LinearMap.mem_ker.mp (hφ_ker hS)
            have hL_eq : L_U (Pi.single S 1) =
                ∑ x : ↥U, (if ∀ i ∈ S.1, x.1 i = true then (1 : ℝ) else 0) • Pi.single x (1 : ℝ) := by
              ext x
              simp only [L_U, evalFunctional, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              rw [Finset.sum_eq_single S]
              · simp
              · intro S' _ hne'; simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hL_eq, map_sum] at hφS
            simp only [map_smul, smul_eq_mul] at hφS
            calc T c S = ∑ x : ↥U, (if ∀ i ∈ S.1, x.1 i = true then (1 : ℝ) else 0) * φ (Pi.single x 1) := by
                  dsimp [T, c]; apply Finset.sum_congr rfl; intro x _; ring
              _ = 0 := hφS
          apply hφ0
          apply LinearMap.ext; intro v
          have hv : v = ∑ x : ↥U, v x • Pi.single x (1 : ℝ) := by
            ext y; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          rw [map_sum]
          simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
          exact Finset.sum_eq_zero (fun x _ => by
            have := congrFun hc0 x; dsimp [c] at this; rw [this, mul_zero])
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe]
      omega
    have hdep2 := linDep_zmod2_of_linDep_real
      (fun (x : ↥U) (S : SubsetsLe n d) => decide (∀ i ∈ S.1, x.1 i = true))
      (by convert hdepR using 2; ext x S; simp)
    rw [Fintype.linearIndependent_iff] at hdep2
    push Not at hdep2
    obtain ⟨c, hc_sum, x₀, hx₀⟩ := hdep2
    let w : Cube n → ZMod 2 := fun x => if hx : x ∈ U then c ⟨x, hx⟩ else 0
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [← binDual_rmCode hdn]
      show ∀ v ∈ Submodule.span (ZMod 2) (Set.range (fun S : SubsetsLe n d => rmMonomial S.1)),
        ∑ x : Cube n, v x * w x = 0
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨S, rfl⟩
        have hS := congrFun hc_sum S
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hS
        calc ∑ x : Cube n, rmMonomial S.1 x * w x
            = ∑ x ∈ U, rmMonomial S.1 x * w x := by
              symm; apply Finset.sum_subset (Finset.subset_univ U)
              intro x _ hxU; simp [w, hxU]
          _ = ∑ x : ↥U, c x * (if decide (∀ i ∈ S.1, x.1 i = true) then (1 : ZMod 2) else 0) := by
              rw [← Finset.sum_attach U]
              refine Finset.sum_bij (fun x _ => x) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => h) (fun x _ => ⟨x, Finset.mem_attach _ _, rfl⟩) (fun x _ => ?_)
              simp [w, x.2, rmMonomial, mul_comm]
          _ = 0 := hS
      · simp
      · intro u₁ u₂ _ _ hu₁ hu₂
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu₁, hu₂, add_zero]
      · intro r u _ hu
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ x : Cube n, r * u x * w x = r * ∑ x : Cube n, u x * w x := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
          _ = 0 := by rw [hu, mul_zero]
    · intro x hwx
      by_contra hxU
      exact hwx (by simp [w, hxU])
    · intro hw0
      have := congrFun hw0 x₀.1
      simp [w, x₀.2] at this
      exact hx₀ this
  -- Step 4: Combine Whitney–Zaslavsky with `1 - T / 2^N = 2 Pr(odd) ≤ 2 B_C(1/2)`
  set N : ℕ := 2 ^ n
  have hcardB : Fintype.card (BoolFun n) = 2 ^ N := by
    simp [BoolFun, Cube, N, Fintype.card_pi, Fintype.card_bool]
  have hcardU : Fintype.card (Finset (Cube n)) = 2 ^ N := by
    rw [Fintype.card_finset, Fintype.card_pi, Fintype.card_bool]
    simp [N]
  have hgt_card : (Finset.univ.filter (fun f : BoolFun n => d < threshDeg f)).card +
      (Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)).card = 2 ^ N := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun f : BoolFun n => d < threshDeg f))
        (Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : (Finset.univ.filter (fun f : BoolFun n => d < threshDeg f)) ∪
        (Finset.univ.filter (fun f : BoolFun n => threshDeg f ≤ d)) = Finset.univ := by
      ext f; simp; omega
    rw [huniv, Finset.card_univ, hcardB]
  let isOddU : Finset (Cube n) → Prop := fun U =>
    Odd (U.card + (finrank ℝ (SubsetsLe n d → ℝ) -
      finrank ℝ ↥(⨅ x ∈ U, LinearMap.ker (evalFunctional n d x))))
  have hT_eq : (regionCount A : ℤ) =
      (2 ^ N : ℤ) - 2 * ((Finset.univ.filter isOddU).card : ℤ) := by
    rw [hwhit]
    have hterm : ∀ U : Finset (Cube n),
        (-1 : ℤ) ^ (U.card + (finrank ℝ (SubsetsLe n d → ℝ) -
          finrank ℝ ↥(⨅ x ∈ U, LinearMap.ker (evalFunctional n d x)))) =
        1 - 2 * (if isOddU U then (1 : ℤ) else 0) := by
      intro U
      by_cases h : isOddU U
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), h.neg_one_pow]; norm_num
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), (Nat.not_odd_iff_even.mp h).neg_one_pow]; norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardU,
      ← Finset.mul_sum, Finset.sum_boole]
    simp
  have hgt_eq : ((Finset.univ.filter (fun f : BoolFun n => d < threshDeg f)).card : ℤ) =
      2 * ((Finset.univ.filter isOddU).card : ℤ) := by
    have hZ : ((Finset.univ.filter (fun f : BoolFun n => d < threshDeg f)).card : ℤ) +
        (regionCount A : ℤ) = (2 ^ N : ℤ) := by
      rw [← hcard_td]; exact_mod_cast hgt_card
    linarith
  have hsub_fail : Finset.univ.filter isOddU ⊆
      Finset.univ.filter (fun U : Finset (Cube n) => ∃ w ∈ erasureSubcode (rmCode n (n - d - 1)) U, w ≠ 0) := by
    intro U hU
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, hodd_imp U (Finset.mem_filter.mp hU).2⟩
  have hprob_half : ∀ U : Finset (Cube n), erasureProb (1 / 2 : ℝ) U = ((2 : ℝ) ^ N)⁻¹ := by
    intro U
    unfold erasureProb
    have hle : U.card ≤ N := by
      calc U.card ≤ Fintype.card (Cube n) := Finset.card_le_univ U
        _ = N := by simp [Cube, N, Fintype.card_pi, Fintype.card_bool]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle, one_div, inv_pow]
  have hfail_eq : blockErasureFailProb (rmCode n (n - d - 1)) (1 / 2) =
      ((Finset.univ.filter (fun U : Finset (Cube n) =>
        ∃ w ∈ erasureSubcode (rmCode n (n - d - 1)) U, w ≠ 0)).card : ℝ) / (2 : ℝ) ^ N := by
    unfold blockErasureFailProb
    simp_rw [hprob_half, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hfail_eq]
  have hgt_R : uniformBoolProb n (fun f => d < threshDeg f) =
      2 * ((Finset.univ.filter isOddU).card : ℝ) / (2 : ℝ) ^ N := by
    unfold uniformBoolProb
    rw [hcardB]
    have hZ : ((Finset.univ.filter (fun f : BoolFun n => d < threshDeg f)).card : ℤ) =
        2 * ((Finset.univ.filter isOddU).card : ℤ) := by convert hgt_eq
    have hR : ((Finset.univ.filter (fun f : BoolFun n => d < threshDeg f)).card : ℝ) =
        2 * ((Finset.univ.filter isOddU).card : ℝ) := by exact_mod_cast hZ
    have hpow : ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N := by push_cast; rfl
    rw [hpow]
    congr 1
    convert hR
  rw [hgt_R]
  have hle_R : ((Finset.univ.filter isOddU).card : ℝ) ≤
      ((Finset.univ.filter (fun U : Finset (Cube n) =>
        ∃ w ∈ erasureSubcode (rmCode n (n - d - 1)) U, w ≠ 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_fail
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  calc 2 * ((Finset.univ.filter isOddU).card : ℝ) / (2 : ℝ) ^ N
      = 2 * (((Finset.univ.filter isOddU).card : ℝ) / (2 : ℝ) ^ N) := by ring
    _ ≤ 2 * (((Finset.univ.filter (fun U : Finset (Cube n) =>
          ∃ w ∈ erasureSubcode (rmCode n (n - d - 1)) U, w ≠ 0)).card : ℝ) / (2 : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_R hpos.le) (by norm_num)

end Anthony2026
