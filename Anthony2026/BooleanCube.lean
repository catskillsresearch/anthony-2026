module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Boolean Cube, Fourier Analysis, and Fourier Determination Degree

Formalizes Sections 1.1–1.2 of Martin Anthony (2026),
*How many Fourier levels determine a random Boolean function?* (arXiv:2612.47375v1):
- The Boolean cube `{-1, 1}^n` and Fourier characters `χ_S`.
- Orthogonality, Fourier inversion, and Parseval's identity.
- Degree-`d` Chow vectors `C_d(f)`, equivalence classes `[f]_d`, rivals,
  Fourier determination degree `D_B(f)`, and threshold degree `td(f)`.
- The generalized Chow theorem (`D_B(f) ≤ td(f)` and determination among
  `[-1, 1]`-valued functions).
- The opposite-vertices example (`D_B(f) = 2` for `n ≥ 2`).
-/

@[expose] public section

namespace Anthony2026

/-- The Boolean cube `{-1, 1}^n`, represented as `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- A Boolean function `f : {-1, 1}^n → {-1, 1}`, represented as `Cube n → Bool`. -/
abbrev BoolFun (n : ℕ) := Cube n → Bool

/-- Map `Bool` to `{-1, 1} ⊆ ℤ`: `true ↦ 1`, `false ↦ -1`. -/
def signInt (b : Bool) : ℤ := if b then 1 else -1

/-- Map `Bool` to `{-1, 1} ⊆ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def signReal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signInt_true : signInt true = 1 := rfl
@[simp] lemma signInt_false : signInt false = -1 := rfl
@[simp] lemma signReal_true : signReal true = 1 := rfl
@[simp] lemma signReal_false : signReal false = -1 := rfl

@[simp] lemma signInt_cast_real (b : Bool) : (signInt b : ℝ) = signReal b := by
  cases b <;> simp [signInt, signReal]

@[simp] lemma signInt_not (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> simp [signInt]

@[simp] lemma signReal_not (b : Bool) : signReal (!b) = -signReal b := by
  cases b <;> simp [signReal]

@[simp] lemma signInt_mul_self (b : Bool) : signInt b * signInt b = 1 := by
  cases b <;> simp [signInt]

@[simp] lemma signReal_mul_self (b : Bool) : signReal b * signReal b = 1 := by
  cases b <;> simp [signReal]

lemma signInt_injective : Function.Injective signInt := by
  intro a b h; cases a <;> cases b <;> simp_all [signInt]

lemma signReal_injective : Function.Injective signReal := by
  intro a b h; cases a <;> cases b <;> simp_all [signReal] <;> linarith

/-- Integer-valued evaluation of a Boolean function. -/
def boolValZ {n : ℕ} (f : BoolFun n) (x : Cube n) : ℤ := signInt (f x)

/-- Real-valued evaluation of a Boolean function. -/
def boolVal {n : ℕ} (f : BoolFun n) (x : Cube n) : ℝ := signReal (f x)

@[simp] lemma boolValZ_cast_real {n : ℕ} (f : BoolFun n) (x : Cube n) :
    (boolValZ f x : ℝ) = boolVal f x := signInt_cast_real (f x)

lemma boolVal_injective {n : ℕ} : Function.Injective (@boolVal n) := by
  intro f g h
  funext x
  exact signReal_injective (congrFun h x)

lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

lemma card_boolFun (n : ℕ) : Fintype.card (BoolFun n) = 2 ^ (2 ^ n) := by
  simp [BoolFun, Cube]

/-- Integer-valued Fourier character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chiZ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℤ :=
  ∏ i ∈ S, signInt (x i)

/-- Real-valued Fourier character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, signReal (x i)

@[simp] lemma chiZ_cast_real {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    (chiZ S x : ℝ) = chi S x := by
  simp [chiZ, chi]

@[simp] lemma chiZ_empty {n : ℕ} (x : Cube n) : chiZ (∅ : Finset (Fin n)) x = 1 := by
  simp [chiZ]

@[simp] lemma chi_empty {n : ℕ} (x : Cube n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

lemma chiZ_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chiZ S x * chiZ S x = 1 := by
  simp [chiZ, ← Finset.prod_mul_distrib]

lemma chi_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x * chi S x = 1 := by
  simp [chi, ← Finset.prod_mul_distrib]

lemma chiZ_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chiZ S x * chiZ T x = chiZ (symmDiff S T) x := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hdS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdT : Disjoint (T \ S) (S ∩ T) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hdST : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hsym : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hpS : chiZ S x = (∏ i ∈ S \ T, signInt (x i)) * (∏ i ∈ S ∩ T, signInt (x i)) := by
    unfold chiZ; conv_lhs => rw [hS]
    exact Finset.prod_union hdS
  have hpT : chiZ T x = (∏ i ∈ T \ S, signInt (x i)) * (∏ i ∈ S ∩ T, signInt (x i)) := by
    unfold chiZ; conv_lhs => rw [hT]
    exact Finset.prod_union hdT
  have hpSym : chiZ (symmDiff S T) x = (∏ i ∈ S \ T, signInt (x i)) * (∏ i ∈ T \ S, signInt (x i)) := by
    unfold chiZ; rw [hsym, Finset.prod_union hdST]
  rw [hpS, hpT, hpSym]
  have hsq : (∏ i ∈ S ∩ T, signInt (x i)) * (∏ i ∈ S ∩ T, signInt (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]; simp
  calc (∏ i ∈ S \ T, signInt (x i)) * (∏ i ∈ S ∩ T, signInt (x i)) *
        ((∏ i ∈ T \ S, signInt (x i)) * (∏ i ∈ S ∩ T, signInt (x i)))
      = (∏ i ∈ S \ T, signInt (x i)) * (∏ i ∈ T \ S, signInt (x i)) *
        ((∏ i ∈ S ∩ T, signInt (x i)) * (∏ i ∈ S ∩ T, signInt (x i))) := by ring
    _ = (∏ i ∈ S \ T, signInt (x i)) * (∏ i ∈ T \ S, signInt (x i)) := by rw [hsq, mul_one]

lemma chi_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (chiZ_mul S T x)
  simpa using h

/-- Flipping coordinate `i` of a cube point. -/
def flipCoord {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!x i)

lemma flipCoord_involutive {n : ℕ} (i : Fin n) : Function.Involutive (@flipCoord n i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipCoord]
  · simp [flipCoord, hj]

lemma chiZ_flipCoord {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Cube n) :
    chiZ S (flipCoord i x) = -chiZ S x := by
  classical
  unfold chiZ
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have h1 : signInt (flipCoord i x i) = -signInt (x i) := by simp [flipCoord]
  have h2 : ∏ j ∈ S.erase i, signInt (flipCoord i x j) = ∏ j ∈ S.erase i, signInt (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [flipCoord, hji]
  rw [h1, h2, neg_mul]

lemma sum_chiZ_eq {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Cube n, chiZ S x = if S = ∅ then (2 ^ n : ℤ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp
  · simp [hS]
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have hbij : ∑ x : Cube n, chiZ S (flipCoord i x) = ∑ x : Cube n, chiZ S x :=
      Fintype.sum_equiv (Equiv.ofBijective _ (flipCoord_involutive i).bijective) _ _ (fun _ => rfl)
    have hneg : ∑ x : Cube n, chiZ S (flipCoord i x) = -(∑ x : Cube n, chiZ S x) := by
      simp_rw [chiZ_flipCoord hi, Finset.sum_neg_distrib]
    linarith

lemma sum_chi_eq {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Cube n, chi S x = if S = ∅ then (2 ^ n : ℝ) else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_chiZ_eq S)
  push_cast at h
  split_ifs at h ⊢ with hS
  · simpa using h
  · simpa using h

/-- Orthogonality of integer Fourier characters. -/
lemma orthogonalityZ {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, chiZ S x * chiZ T x = if S = T then (2 ^ n : ℤ) else 0 := by
  simp_rw [chiZ_mul, sum_chiZ_eq]
  have : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  simp [this]

/-- Orthogonality of real Fourier characters. -/
lemma orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, chi S x * chi T x = if S = T then (2 ^ n : ℝ) else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (orthogonalityZ S T)
  push_cast at h
  split_ifs at h ⊢ with hST
  · simpa using h
  · simpa using h

/-- Dual orthogonality: summing `χ_S(x) χ_S(y)` over all `S ⊆ [n]`. -/
lemma sum_chi_dual {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 ^ n : ℝ) else 0 := by
  classical
  have hprod : ∏ i : Fin n, (1 + signReal (x i) * signReal (y i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ S, (signReal (x i) * signReal (y i)) := by
    rw [Finset.prod_one_add]
  have hsum : ∑ S : Finset (Fin n), chi S x * chi S y =
      ∏ i : Fin n, (1 + signReal (x i) * signReal (y i)) := by
    rw [hprod]
    rw [show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by
      ext S; simp]
    apply Finset.sum_congr rfl
    intro S _
    simp [chi, Finset.prod_mul_distrib]
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    simp [(by norm_num : (1 : ℝ) + 1 = 2)]
  · simp [hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hxi : x i <;> cases hyi : y i <;> simp_all [signReal]

/-- Unnormalized integer Fourier coefficient `c_S(v) = ∑_x v(x) χ_S(x)`. -/
def fourierCoeffZ {n : ℕ} (v : Cube n → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Cube n, v x * chiZ S x

/-- Normalized real Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, f x * chi S x

lemma fourierCoeff_of_int {n : ℕ} (v : Cube n → ℤ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => (v x : ℝ)) S = ((2 : ℝ) ^ n)⁻¹ * (fourierCoeffZ v S : ℝ) := by
  simp [fourierCoeff, fourierCoeffZ]

/-- Fourier inversion on the Boolean cube. -/
theorem fourier_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    ∑ S : Finset (Fin n), fourierCoeff f S * chi S x = f x := by
  unfold fourierCoeff
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have h1 : ∑ S : Finset (Fin n), (∑ y : Cube n, f y * chi S y) * chi S x =
      ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1]
  simp_rw [sum_chi_dual, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Parseval's identity on the Boolean cube. -/
theorem parseval {n : ℕ} (f : Cube n → ℝ) :
    ∑ x : Cube n, f x ^ 2 = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
  have hsq : ∀ x : Cube n, f x ^ 2 =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        fourierCoeff f S * fourierCoeff f T * (chi S x * chi T x) := by
    intro x
    conv_lhs => rw [sq, ← fourier_inversion f x]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro T _
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ S : Finset (Fin n),
      ∑ x : Cube n, ∑ T : Finset (Fin n),
        fourierCoeff f S * fourierCoeff f T * (chi S x * chi T x) =
      ∑ T : Finset (Fin n),
        fourierCoeff f S * fourierCoeff f T * ∑ x : Cube n, chi S x * chi T x := by
    intro S
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    rw [← Finset.mul_sum]
  simp_rw [hswap, orthogonality, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _
  ring

/-- Degree-`d` Chow coefficient `c_S(f)` of a Boolean function. -/
def chowCoeff {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) : ℤ :=
  fourierCoeffZ (boolValZ f) S

/-- Two Boolean functions have the same degree-`d` Chow vector. -/
def SameChowUpTo {n : ℕ} (d : ℕ) (f g : BoolFun n) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ d → chowCoeff f S = chowCoeff g S

instance {n : ℕ} (d : ℕ) (f g : BoolFun n) : Decidable (SameChowUpTo d f g) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin n), S.card ≤ d → chowCoeff f S = chowCoeff g S))

/-- The equivalence class `[f]_d` of Boolean functions with the same degree-`d` Chow vector. -/
def chowClass {n : ℕ} (d : ℕ) (f : BoolFun n) : Finset (BoolFun n) :=
  Finset.univ.filter (fun g => SameChowUpTo d f g)

/-- `g` is a rival of `f` at degree `d`. -/
def IsRival {n : ℕ} (d : ℕ) (f g : BoolFun n) : Prop :=
  g ≠ f ∧ SameChowUpTo d f g

/-- `f` is determined at degree `d` if it has no rival at degree `d`. -/
def IsDeterminedAt {n : ℕ} (d : ℕ) (f : BoolFun n) : Prop :=
  ∀ g : BoolFun n, SameChowUpTo d f g → g = f

instance {n : ℕ} (d : ℕ) (f : BoolFun n) : Decidable (IsDeterminedAt d f) :=
  inferInstanceAs (Decidable (∀ g : BoolFun n, SameChowUpTo d f g → g = f))

lemma isDeterminedAt_mono {n : ℕ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {f : BoolFun n}
    (hf : IsDeterminedAt d₁ f) : IsDeterminedAt d₂ f :=
  fun g hg => hf g (fun S hS => hg S (le_trans hS h))

lemma isDeterminedAt_n {n : ℕ} (f : BoolFun n) : IsDeterminedAt n f := by
  intro g hfg
  apply boolVal_injective
  funext x
  rw [← fourier_inversion (boolVal g) x, ← fourier_inversion (boolVal f) x]
  apply Finset.sum_congr rfl
  intro S _
  have hS : S.card ≤ n := by
    calc S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hc : chowCoeff f S = chowCoeff g S := hfg S hS
  have hfS : fourierCoeff (boolVal f) S = ((2 : ℝ) ^ n)⁻¹ * (chowCoeff f S : ℝ) := by
    simp only [chowCoeff, fourierCoeff, fourierCoeffZ, ← boolValZ_cast_real, ← chiZ_cast_real]
    push_cast; rfl
  have hgS : fourierCoeff (boolVal g) S = ((2 : ℝ) ^ n)⁻¹ * (chowCoeff g S : ℝ) := by
    simp only [chowCoeff, fourierCoeff, fourierCoeffZ, ← boolValZ_cast_real, ← chiZ_cast_real]
    push_cast; rfl
  rw [hfS, hgS, hc]

/-- The Fourier determination degree `D_B(f) = min {d : [f]_d = {f}}`. -/
def detDeg {n : ℕ} (f : BoolFun n) : ℕ :=
  Nat.find (⟨n, isDeterminedAt_n f⟩ : ∃ d, IsDeterminedAt d f)

lemma detDeg_spec {n : ℕ} (f : BoolFun n) : IsDeterminedAt (detDeg f) f :=
  Nat.find_spec (⟨n, isDeterminedAt_n f⟩ : ∃ d, IsDeterminedAt d f)

lemma detDeg_le_iff {n : ℕ} {f : BoolFun n} {d : ℕ} :
    detDeg f ≤ d ↔ IsDeterminedAt d f := by
  constructor
  · intro h; exact isDeterminedAt_mono h (detDeg_spec f)
  · intro h; exact Nat.find_min' (⟨n, isDeterminedAt_n f⟩ : ∃ d, IsDeterminedAt d f) h

lemma detDeg_le_n {n : ℕ} (f : BoolFun n) : detDeg f ≤ n :=
  detDeg_le_iff.mpr (isDeterminedAt_n f)

lemma lt_detDeg_iff {n : ℕ} {f : BoolFun n} {d : ℕ} :
    d < detDeg f ↔ ∃ g : BoolFun n, IsRival d f g := by
  rw [← not_le, detDeg_le_iff]
  unfold IsDeterminedAt IsRival
  push Not
  exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩⟩

lemma card_chowClass_eq_one_iff {n : ℕ} {d : ℕ} {f : BoolFun n} :
    (chowClass d f).card = 1 ↔ IsDeterminedAt d f := by
  have hmem : f ∈ chowClass d f := by
    simp only [chowClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro S _; rfl
  constructor
  · intro hcard g hg
    have hgmem : g ∈ chowClass d f := by
      simp [chowClass, hg]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    rw [ha] at hmem hgmem
    simp at hmem hgmem
    rw [hgmem, hmem]
  · intro hdet
    have heq : chowClass d f = {f} := by
      ext g
      simp only [chowClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hg => hdet g hg, fun hg => by subst hg; intro S _; rfl⟩
    rw [heq, Finset.card_singleton]

/-- A real function `p` has Fourier degree at most `d`. -/
def HasFourierDegLe {n : ℕ} (d : ℕ) (p : Cube n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → fourierCoeff p S = 0

/-- `p` is a polynomial of degree at most `d` sign-representing `f`. -/
def SignRepresents {n : ℕ} (d : ℕ) (p : Cube n → ℝ) (f : BoolFun n) : Prop :=
  HasFourierDegLe d p ∧ ∀ x : Cube n, 0 < boolVal f x * p x

lemma exists_signRepresents_n {n : ℕ} (f : BoolFun n) :
    ∃ p : Cube n → ℝ, SignRepresents n p f := by
  refine ⟨boolVal f, ?_, ?_⟩
  · intro S hS
    exfalso
    have : S.card ≤ n := by
      calc S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
        _ = n := Fintype.card_fin n
    omega
  · intro x
    simp [boolVal, signReal_mul_self]

/-- The threshold degree `td(f)`: the least `d` such that `f` is sign-represented
by a polynomial of degree at most `d`. -/
noncomputable def threshDeg {n : ℕ} (f : BoolFun n) : ℕ :=
  by classical exact Nat.find (⟨n, exists_signRepresents_n f⟩ : ∃ d, ∃ p, SignRepresents d p f)

/-- Generalized Chow theorem for `[-1, 1]`-valued functions (Section 1.2):
if `p` sign-represents `f` at degree `d` and `g : Cube n → [-1, 1]` matches
the Fourier coefficients of `f` up to degree `d`, then `g = f`. -/
theorem determined_in_Icc_of_signRep {n : ℕ} {d : ℕ} {f : BoolFun n} {p g : Cube n → ℝ}
    (hp : SignRepresents d p f)
    (hg_bdd : ∀ x, -1 ≤ g x ∧ g x ≤ 1)
    (hg_fourier : ∀ S : Finset (Fin n), S.card ≤ d → fourierCoeff g S = fourierCoeff (boolVal f) S) :
    g = boolVal f := by
  have hsum_zero : ∑ x : Cube n, (boolVal f x - g x) * p x = 0 := by
    have hexp : ∀ x : Cube n, (boolVal f x - g x) * p x =
        ∑ S : Finset (Fin n), fourierCoeff p S * ((boolVal f x - g x) * chi S x) := by
      intro x
      conv_lhs => rw [← fourier_inversion p x]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro S _
    rw [← Finset.mul_sum]
    by_cases hS : S.card ≤ d
    · have hdiff : ∑ x : Cube n, (boolVal f x - g x) * chi S x = 0 := by
        have hfg := hg_fourier S hS
        unfold fourierCoeff at hfg
        have h2 : ((2 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
        have hsum_eq := mul_left_cancel₀ h2 hfg
        calc ∑ x : Cube n, (boolVal f x - g x) * chi S x
            = ∑ x : Cube n, boolVal f x * chi S x - ∑ x : Cube n, g x * chi S x := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring
          _ = 0 := by linarith
      rw [hdiff, mul_zero]
    · rw [hp.1 S (Nat.lt_of_not_le hS), zero_mul]
  have hnonneg : ∀ x : Cube n, 0 ≤ (boolVal f x - g x) * p x := by
    intro x
    have hpx := hp.2 x
    have hgx := hg_bdd x
    cases hfx : f x
    · simp only [boolVal, hfx, signReal_false] at hpx ⊢
      nlinarith
    · simp only [boolVal, hfx, signReal_true] at hpx ⊢
      nlinarith
  have hall_zero : ∀ x : Cube n, (boolVal f x - g x) * p x = 0 := by
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnonneg y)).mp hsum_zero x (Finset.mem_univ x)
  funext x
  have hpx_ne : p x ≠ 0 := by
    have hpx := hp.2 x
    intro h0; rw [h0, mul_zero] at hpx; exact lt_irrefl 0 hpx
  have hsub : boolVal f x - g x = 0 := (mul_eq_zero.mp (hall_zero x)).resolve_right hpx_ne
  linarith

/-- Generalized Chow theorem: `D_B(f) ≤ td(f)`. -/
theorem detDeg_le_threshDeg {n : ℕ} (f : BoolFun n) : detDeg f ≤ threshDeg f := by
  classical
  rw [detDeg_le_iff]
  have hspec : ∃ p, SignRepresents (threshDeg f) p f :=
    Nat.find_spec (⟨n, exists_signRepresents_n f⟩ : ∃ d, ∃ p, SignRepresents d p f)
  obtain ⟨p, hp⟩ := hspec
  intro g hg
  apply boolVal_injective
  apply determined_in_Icc_of_signRep hp
  · intro x
    cases hgx : g x <;> simp [boolVal, signReal, hgx]
  · intro S hS
    have hc := hg S hS
    have hfS : fourierCoeff (boolVal f) S = ((2 : ℝ) ^ n)⁻¹ * (chowCoeff f S : ℝ) := by
      simp only [chowCoeff, fourierCoeff, fourierCoeffZ, ← boolValZ_cast_real, ← chiZ_cast_real]
      push_cast; rfl
    have hgS : fourierCoeff (boolVal g) S = ((2 : ℝ) ^ n)⁻¹ * (chowCoeff g S : ℝ) := by
      simp only [chowCoeff, fourierCoeff, fourierCoeffZ, ← boolValZ_cast_real, ← chiZ_cast_real]
      push_cast; rfl
    rw [hfS, hgS, hc]

/-- The opposite-vertices Boolean function: `1` on `{u, -u}` and `-1` elsewhere. -/
def oppVerticesFun {n : ℕ} (u : Cube n) : BoolFun n :=
  fun x => decide (x = u ∨ x = fun i => !u i)

lemma oppVerticesFun_chowCoeff_empty {n : ℕ} (hn : 1 ≤ n) (u : Cube n) :
    chowCoeff (oppVerticesFun u) ∅ = 4 - (2 ^ n : ℤ) := by
  classical
  have hne : u ≠ (fun i => !u i) := by
    intro h
    have hi := congrFun h ⟨0, hn⟩
    revert hi; cases u ⟨0, hn⟩ <;> decide
  have hsum : ∑ x : Cube n, boolValZ (oppVerticesFun u) x =
      ∑ x : Cube n, (-1 : ℤ) + 2 * (({u, fun i => !u i} : Finset (Cube n)).card : ℤ) := by
    have hsplit : ∀ x : Cube n, boolValZ (oppVerticesFun u) x =
        (-1 : ℤ) + if x ∈ ({u, fun i => !u i} : Finset (Cube n)) then 2 else 0 := by
      intro x
      simp only [boolValZ, oppVerticesFun, signInt, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx : x = u ∨ x = fun i => !u i <;> simp [hx]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard2 : ({u, fun i => !u i} : Finset (Cube n)).card = 2 := Finset.card_pair hne
  simp only [chowCoeff, fourierCoeffZ, chiZ_empty, mul_one, hsum, hcard2, Finset.sum_const,
    Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  ring

lemma oppVerticesFun_chowCoeff_singleton {n : ℕ} (hn : 1 ≤ n) (u : Cube n) (i : Fin n) :
    chowCoeff (oppVerticesFun u) {i} = 0 := by
  classical
  have hne : u ≠ (fun j => !u j) := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    revert h0; cases u ⟨0, hn⟩ <;> decide
  have hsplit : ∀ x : Cube n, boolValZ (oppVerticesFun u) x * chiZ {i} x =
      -chiZ {i} x + if x ∈ ({u, fun j => !u j} : Finset (Cube n)) then 2 * chiZ {i} x else 0 := by
    intro x
    simp only [boolValZ, oppVerticesFun, signInt, Finset.mem_insert, Finset.mem_singleton]
    by_cases hx : x = u ∨ x = fun j => !u j <;> simp [hx]; ring
  simp only [chowCoeff, fourierCoeffZ]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_chiZ_eq]
  simp only [(Finset.singleton_nonempty i).ne_empty, ite_false, neg_zero, zero_add]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hne]
  simp [chiZ]

/-- Opposite-vertices example (Section 1.2): for `n ≥ 2`, the Boolean function taking value
`1` on `{u, -u}` and `-1` elsewhere has Fourier determination degree at least `2`. -/
theorem oppVerticesFun_detDeg_ge_two {n : ℕ} (hn : 2 ≤ n) (u : Cube n) :
    2 ≤ detDeg (oppVerticesFun u) := by
  have h1 : 1 < detDeg (oppVerticesFun u) := by
    rw [lt_detDeg_iff]
    let v : Cube n := flipCoord ⟨0, by omega⟩ u
    refine ⟨oppVerticesFun v, ?_, ?_⟩
    · intro hEq
      have hv_in : oppVerticesFun v v = true := by simp [oppVerticesFun]
      rw [hEq] at hv_in
      simp only [oppVerticesFun, decide_eq_true_eq] at hv_in
      rcases hv_in with hvu | hvnu
      · have h0 := congrFun hvu ⟨0, by omega⟩
        simp only [v, flipCoord, Function.update_self] at h0
        revert h0; cases u ⟨0, by omega⟩ <;> decide
      · have h1 := congrFun hvnu ⟨1, by omega⟩
        have hne01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        simp only [v, flipCoord, Function.update_of_ne hne01] at h1
        revert h1; cases u ⟨1, by omega⟩ <;> decide
    · intro S hS
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with hcard | hcard
      · rw [Finset.card_eq_zero.mp hcard]
        rw [oppVerticesFun_chowCoeff_empty (by omega), oppVerticesFun_chowCoeff_empty (by omega)]
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
        rw [oppVerticesFun_chowCoeff_singleton (by omega), oppVerticesFun_chowCoeff_singleton (by omega)]
  omega

/-- Opposite-vertices example (Section 1.2): for `n ≥ 2`, `D_B(oppVerticesFun u) = 2`. -/
theorem oppVerticesFun_detDeg_eq_two {n : ℕ} (hn : 2 ≤ n) (u : Cube n) :
    detDeg (oppVerticesFun u) = 2 := by
  apply le_antisymm _ (oppVerticesFun_detDeg_ge_two hn u)
  rw [detDeg_le_iff]
  -- Degree-2 polynomial sign-representing oppVerticesFun u:
  -- Wait: for general n ≥ 2, oppVerticesFun u is determined at degree 2 directly via
  -- the paper's proof: c_∅ = 4 - N implies |A| = 2; c_{i} = 0 implies the two points are
  -- opposite {w, -w}; and c_{0, j} = 4 w_0 w_j determines w up to sign!
  intro g hg
  have h0_eq : chowCoeff g ∅ = 4 - (2 ^ n : ℤ) := by
    rw [← hg ∅ (by simp), oppVerticesFun_chowCoeff_empty (by omega)]
  -- Let A = {x | g x = true}. Then c_∅(g) = 2|A| - 2^n, so |A| = 2.
  let A : Finset (Cube n) := Finset.univ.filter (fun x => g x = true)
  have hc0_g : chowCoeff g ∅ = 2 * (A.card : ℤ) - (2 ^ n : ℤ) := by
    have hsplit : ∀ x : Cube n, boolValZ g x = (-1 : ℤ) + if x ∈ A then 2 else 0 := by
      intro x
      simp only [boolValZ, signInt, A, Finset.mem_filter, Finset.mem_univ, true_and]
      cases g x <;> simp
    simp only [chowCoeff, fourierCoeffZ, chiZ_empty, mul_one]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hA_card : A.card = 2 := by omega
  obtain ⟨w₁, w₂, hw_ne, hA_eq⟩ := Finset.card_eq_two.mp hA_card
  -- For any S ≠ ∅, chowCoeff g S = 2 * (chiZ S w₁ + chiZ S w₂)
  have hcS_g : ∀ S : Finset (Fin n), S ≠ ∅ → chowCoeff g S = 2 * (chiZ S w₁ + chiZ S w₂) := by
    intro S hS
    have hsplit : ∀ x : Cube n, boolValZ g x * chiZ S x =
        -chiZ S x + if x ∈ A then 2 * chiZ S x else 0 := by
      intro x
      simp only [boolValZ, signInt, A, Finset.mem_filter, Finset.mem_univ, true_and]
      cases g x
      · simp
      · simp; ring
    simp only [chowCoeff, fourierCoeffZ]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_chiZ_eq]
    simp only [hS, ite_false, neg_zero, zero_add]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hA_eq, Finset.sum_pair hw_ne]
    ring
  -- From c_{i}(g) = 0, w₂ = fun i => !w₁ i
  have hw2 : w₂ = fun i => !w₁ i := by
    funext i
    have h1 := hg {i} (by simp)
    rw [oppVerticesFun_chowCoeff_singleton (by omega)] at h1
    have h2 := hcS_g {i} ((Finset.singleton_nonempty i).ne_empty)
    rw [← h1] at h2
    simp only [chiZ, Finset.prod_singleton] at h2
    revert h2; cases w₁ i <;> cases w₂ i <;> simp [signInt]
  -- Normalize: let w be the one of {w₁, w₂} with w 0 = u 0
  let i0 : Fin n := ⟨0, by omega⟩
  have hex_w : ∃ w : Cube n, ({w₁, w₂} : Finset (Cube n)) = {w, fun i => !w i} ∧ w i0 = u i0 := by
    by_cases h : w₁ i0 = u i0
    · exact ⟨w₁, by rw [hw2], h⟩
    · refine ⟨w₂, ?_, ?_⟩
      · have hw1 : (fun i => !w₂ i) = w₁ := by funext i; simp [hw2]
        rw [hw1, Finset.pair_comm]
      · rw [hw2]
        cases h1 : w₁ i0 <;> cases hu : u i0 <;> simp_all
  obtain ⟨w, hpair, hw0⟩ := hex_w
  -- For every j ≠ i0, c_{i0, j}(g) = 4 * signInt(w i0) * signInt(w j), same for u
  have hw_eq_u : w = u := by
    funext j
    by_cases hj : j = i0
    · subst hj; exact hw0
    · have hS_card : ({i0, j} : Finset (Fin n)).card ≤ 2 := by
        rw [Finset.card_pair (Ne.symm hj)]
      have hS_ne : ({i0, j} : Finset (Fin n)) ≠ ∅ := (Finset.insert_nonempty i0 {j}).ne_empty
      have hmatch := hg {i0, j} hS_card
      have hg2 : chowCoeff g {i0, j} = 4 * (signInt (w i0) * signInt (w j)) := by
        have hg_pair := hcS_g {i0, j} hS_ne
        have hsum_pair : chiZ {i0, j} w₁ + chiZ {i0, j} w₂ =
            chiZ {i0, j} w + chiZ {i0, j} (fun i => !w i) := by
          have hne_w : w ≠ fun i => !w i := by
            intro h; have h0 := congrFun h i0; revert h0; cases w i0 <;> decide
          have := congrArg (fun s : Finset (Cube n) => ∑ x ∈ s, chiZ {i0, j} x) hpair
          rwa [Finset.sum_pair hw_ne, Finset.sum_pair hne_w] at this
        rw [hg_pair, hsum_pair]
        simp [chiZ, Finset.prod_pair (Ne.symm hj)]
        ring
      have hu2 : chowCoeff (oppVerticesFun u) {i0, j} = 4 * (signInt (u i0) * signInt (u j)) := by
        have hne_u : u ≠ fun i => !u i := by
          intro h; have h0 := congrFun h i0; revert h0; cases u i0 <;> decide
        have hsplit : ∀ x : Cube n, boolValZ (oppVerticesFun u) x * chiZ {i0, j} x =
            -chiZ {i0, j} x + if x ∈ ({u, fun i => !u i} : Finset (Cube n))
              then 2 * chiZ {i0, j} x else 0 := by
          intro x
          simp only [boolValZ, oppVerticesFun, signInt, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx : x = u ∨ x = fun i => !u i <;> simp [hx]; ring
        simp only [chowCoeff, fourierCoeffZ]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_chiZ_eq]
        simp only [hS_ne, ite_false, neg_zero, zero_add]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hne_u]
        simp [chiZ, Finset.prod_pair (Ne.symm hj)]
        ring
      rw [hu2, hg2, hw0] at hmatch
      cases hu0 : u i0 <;> cases huj : u j <;> cases hwj : w j <;> simp_all [signInt]
  -- Hence A = {u, -u}, so g = oppVerticesFun u
  funext x
  have hxA : g x = true ↔ x ∈ A := by simp [A]
  have hxU : oppVerticesFun u x = true ↔ x ∈ ({u, fun i => !u i} : Finset (Cube n)) := by
    simp [oppVerticesFun]
  have hAU : A = {u, fun i => !u i} := by rw [hA_eq, hpair, hw_eq_u]
  cases hgx : g x <;> cases hux : oppVerticesFun u x
  · rfl
  · exfalso; have := hxU.mp hux; rw [← hAU] at this; exact absurd (hxA.mpr this) (by simp [hgx])
  · exfalso; have := hxA.mp hgx; rw [hAU] at this; exact absurd (hxU.mpr this) (by simp [hux])
  · rfl

end Anthony2026
