module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Boolean Cube and Fourier Determination Degree

Core definitions for Martin Anthony (2026), *How many Fourier levels determine a random
Boolean function?*, Section 1.1–1.2.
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

end Anthony2026
