module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The sixteen active factors are ordered by four successive binary
splits. The same real weight acts on every factor. The sum of the
sixteen one-site tests reads their common marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

abbrev D (I : Type) := I × I
abbrev E (I : Type) := D I × D I
abbrev F (I : Type) := E I × E I
abbrev G (I : Type) := F I × F I

variable {I : Type}

def twice (x : Matrix I I ℝ) : Matrix (D I) (D I) ℝ := x ⊗ₖ x

def copies (h : Matrix I I ℝ) : Matrix (G I) (G I) ℝ :=
  twice (twice (twice (twice h)))

variable [DecidableEq I]

def lift (x : Matrix I I ℝ) : Matrix (D I) (D I) ℝ :=
  x ⊗ₖ (1 : Matrix I I ℝ) + (1 : Matrix I I ℝ) ⊗ₖ x

def insert (x : Matrix I I ℝ) : Matrix (G I) (G I) ℝ :=
  lift (lift (lift (lift x)))

variable [Fintype I]

def price (P : Matrix (G I) (G I) ℝ) (h : Matrix I I ℝ) := (P * copies h).trace

def objective (P Q : Matrix (G I) (G I) ℝ) (h : Matrix I I ℝ) :=
  Real.log (price P h) + Real.log (price Q h⁻¹)

def tilt (P : Matrix (G I) (G I) ℝ) (h : Matrix I I ℝ) :=
  (price P h)⁻¹ • (copies (CFC.sqrt h) * P * copies (CFC.sqrt h))

def Shared (P : Matrix (G I) (G I) ℝ) (p : Matrix I I ℝ) : Prop :=
  ∀ x, (P * insert x).trace = 16 * (p * x).trace

omit [Fintype I] [DecidableEq I] in
theorem copies_nonneg {h : Matrix I I ℝ} (hh : 0 ≤ h) : 0 ≤ copies h := by
  have h₁ : 0 ≤ twice h := kron_nonneg hh hh
  have h₂ : 0 ≤ twice (twice h) := kron_nonneg h₁ h₁
  have h₃ : 0 ≤ twice (twice (twice h)) := kron_nonneg h₂ h₂
  exact kron_nonneg h₃ h₃

private theorem sqrt_twice {h : Matrix I I ℝ} (hh : 0 ≤ h) :
    CFC.sqrt (twice h) = twice (CFC.sqrt h) := sqrt_kron hh hh

set_option synthInstance.maxSize 512 in
theorem sqrt_copies {h : Matrix I I ℝ} (hh : 0 ≤ h) :
    CFC.sqrt (copies h) = copies (CFC.sqrt h) := by
  have h₁ : 0 ≤ twice h := kron_nonneg hh hh
  have h₂ : 0 ≤ twice (twice h) := kron_nonneg h₁ h₁
  have h₃ : 0 ≤ twice (twice (twice h)) := kron_nonneg h₂ h₂
  rw [copies,sqrt_twice h₃,sqrt_twice h₂,sqrt_twice h₁,sqrt_twice hh]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
