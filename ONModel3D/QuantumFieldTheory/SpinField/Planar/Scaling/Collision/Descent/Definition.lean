module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative

/-! The specialization of the three-edge polynomial in kelvin/descent.md.
The variable of the pencil counts long edges, and each long edge
removes one available slot at each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial

def line (d : ℕ) (P : ℕ → ℝ[X]) (r : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d+1), C (r^j) * P j

def translated (d : ℕ) (P : ℕ → ℝ[X]) (r : ℝ) : ℝ[X] :=
  reflect d ((line d P r).comp (X - C (d:ℝ)))

def base (d : ℕ) : ℝ[X] := 1 + C (d:ℝ)⁻¹ * X

structure Pencil (d : ℕ) (P : ℕ → ℝ[X]) : Prop where
  pos : 0 < d
  degree : ∀ j, j ≤ d → (P j).natDegree ≤ d-j
  top : (P 0).coeff 0 ≠ 0
  initial : P 0 = C ((P 0).coeff 0) * base d ^ d
  splits : ∀ r : ℝ, r ≠ 0 → (line d P r).Splits

def short (d : ℕ) (P : ℕ → ℝ[X]) (j k : ℕ) :=
  ((P j).comp (X - C (d:ℝ))).coeff (d-k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
end
