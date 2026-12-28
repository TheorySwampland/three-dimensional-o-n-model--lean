module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Defs

/-! # Convex estimates in magnetic order and imaginary height

The horizontal coordinate counts pairs. At each order the dependence
on height is the upper envelope of lines with slopes in four times the
integers. The three upper bounds are those of copy/degree.md (2).
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

def DiscreteSlope (G : ℕ → ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ N → ∃ (A : Finset ℤ) (d : ℤ → ℝ) (ha : A.Nonempty),
    ∀ b ∈ Set.Icc (0 : ℝ) (N^16), G j b = A.sup' ha (fun k => 4 * (k : ℝ) * b + d k)

structure DoubleConvex (G : ℕ → ℝ → ℝ) (N C : ℝ) : Prop where
  zero : ∀ b ∈ Set.Icc (0 : ℝ) (N^16), G 0 b = 0
  nonneg : ∀ j : ℕ, (j : ℝ) ≤ N → ∀ b ∈ Set.Icc (0 : ℝ) (N^16), 0 ≤ G j b
  initial : ∀ j : ℕ, (j : ℝ) ≤ N → G j 0 ≤ C * N^2
  middle : ∀ j : ℕ, 1 ≤ j → (j : ℝ) + 1 ≤ N → ∀ b ∈ Set.Icc (0 : ℝ) (N^16),
    2 * G j b ≤ G (j-1) b + G (j+1) b + C * N^2
  step : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ N → ∀ b ∈ Set.Icc (0 : ℝ) (N^16),
    G j b ≤ G (j-1) b + 3 * b + C * N^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
