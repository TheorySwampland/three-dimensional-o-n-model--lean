module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # A chain of weighted integral kernels on a common space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant

open MeasureTheory
open scoped BigOperators

variable {X : Type} [MeasurableSpace X]

/-- Propagation from the first observed annulus through the kernel chain.
The density at each step belongs to the annulus being left. -/
def evolve (ν : Measure X) (p : ℕ → X → ℝ) (K : ℕ → X → X → ℝ) (F : X → ℝ) :
    ℕ → X → ℝ
  | 0 => F
  | i + 1 => fun y => ∫ x, evolve ν p K F i x * K i x y * p i x ∂ν

/-- Pair the propagated inner test with the outer test in the last annulus. -/
def pair (ν : Measure X) (p : ℕ → X → ℝ) (K : ℕ → X → X → ℝ) (F G : X → ℝ) (n : ℕ) : ℝ :=
  ∫ y, evolve ν p K F n y * G y * p n y ∂ν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant
end
