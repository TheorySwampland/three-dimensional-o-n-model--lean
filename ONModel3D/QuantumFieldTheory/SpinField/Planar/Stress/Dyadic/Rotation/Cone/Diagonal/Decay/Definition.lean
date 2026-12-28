module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Definition

/-!
# Uniform moment bounds and fourth differences
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

/-- The centered fourth difference decays uniformly in the transverse location. -/
def Decay (f : ℤ → ℝ) (C : ℝ) : Prop :=
  ∀ i : ℤ, |difference f i| ≤ C / (1 + |(i:ℝ)|)^4

/-- The nonnegative transfer spectrum represents the tail of a real sequence. -/
def Moments (f : ℤ → ℝ) (N : ℕ) (C : ℝ) : Prop :=
  ∃ φ : C(UnitInterval,ℂ) →L[ℂ] ℂ, ‖φ‖ ≤ C ∧
    ∀ n : ℕ, φ (monomial n) = (f ((N:ℤ)+n):ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
