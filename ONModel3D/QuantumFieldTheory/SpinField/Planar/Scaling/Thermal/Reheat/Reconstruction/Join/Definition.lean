module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest

/-! A sparse set of orders for the local lattice comparison.
No density or uniformity in the order is required. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Length (Band)

def Sparse (S : LatticeFamily) (P : FieldLaw 2) (V : Set (Point 2)) : Prop :=
  ∀ k : ℕ, ∃ m ≥ k, ∀ X : Config 2 (m+m), Function.Injective X →
    (∀ i, X i ∈ V) → ∀ ε > (0 : ℝ), ∃ (b : ℕ → Band) (a z : ℕ → Spacing),
      Realization S b a z P ∧ ∃ᶠ j in atTop, favorable X ε (b j) (a j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
