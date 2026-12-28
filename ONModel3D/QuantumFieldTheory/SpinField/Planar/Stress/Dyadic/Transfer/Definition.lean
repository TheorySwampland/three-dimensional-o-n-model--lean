module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition

/-! Power transfer for arbitrary square integrable lattice readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The same one-mirror estimate on measurable finite-support readings
with only an `L²` bound under the free state. -/
def TransfersL2 (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ L : ℕ, 2 * r ≤ L →
    ∀ X, Measurable X → MemLp X 2 ν.toMeasure → DependsOn X (box r : Set Site) →
    ∀ A : ℝ, 0 ≤ A → (∀ h : ℕ, 2 * r ≤ h → h ≤ L → (h : ℝ) ^ p * mirror ν X h ≤ A) →
      (L : ℝ) ^ p * prediction X L ≤ C * ((r : ℝ) ^ p * prediction X r + A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
