module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Prediction

/-!
# Size of the antipodal reading in terms of the prediction envelope
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The last estimate in the finite spin-two comparison. -/
def MeterBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ r : ℕ, 0 < r → ∀ n, K₀ * r ≤ n →
    ∀ X, Admissible c X → DependsOn X (box r : Set Site) →
      ∀ M, PredictionBound ε r n X M → |antipodal ν Δ c X n| ≤ C * M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
