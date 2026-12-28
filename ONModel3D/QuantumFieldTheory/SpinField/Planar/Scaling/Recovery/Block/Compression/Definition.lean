module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel

/-! The intermediate white report for an arbitrary observation region.
Only the actual report needs to be supported in a fixed compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

/-- Prediction by one white panel in a compact part of the observation
region. The support and the panel may be chosen afresh at every mesh. -/
def Noisy (ν : ProbabilityMeasure Ω) (D : Set (Point 2)) (a : ℕ → Spacing)
    (A : ℕ → Set Site) (Tests : ℕ → (Ω → ℝ) → Prop) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (U : Set (Point 2)) (M : ℝ),
    IsCompact U ∧ U ⊆ D ∧ 0 < M ∧ ∀ᶠ i : ℕ in atTop,
      ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location (a i) ⁻¹' U ∧
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
        ∀ F : Ω → ℝ, Tests i F →
          ∃ (Z : Ω → ℝ) (q : Gaussian.Table (Coord Y) → ℝ),
            Test Z 1 ∧ Recovery.Prediction.Represents ν (A i) F Z ∧ Test q 1 ∧
            (∫ σ, |Z σ - Gaussian.smooth q (vector (Recovery.Panel.mass ν (a i)) Y σ)|
              ∂ν.toMeasure) ≤ d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
