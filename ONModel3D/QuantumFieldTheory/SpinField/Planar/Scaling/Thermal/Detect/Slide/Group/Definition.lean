module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Definition

/-! The separated deletion estimate with one constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide

open Stress Stress.Fixed Stress.Fixed.Construction.WallGate
open MeasureTheory

/-- The mixed estimate at every scale and in every row, for a fixed
finite number of groups and insertions. -/
def MixedBound : Prop :=
  ∀ (K L : Type) [Fintype K] [Fintype L] (c : ℝ), 0 < c →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ n : ℕ, Door.Mixed β ν K L c C n

theorem mixed_of_twist (ht : Current.BoundedTwist) : MixedBound := by
  intro K L _ _ c hc
  exact Door.mixed_at ht K L hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide
end
