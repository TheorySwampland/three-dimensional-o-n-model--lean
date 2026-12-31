module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! At each fixed latitude all auxiliary estimates have integrable
majorants. No choice of a measurable common mesh is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Filter MeasureTheory Real Set

def Bounds (B : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ Latitude.belt, ∃ g : ℝ → ℝ, IntegrableOn g Latitude.widths ∧
    (∫ r in Latitude.widths, g r) ≤ B ∧
      ∀ᵐ r : ℝ ∂volume.restrict Latitude.widths, |f (θ,r)| ≤ g r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
