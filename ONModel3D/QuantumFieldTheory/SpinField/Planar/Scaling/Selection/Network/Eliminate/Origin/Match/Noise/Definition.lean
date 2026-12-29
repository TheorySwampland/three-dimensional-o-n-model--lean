module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Density
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The unit Gaussian used in every coordinate of the annular report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise

open MeasureTheory ProbabilityTheory StatisticalMechanics.FixedCenter.Five

def gaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

theorem gaussian_ac : gaussian.toMeasure ≪ volume :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero

def coordinates {K J : Type} (e : K ≃ J) : (K → ℝ) ≃ᵐ (J → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e

theorem coordinates_apply {K J : Type} (e : K ≃ J) (y : K → ℝ) (i : K) :
    coordinates e y (e i) = y i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e y i

theorem coordinates_preserving {K J : Type} [Fintype K] [Fintype J] (e : K ≃ J) :
    MeasurePreserving (coordinates e) (Heat.noise K) (Heat.noise J) :=
  measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise
