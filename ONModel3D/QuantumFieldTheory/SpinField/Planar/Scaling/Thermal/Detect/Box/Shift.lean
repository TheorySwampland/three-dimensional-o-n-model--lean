module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Fourier
public import ONModel3D.StatisticalMechanics.Translation

/-! A translation commutes with the update of a translated region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed
open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory
open Construction (freeCube)

variable {β : ℝ}

variable {X U : Observable} {Λ : Finset Site} {c : Part} {L : Observable → Tensor} {δ : ℝ}

theorem gibbsAverage_shift (hX : Measurable X) (a : Site) (Λ : Finset Site) :
    gibbsAverage β Λ X ∘ shift a = gibbsAverage β (move a Λ) (X ∘ shift a) := by
  funext σ
  rw [Function.comp_apply, gibbsAverage_finite hX, gibbsAverage_finite
    (hX.comp (continuous_shift a).measurable)]
  unfold finiteExpectation
  dsimp only
  rw [← integral_movePattern a Λ, ← integral_movePattern a Λ
    (ONModel3D.weight β (move a Λ) (fun x => (σ x).val))]
  simp only [Function.comp_apply, shift_fill, weight_move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
