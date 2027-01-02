module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Test

/-! Express the integral of any finite observation using the same coordinate masses, even when the underlying space changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw



open Finset Filter MeasureTheory
open scoped Classical Topology

variable {X Y : Type} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {μ : Measure X} [IsFiniteMeasure μ] {Z : X → Y}

def mark (u v : Y) : ℝ := if u = v then 1 else 0

theorem resolve (h : Measurable Z) (f : Y → ℝ) :
    (∫ x, f (Z x) ∂μ) = ∑ y, (∫ x, mark y (Z x) ∂μ) * f y := by
  have hp (y : Y) : Integrable (fun x => mark y (Z x)) μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono'
      (((measurable_of_finite (mark y)).comp h).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by by_cases he : y = Z x <;> simp [mark,he]
  have he (x : X) : f (Z x) = ∑ y, mark y (Z x) * f y := by simp [mark]
  simp_rw [he]
  rw [integral_finsetSum _ fun y _ => (hp y).mul_const _]
  exact sum_congr rfl fun _ _ => integral_mul_const _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
