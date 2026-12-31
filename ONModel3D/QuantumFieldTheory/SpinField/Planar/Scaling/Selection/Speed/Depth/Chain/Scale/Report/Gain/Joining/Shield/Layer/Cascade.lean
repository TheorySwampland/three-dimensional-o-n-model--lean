module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

/-! Integrate a finite completion kernel while retaining its
input in the test. The marginal test has the same bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory
open UniqueCFT.Report (Law)
open scoped Classical ENNReal ProbabilityTheory

namespace Lottery

variable {X Y F : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {p : X → Law F} {g : X → F → Y}

open Stress.Fixed.Gap.Report (Test)

variable {f : X × Y → ℝ} {B : ℝ} (hp : ∀ a, Measurable fun x => (p x).mass a)
    (hg : ∀ a, Measurable fun x => g x a)

include hp hg in
theorem test (hf : Test f B) : Test (fun x => (p x).mean fun a => f (x,g x a)) B := by
  constructor
  · exact Finset.measurable_sum _ fun a _ => (hp a).mul (hf.1.comp (measurable_id.prodMk (hg a)))
  intro x
  dsimp only
  rw [← ticket_mean hp hg x (fun y => f (x,y)) (hf.1.comp measurable_prodMk_left)]
  exact (hf.comp measurable_prodMk_left).mean _

theorem average (hf : Test f B) {μ : Measure X} [IsFiniteMeasure μ] :
    (∫ z, f z ∂μ ⊗ₘ ticket hp hg) =
      ∫ x, (p x).mean (fun a => f (x,g x a)) ∂μ := by
  rw [Measure.integral_compProd (hf.integrable _)]
  exact integral_congr_ae (.of_forall fun x =>
    ticket_mean hp hg x _ (hf.1.comp measurable_prodMk_left))

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
