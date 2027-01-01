module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Valuation

/-! Every higher channel integrates to one in the original pressure. The same statement holds for a spatially varying correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset hiding expect
open scoped Classical
open MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive weight)
open Reflect.Readout (expect)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {p : Experiment.PricesAt B m L.leaf}
variable {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (P : Reference.Sensor Ω (Word B m))
    (H : Word B m → Law B) (K : Rules B m)

theorem shallow_pressure (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val) (he : T.base = P.draw μ) :
    response (L := L) μ P p.factor H K (fun _ => 1) = expect T.base (Translation.weight T t) := by
  have hu : relay K (fun _ : ↥L.nodes → B => 1) = fun _ => 1 :=
    funext fun x => relay_one (H Classical.ofNonempty) K x
  rw [funext h,chart,hu,← Precision.Chart.denominator ht hv he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
