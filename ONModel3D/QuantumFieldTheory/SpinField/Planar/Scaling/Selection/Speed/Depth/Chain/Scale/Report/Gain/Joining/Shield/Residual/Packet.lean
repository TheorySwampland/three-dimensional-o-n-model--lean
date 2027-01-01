module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

/-! Use the actual response of the inhomogeneous upper tree as numerator, with the same pressure used below the price layer. -/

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

open Translation.Reversal (evaluate)

variable {f g : Finset Site → ℂ}

theorem marked_packet (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val) (he : T.base = P.draw μ)
    (F : (↥L.nodes → B) → ℝ)
    (hg : T.partition t = Translation.Reversal.evaluate (t:ℂ) g T.zone)
    (hf : (response (L := L) μ P p.factor H K F : ℂ) = Translation.Reversal.evaluate (t:ℂ) f T.zone) :
    markedValue μ P H K p F = (Translation.Reversal.evaluate (t:ℂ) f T.zone / Translation.Reversal.evaluate (t:ℂ) g T.zone).re := by
  rw [markedValue,shallow_pressure μ P H K hv ht h he,← hf,← hg,
    ← full_pressure ht,← Complex.ofReal_div,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
