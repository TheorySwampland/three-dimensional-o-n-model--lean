module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Unfold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen

/-! In the Euclidean box, the grouped probabilities are those
of the original children on the magnified field. The outside
prices continue to use their own charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Filter Reference MeasureTheory
open Finset hiding expect
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive weight)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {m N : ℕ}
    {V : Finset Site} {T : Tilt (Word B m)} {s : ℝ}

open Experiment.Reading (groupedReader grouped_read)
open Recovery.Layer.Band.Tree (child)
open Selection.Letter.Packet.Sensor (D)
variable {P : Sensor (Field 2) (Word B m)} {μ : FieldLaw 2}

theorem grouped (he : T.base = P.draw μ) {U : Reader B} {Δ : ℝ}
    (hV : ∀ z ∈ V, ∀ ω, P.read ω z = (groupedReader U Δ m).sensor.read ω z)
    (x : ↥V → Word B m) :
    exposed T s V x =
      ∫ ω, (∏ z : ↥V, ∏ a, (U.sensor.read (D Δ m ω) (child m z.val a)).mass (x z a)) *
        external P T s V ω ∂μ.toMeasure := by
  rw [prior he]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [outside_value]
  exact congrArg (· * external P T s V ω) (prod_congr rfl fun z _ => by
    rw [hV z.val z.property,grouped_read]
    rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
