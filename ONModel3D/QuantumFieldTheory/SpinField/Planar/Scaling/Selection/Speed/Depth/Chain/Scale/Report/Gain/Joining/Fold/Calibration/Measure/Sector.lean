module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Direction

/-! Apply the common scalar window to the printed table of a varying stationary direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Filter Metric Network Network.Flow Acceleration
open Acceleration.Scalar (Hull embed)
open scoped Classical Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

open Letter.Period.Magnetic (N)

theorem sampled_directions {κ : Type} (F : Frame κ) (o : F.Tables) (η : Wide)
    {y : B → Table.Map F.Tone} (hy : y 0 = F.slice o η.width) (ha : AnalyticAt ℝ y 0) :
    ∃ s D : ℝ, 0 < s ∧ ∀ v : B, ‖v‖ ≤ 1 →
      ∃ Z : Window (Start.Transfer.RealArc.sample F o η (fun t => y (t • v))),
        Z.radius = s ∧ Z.bound = D := by
  let f : B → Tape := fun b => Start.Transfer.RealArc.sample F o η (fun _ => y b) 0
  have hf : AnalyticAt ℝ f 0 :=
    ((N.pre (Prod.mk η) measurable_prodMk_left).analyticAt _).comp
      ((F.read o id measurable_id).analytic.comp_of_eq
        ((Slot.put_analytic o η _).comp ha) (by rw [hy,F.put_slice]))
  exact directions hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
