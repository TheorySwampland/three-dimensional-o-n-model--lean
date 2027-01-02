module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis.Bound

/-! Restrict one physical table to all unit directions in a common real interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Filter Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Calibration.Parent.Seed
open scoped Topology

variable {κ ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (o : F.Tables) (η : Wide)
    {y : X → Table.Map F.Tone} (d : ι → X)

theorem matched_curves (hd : ∀ i, ‖d i‖ ≤ 1)
    (h₀ : y 0 = F.slice o η.width) (ha : AnalyticAt ℝ y 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Matches F η
      (Start.Transfer.RealArc.sample F o η (fun s => y (s • d i)) t)
      (Flow.value F.cost F.period_pos (F.put o η.width (y (t • d i))) η.width) := by
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [Axis.carry hd (((Slot.put_limit o η).comp ht).eventually
    (F.read o id measurable_id).eval)] with t he i w
  have hv : Start.Transfer.RealArc.sample F o η (fun s => y (s • d i)) t w =
      (F.read o id measurable_id).map (F.put o η.width (y (t • d i))) (η,w) := N.pre_apply ..
  rw [hv,mul_comm]
  exact he i η w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
