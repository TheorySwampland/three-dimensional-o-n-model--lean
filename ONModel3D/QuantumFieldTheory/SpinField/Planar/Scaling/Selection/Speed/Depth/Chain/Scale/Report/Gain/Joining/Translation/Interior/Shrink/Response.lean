module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Response

/-! The first discrepancy of a frozen observation is the common lifted graph discrepancy. The finite response and the whole chart act on the same joined positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record (discrepancyTable response_value)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice (jointResponse joint_value)
open Translation.Reversal.Origin (onChart)
open Precision.Seed (Bare)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u r B : ℝ} {X : Finset Site} {η β θ χ : Wide}
    (hA : 1 ≤ G.protect) (hu : u ≤ 1) (o : G.Tables) (z : ℝ → Table.Map G.Tone)
    (D : Bare G u r X η θ B) (ha : η.val < β.val) (hb : β.val < θ.val) (hχ : β.val < χ.val)
    (w : Fiber G u r X) {V : Finset Site} {v : ℝ}
    (hd : D.Natural) (h₀ : z 0 = G.slice o η.width) (hz : AnalyticAt ℝ z 0)

set_option maxHeartbeats 1000000

include hd h₀ hz in
theorem frozen_discrepancy (hw : ∀ y : Frozen G v r V, Carrier G u r X (join w.val y)) :
    jointResponse D ha.le hb.le w (onChart hA hu r X η β o z 0) V v χ hχ 0 -
      deriv (frozenChart hA hu o z V v hχ.le w η) 0 =
      frozenLift V v hχ.le w (discrepancyTable hA hu o z D β) := by
  rw [(frozenChart_deriv hA hu o z V v hχ.le w h₀ hz).deriv]
  refine Table.ext fun y => mul_left_cancel₀ (frozenPrice_pos χ y).ne' ?_
  rw [← Table.eval_apply,map_sub,Table.eval_apply,Table.eval_apply,mul_sub,
    joint_value D ha.le hb.le hχ w _ 0 y (hw y),
    frozenLift_apply hχ.le w _ y (hw y),frozenLift_apply hχ.le w _ y (hw y),
    response_value hA hu o z D hd h₀ hz ha hb,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
