module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Motion

/-! Pass from every visited state to the plain unmarked forcing on the same geometry. The initial mass and insertion coefficients are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (onChart)
open Residue (Expands)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {η θ b : Wide} {X : Finset Site} {B r u : ℝ}
    (D : Bare F u r X η θ B) (hf : 1 ≤ F.protect) (hu : u ≤ 1)
    (o : F.Tables) (y : ℝ → Table.Map F.Tone)

local notation "L₀" => slice hf hu o y r X η
local notation "V₀" => markedChart hf hu o y r X η
set_option maxHeartbeats 1200000

local notation "Q₀" => Arc.reading (fun a => onChart hf hu r X η a o y) 0

theorem plain_at (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (a : Wide) (n : ℕ) :
    Q₀ a n = Arc.change hf hu r X η a
      (Arc.coeff 0 (Acceleration.Start.Transfer.RealArc.sample F o η y) n) := by
  let g := Arc.change hf hu r X η a
  have ha : AnalyticAt ℝ (onChart hf hu r X η a o y) 0 := (g.analyticAt _).comp hs
  exact congrFun ((Arc.expands ha).unique ((Arc.expands hs).map g) Filter.EventuallyEq.rfl) n

theorem plain_scaled (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0) :
    (plain D).Scaled (Q₀) := by
  constructor
  intro a b ha hab _ j w
  change Slot.price F a.val w.val * _ = Slot.price F b.val w.val * _
  rw [plain_at hf hu o y hs,plain_at hf hu o y hs,Arc.change_value hf hu ha,
    Arc.change_value hf hu (ha.trans hab)]

theorem project_slice (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (a : Wide) (n : ℕ) :
    L₀ a n = N.pre Prod.snd measurable_snd (Q₀ a n) := by
  rw [plain_at hf hu o y hs]
  rfl

theorem project_residual (hd : D.Natural)
    (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (ha : η.val < b.val) (hb : b.val ≤ θ.val) (n : ℕ) :
    residual (marked D) (L₀) b n =
      N.pre Prod.snd measurable_snd (residual (plain D) (Q₀) b n) := by
  refine Table.ext fun w => ?_
  rw [N.pre_apply,residual_apply (closed_natural (marked_closed D hd)) (slice_scaled hf hu o y D)
      ha hb,residual_apply (closed_natural (plain_closed D hd)) (plain_scaled D hf hu o y hs) ha hb,
    project_slice hf hu o y hs b (n+1),N.pre_apply]
  refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
  rw [project_slice hf hu o y hs,plain_visit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
