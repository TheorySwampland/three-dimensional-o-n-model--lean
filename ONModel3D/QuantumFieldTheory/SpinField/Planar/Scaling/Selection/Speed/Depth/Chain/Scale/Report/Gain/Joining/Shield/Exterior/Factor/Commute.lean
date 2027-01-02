module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Middle

/-! A genuine insertion commutes with changing the price of its input and output. The identity is between signed measures, before they meet the other component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Step

variable (s : Step η θ)

theorem keep_hit (D : Program F u r η θ B) (hn : ∀ V, (plain (D V)).Natural)
    (i : ℕ) (x : Space F u r X) :
    s.back.keep (s.front.hit D i x) = s.back.hit D i (s.front.keep x) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  change N.eval _ (s.back.keep (s.front.hit D i x)) f =
    N.eval _ (s.back.hit D i (s.front.keep x)) f
  simp only [keep,hit,Channel.push_eval]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [move_apply,hold_apply,move_apply]
  refine congrArg (damp F (s.a.val-s.mid.val) w.val * ·) ?_
  exact hn X s.b s.mid s.lower s.b_mid.le (s.mid_a.le.trans s.upper) i w f
    ((s.back.hold (Subset.refl X)).testTable f) fun z => (s.back.hold_apply f z).symm

theorem keep_point (w : Fiber F u r X) :
    s.keep (Acceleration.Support.point s.a w) = Acceleration.Support.point s.b w := by
  rw [keep,Acceleration.Support.point,map_smul,Channel.push_dirac]
  change Slot.price F s.a.val w.val • (damp F _ w.val • N.dirac w) = _
  rw [smul_smul,price_damp,sub_sub_cancel]
  rfl

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
