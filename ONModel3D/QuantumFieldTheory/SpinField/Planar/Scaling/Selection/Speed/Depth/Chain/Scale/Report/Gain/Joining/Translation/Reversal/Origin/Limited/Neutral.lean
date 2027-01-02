module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neutral

/-! After the unused letters sum to the vacuum, the passive product tests precisely the restriction of the original physical residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

open Route.Trace (enlarge measurable_enlarge)
open Precision.Seed.Append (join_unit)
open Network.Flow.Slot (price_pos)

theorem neutral (h : RoomFor r u v u X Y V) (a : Wide)
    (μ : N (Mark F u r X)) (f : Table.Map (Fiber F u r V)) :
    N.eval _ (N.product μ (point a (unit F v r Y))) (Passive.dual h a (mask X f)) =
      N.eval _ μ (mask X (N.pre (enlarge h.fst) (measurable_enlarge h.fst) f)) := by
  let z := unit F v r Y
  rw [N.eval_product]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.average_apply,point,map_smul,_root_.smul_apply,smul_eq_mul,
    N.eval_dirac,N.slice_apply,Passive.dual_apply,mask_apply,mask_apply,N.pre_apply]
  have he : h.joined (w.2,z) = enlarge h.fst w.2 := Subtype.ext (join_unit w.2.val)
  have he' : Slot.price F a.val z.val * RoomFor.factor a (w.2,z) = 1 := by
    change Slot.price F a.val z.val * (Slot.price F a.val (Flow.join w.2.val z.val) /
      (Slot.price F a.val w.2.val * Slot.price F a.val z.val)) = _
    rw [show Flow.join w.2.val z.val = w.2.val from join_unit _,← mul_div_assoc,
      mul_comm,div_self (mul_pos (price_pos _ _ _) (price_pos _ _ _)).ne']
  dsimp only [z] at he he'
  rw [he,← mul_assoc,he',one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
