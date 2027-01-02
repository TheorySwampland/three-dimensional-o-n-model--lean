module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Slice

/-! Returning to the two-component normalization requires exactly the price ratio of the joined word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber)
open Precision.Circuit.Board (RoomFor)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open Translation.Reversal
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C δ : ℝ} {X Y U S R : Finset Site}
    {η θ a : Wide} {n : ℕ}
    {f : Table.Map (Mark F u r U)} {g : Table.Map (Mark F u r X)}
set_option maxHeartbeats 800000

theorem ratio (h : RoomFor r u v u X Y U) (a : Wide)
    (w : Fiber F u r X) (z : Fiber F v r Y) (x y : ℝ)
    (he : Slot.price F a.val (h.joined (w,z)).val * x =
      Slot.price F a.val z.val * (Slot.price F a.val w.val * y)) :
    RoomFor.factor a (w,z) * x = y := by
  apply mul_left_cancel₀ (mul_pos (price_pos F a.val w.val) (price_pos F a.val z.val)).ne'
  rw [← mul_assoc,RoomFor.factor,mul_div_cancel₀ _
    (mul_pos (price_pos F a.val w.val) (price_pos F a.val z.val)).ne',mul_assoc,
    mul_left_comm (Slot.price F a.val w.val)]
  exact he

theorem ratio_add (h : RoomFor r u v u X Y U) (a : Wide)
    (w : Fiber F u r X) (z : Fiber F v r Y) (x y t : ℝ)
    (he : Slot.price F a.val (h.joined (w,z)).val * x =
      Slot.price F a.val z.val * (Slot.price F a.val w.val * y) +
      Slot.price F a.val w.val * (Slot.price F a.val z.val * t)) :
    y+t = RoomFor.factor a (w,z) * x := by
  refine (ratio h a w z x _ ?_).symm
  rw [he,mul_add,mul_add,mul_left_comm (Slot.price F a.val z.val) (Slot.price F a.val w.val) t]

theorem right_dirac {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (x : Ω) (μ : N Λ) (f : Table.Map (Ω × Λ)) :
    N.eval _ (N.product (N.dirac x) μ) f = N.eval _ μ (N.slice x f) := by
  rw [N.eval_product,N.eval_dirac,N.average_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge
end
