module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Step

/-! Pull a test back along the one-site tag update. Both tracking and the physical price are evaluated before comparison. -/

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

def test (S : Finset Site) (f : Table.Map (Mark F u r U)) :=
  N.pre (Bare.track S) (Bare.measurable_track S) f

theorem test_apply (S : Finset Site) (f : Table.Map (Mark F u r U)) (i : Site)
    (w : Fiber F u r U) :
    test S f (i,w) = f (if i ∈ U then insert i S else S,w) := by
  rw [test,N.pre_apply]
  rfl

theorem value (D : Bare F u r U η θ B) (a : Wide) (n : ℕ)
    (f : Table.Map (Mark F u r U)) (w : Mark F u r U) :
    Slot.price F a.val w.2.val * N.eval _ (D.visit a n w) f =
      Component.value D a n (test w.1 f) w.2 := by
  rw [Bare.visit,N.eval_reindex]
  rfl

theorem symmetric (hf : Passive.Legal X a f) (S : Finset Site) :
    Symmetric a (test S f) := by
  intro i w z hw hz he
  rw [Component.paid,dite_eq_left hw,Component.paid,dite_eq_left hz,test_apply,test_apply]
  exact hf.2 (if i ∈ U then insert i S else S,⟨w,hw⟩)
    (if i ∈ U then insert i S else S,⟨z,hz⟩) rfl he

theorem suppressed (hf : Passive.Legal X a f) (S : Finset Site) {i : Site}
    (hi : i ∈ U) (ho : i ∉ X) (w : Fiber F u r U) : test S f (i,w) = 0 := by
  rw [test_apply,ite_eq_left hi]
  exact hf.1 _ (fun h => ho (h (mem_insert_self ..)))

theorem add_price (h : RoomFor r u v u X Y U)
    {i : Finset Site} (hf : Passive.Legal R a f) (w : Fiber F u r X)
    (y : Fiber F v r Y) (z : Fiber F u r U)
    (he : nodes z.val = nodes w.val ∪ nodes y.val) :
    Slot.price F a.val z.val * f (i,z) =
      Slot.price F a.val y.val * (Slot.price F a.val w.val *
        (RoomFor.factor a (w,y) * f (i,h.joined (w,y)))) := by
  have hn : nodes z.val = nodes (h.joined (w,y)).val := he.trans (nodes_join ..).symm
  refine (hf.2 (i,z) (i,h.joined (w,y)) rfl hn).trans ?_
  change Slot.price F a.val (Flow.join w.val y.val) * f (i,h.joined (w,y)) = _
  rw [mul_left_comm (Slot.price F a.val y.val),← mul_assoc,← mul_assoc,RoomFor.factor,
    mul_div_cancel₀ _ (mul_ne_zero (price_pos ..).ne' (price_pos ..).ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge
end
