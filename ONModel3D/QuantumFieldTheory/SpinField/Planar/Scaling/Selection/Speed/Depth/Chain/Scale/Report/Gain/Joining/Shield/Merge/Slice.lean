module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Double

/-! Evaluate the two sections of the true product test. At an active update the allowed next tags stay inside the same component. -/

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

theorem passive (h : RoomFor r u v u X Y U)
    (hf : Passive.Legal X a f) (S : Finset Site) (y : Fiber F v r Y) :
    Section a S ∅ y f (N.average (N.dirac y) (Passive.dual h a f)) := by
  intro T _ w z he
  rw [union_empty,N.average_apply,N.eval_dirac,N.slice_apply,Passive.dual_apply]
  exact add_price h hf w y z he

variable (h : RoomFor r u u u X Y (X ∪ Y))
    {Q : Table.Map (Mark F u r (X ∪ Y))} (hq : Passive.Legal (X ∪ Y) a Q)
    (x : Mark F u r X) (hx : x.1 ⊆ X) (y : Mark F u r Y) (hy : y.1 ⊆ Y)

include hq hx hy

theorem left : Section a x.1 y.1 y.2 Q (N.average (N.dirac y) (Passive.both h a Q)) := by
  intro T hT w z he
  rw [N.average_apply,N.eval_dirac,N.slice_apply,Passive.both_apply,
    ite_eq_left (show (T,w).1 ⊆ X ∧ y.1 ⊆ Y from ⟨hT.part hx,hy⟩)]
  exact add_price h hq w y.2 z he

theorem right : Section a y.1 x.1 x.2 Q (N.slice x (Passive.both h a Q)) := by
  intro T hT w z he
  rw [N.slice_apply,Passive.both_apply,
    ite_eq_left (show x.1 ⊆ X ∧ (T,w).1 ⊆ Y from ⟨hx,hT.part hy⟩),union_comm T x.1]
  have hn : nodes z.val = nodes (h.joined (x.2,w)).val :=
    he.trans ((union_comm _ _).trans (nodes_join ..).symm)
  refine (hq.2 (x.1 ∪ T,z) (x.1 ∪ T,h.joined (x.2,w)) rfl hn).trans ?_
  change Slot.price F a.val (Flow.join x.2.val w.val) * Q (x.1 ∪ T,h.joined (x.2,w)) = _
  rw [← mul_assoc,← mul_assoc,RoomFor.factor,
    mul_div_cancel₀ _ (mul_ne_zero (price_pos ..).ne' (price_pos ..).ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge
end
