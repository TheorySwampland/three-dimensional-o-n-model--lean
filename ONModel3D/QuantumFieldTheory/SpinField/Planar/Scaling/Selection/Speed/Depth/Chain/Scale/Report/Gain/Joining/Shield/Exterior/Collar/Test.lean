module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Double

/-! The test with no remaining private tag is compatible on both sides of a split. Only its actual graph price enters the comparison. -/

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
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Activation.Route.Trace

def untag : Table.Map (Fiber F u r V) →L[ℝ] Table.Map (Site × Fiber F u r V) :=
  N.pre Prod.snd measurable_snd

theorem untag_symmetric {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric a f) :
    Component.Symmetric a (untag f) := by
  intro i w z hw hz he
  rw [Component.paid,dite_eq_left hw,Component.paid,dite_eq_left hz,
    untag,N.pre_apply,N.pre_apply]
  exact hf ⟨w,hw⟩ ⟨z,hz⟩ he

theorem untag_match {δ : ℝ} (h : RoomFor r u u u L Y V) (z : Fiber F u r Y)
    {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric a f) :
    Component.Match δ a z.val (Slot.price F a.val z.val) (untag (view h a z f)) (untag f) := by
  have ht (i j : Site) : Component.Diamond.Linked F u r L V z.val (Slot.price F a.val z.val)
      (Component.paid a (untag (view h a z f)) i) (Component.paid a (untag f) j) := by
    intro w v hw hv he
    rw [Component.paid,dite_eq_left hv,Component.paid,dite_eq_left hw,
      untag,untag,N.pre_apply,N.pre_apply]
    exact view_eq h hf ⟨w,hw⟩ z ⟨v,hv⟩ he
  exact ⟨⟨h.fst,Component.remote h z.property,z.property.1⟩,untag_symmetric hf,
    fun i _ => ht i i,fun _ _ _ _ => ht _ _⟩

theorem plain_value (D : Bare F u r V η θ B) (i : ℕ)
    (f : Table.Map (Fiber F u r V)) (w : Fiber F u r V) :
    Component.value D a i (untag f) w =
      Slot.price F a.val w.val * N.eval _ ((plain D).run a i w) f := by
  change _ = _ * N.eval _ (N.reindex Prod.snd measurable_snd (D.run a i w)) f
  rw [N.eval_reindex]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
