module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Fold

/-! Read two separated diagrams in a single region, retaining the price of each one when the order of the nodes changes. -/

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

variable (h : RoomFor r u u u X Y V) (a : Wide)

def together : Table.Map (Fiber F u r V) →L[ℝ]
    Table.Map (Fiber F u r X × Fiber F u r Y) :=
  N.pull h.joined (RoomFor.factor a) h.measurable_joined (RoomFor.measurable_factor a)
    zero_le_one (RoomFor.factor_le a)

def view (z : Fiber F u r Y) : Table.Map (Fiber F u r V) →L[ℝ] Table.Map (Fiber F u r X) :=
  (N.average (N.dirac z)).comp (together h a)

theorem view_apply (z : Fiber F u r Y) (f : Table.Map (Fiber F u r V)) (w : Fiber F u r X) :
    view h a z f w = RoomFor.factor a (w,z) * f (h.joined (w,z)) := by
  rw [view,ContinuousLinearMap.comp_apply,N.average_apply,N.eval_dirac,N.slice_apply,
    together,N.pull_apply]

theorem view_price (z : Fiber F u r Y) (f : Table.Map (Fiber F u r V)) (w : Fiber F u r X) :
    Slot.price F a.val z.val * (Slot.price F a.val w.val * view h a z f w) =
      Slot.price F a.val (h.joined (w,z)).val * f (h.joined (w,z)) := by
  rw [view_apply,mul_left_comm (Slot.price F a.val z.val),← mul_assoc,← mul_assoc,
    RoomFor.factor,mul_div_cancel₀ _ (mul_ne_zero (price_pos ..).ne' (price_pos ..).ne')]
  rfl

variable {a h} {f : Table.Map (Fiber F u r V)}

theorem view_eq (h : RoomFor r u u u X Y V) (hf : Stack.Symmetric a f)
    (w : Fiber F u r X) (z : Fiber F u r Y) (v : Fiber F u r V)
    (he : nodes v.val = nodes w.val ∪ nodes z.val) :
    Slot.price F a.val v.val * f v =
      Slot.price F a.val z.val * (Slot.price F a.val w.val * view h a z f w) := by
  rw [view_price]
  exact hf _ _ (he.trans (nodes_join ..).symm)

theorem view_swap (h : RoomFor r u u u X Y V) (hf : Stack.Symmetric a f)
    (w : Fiber F u r X) (z : Fiber F u r Y) :
    view h a z f w = view h.swap a w f z := by
  have he := view_eq h.swap hf z w (h.joined (w,z))
    ((nodes_join ..).trans (union_comm ..))
  apply mul_left_cancel₀ (price_pos F a.val z.val).ne'
  apply mul_left_cancel₀ (price_pos F a.val w.val).ne'
  rw [mul_left_comm (Slot.price F a.val w.val),view_price,he]

theorem view_enlarge (h : RoomFor r u u u X Y V) (h' : RoomFor r u u u L Y V)
    (hx : X ⊆ L) (w : Fiber F u r X) (z : Fiber F u r Y) :
    view h' a z f (enlarge hx w) = view h a z f w := by
  rw [view_apply,view_apply]
  rfl

theorem view_symmetric (h : RoomFor r u u u X Y V) (hf : Stack.Symmetric a f)
    (z : Fiber F u r Y) : Stack.Symmetric a (view h a z f) := by
  intro w w' he
  apply mul_left_cancel₀ (price_pos F a.val z.val).ne'
  rw [view_price,view_price]
  exact hf _ _ ((nodes_join ..).trans ((congrArg (· ∪ nodes z.val) he).trans
    (nodes_join ..).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
