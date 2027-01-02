module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Price

/-! The physical conditions are imposed on single diagrams. Only the aggregate of the two signed insertions is prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Circuit.Board (RoomFor)
open Mark.Tree (nodes)
open scoped Classical
variable {κ I Z J B : Type} {F : Frame κ} {u r : ℝ} {X Y W : Finset Site}
    (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
local notation "Left" => State I Z F u r X
local notation "Right" => State J B F u r Y
local notation "Both" => State I Z F u r (combinedSet X Y)
open Acceleration.Start (Channel damp price_damp width_lower width_upper width_zero)
open Slot (price price_pos)
open Activation.Record.Union (tensor parallel split idle combine rate rows rows_run rows_push)
variable {η θ : Wide} {D₀ D₁ D₂ : ℝ} {k n p q : ℕ}
    (D : Record F (State I Z F u r X) η θ D₀ W)
    (E : Record F (State J B F u r Y) η θ D₁ W)
    (R : Record F (State I Z F u r (X ∪ Y)) η θ D₂ W)
set_option maxHeartbeats 400000

structure Separate : Prop where
  left : ∀ x, D.graph x = x.2.2.val
  right : ∀ y, E.graph y = y.2.2.val
  joined : ∀ z, R.graph z = z.2.2.val
  symmetric : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (f : Table.Map Both),
    Trace.symmetric a f → ∀ x y : Both, x.1 = y.1 → tracked x = tracked y →
      nodes x.2.2.val = nodes y.2.2.val →
      Slot.price F a.val x.2.2.val * N.eval _ (R.run a i x) f =
        Slot.price F a.val y.2.2.val * N.eval _ (R.run a i y) f
  insert : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (f : Table.Map Both),
    Trace.symmetric a f → ∀ x : Left, ∀ y : Right,
      N.eval _ (N.product (D.run a i x) (N.dirac y)) (dual h a f) +
      N.eval _ (N.product (N.dirac x) (E.run a i y)) (dual h a f) =
      RoomFor.factor a (x.2.2,y.2.2) * N.eval _ (R.run a i (assemble h (x,y))) f

variable {D E R h} (s : Separate h D E R)
include s in
theorem Separate.run (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (i : ℕ)
    {f : Table.Map Both} (hf : Trace.symmetric a f) (w : Left × Right) :
    N.eval _ (split D E a a i w) (dual h a f) =
      chargeAt a w * N.eval _ (R.run a i (assemble h w)) f := by
  rw [split,map_add,_root_.add_apply]
  exact s.insert a ha hb i f hf w.1 w.2

include s in
theorem Separate.rate (hk : k < n) (w : Left × Right) :
    Record.Union.rate D E n w * chargeAt (R.level n (k+1)) w =
      chargeAt (R.level n k) w * damp F (R.loss n) (R.graph (assemble h w)) := by
  rw [Record.Union.rate,s.left,s.right,s.joined]
  exact chargeAt_damp h _ _ (R.level_step hk) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
