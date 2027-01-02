module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Thread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Law

/-! The compensating charge and the observed physical insertion implement the two-component product rule at each common subdivision. -/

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
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable {D E R h} (s : Separate h D E R)
include s

theorem Separate.follows (hd : D.closed) (he : E.closed) (n : ℕ) :
    Precision.Shuffle.Tested n (D.operation n) (E.operation n) (R.operation n)
      (thread h D E R n) (atTest R n) := by
  have ha := Record.Union.compatible D E hd he n
  refine ⟨fun k hk => s.pass hk,fun k hk => s.step hk,?_,?_,?_⟩
  · rintro p q hk _ ⟨f,hf,rfl⟩ x y
    rw [thread_apply,ha.left p q hk,thread_apply,show p+1+q = p+q+1 by omega]
    exact s.idle hk (Record.Union.combine D E n p q x y) f
  · rintro p q hk _ ⟨f,hf,rfl⟩ x y
    rw [thread_apply,ha.right p q hk,thread_apply,← Nat.add_assoc]
    exact s.idle hk (Record.Union.combine D E n p q x y) f
  rintro p q hk i _ ⟨f,hf,rfl⟩ x y
  rw [← map_add,thread_apply,thread_apply,thread_apply,show p+1+q = p+q+1 by omega,← Nat.add_assoc p q 1,
    ← map_add,ha.insert p q hk]
  exact s.pair hk i (Record.Union.combine D E n p q x y) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
