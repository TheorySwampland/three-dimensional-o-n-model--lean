module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Projection

/-! Disjoint activated components yield the actual convolution at every degree. The surviving state carries the left marks and both full site registers. -/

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
open Precision.Shuffle (splitAt follows coefficient series merge_zero)
variable {D E R h}
    {x : ℕ → N (State I Z F u r X)} {y : ℕ → N (State J B F u r Y)}
    {z : ℕ → N (State I Z F u r (X ∪ Y))}

theorem Separate.activation (s : Separate h D E R) (hd : D.closed) (he : E.closed)
    (hdj : Disjoint X Y) (h₀ : Glued h θ x y z) :
    Glued h η (D.activation x tracked measurable_tracked X)
      (E.activation y tracked measurable_tracked Y)
      (R.activation z tracked measurable_tracked (X ∪ Y)) :=
  Glued.part _ hdj (s.reverse hd he h₀)

theorem Separate.activation_eval (s : Separate h D E R) (hd : D.closed) (he : E.closed)
    (hdj : Disjoint X Y) (h₀ : Glued h θ x y z) (n : ℕ) (f : Table.Map Both)
    (hf : Trace.symmetric η f) :
    N.eval _ (R.activation z tracked measurable_tracked (X ∪ Y) n) f =
      ∑ i ∈ range (n+1), N.eval _
        (N.product (D.activation x tracked measurable_tracked X i)
          (E.activation y tracked measurable_tracked Y (n-i))) (dual h η f) :=
  s.activation hd he hdj h₀ n f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
