module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Extract

/-! A physical split of each insertion and a tested convolution at degree zero suffice for a tested convolution of all reverse coefficients. -/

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

theorem Separate.reverse (s : Separate h D E R) (hd : D.closed) (he : E.closed)
    (h₀ : Glued h θ x y z) :
    Glued h η (D.reverse x) (E.reverse y) (R.reverse z) := by
  intro m f hf
  have hh := (s.follows hd he m).final_factor
    (P := D.history x m) (Q := E.history y m) (Y := R.history z m)
    (fun l _ => history_follows D x m l)
    (fun l _ => history_follows E y m l)
    (fun l _ => history_follows R z m l)
    (fun l _ => h₀.start D E R m l)
    (s.preserves m f) (fun k _ => s.exit m k hf) 1 (le_rfl : m ≤ m)
  rw [extracts,series] at hh
  refine hh.trans (sum_congr rfl fun i hi => ?_)
  have hi' := mem_range.mp hi
  dsimp only
  rw [recovered_part D x hd (by omega : i ≤ m),
    recovered_part E y he (Nat.sub_le m i)]
  exact combine_eval h η f (N.product (D.reverse x i) (E.reverse y (m-i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
