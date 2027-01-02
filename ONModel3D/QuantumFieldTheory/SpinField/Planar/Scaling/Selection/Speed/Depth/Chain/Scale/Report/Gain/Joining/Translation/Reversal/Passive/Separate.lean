module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Split

/-! The ordinary product rule with legal tests gives the corresponding rule for the two empty observers. In particular the untracked label of the second observer creates no extra derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u u u X Y (X ∪ Y)) (D : Bare F u r X η θ B) (E : Bare F u r Y η θ C)
    {K : ℝ} (R : Bare F u r (X ∪ Y) η θ K)
local notation "A₁" => Mark F u r X
local notation "A₂" => Mark F u r Y
set_option maxHeartbeats 500000
open Shield.Frontier.Letter.Activation.Route
open Shield.Frontier.Letter.Activation.Route.Trace (State tracked measurable_tracked erase)
local notation "B₁" => State Empty Unit F u r X
local notation "B₂" => State Empty Unit F u r Y
local notation "B₀" => State Empty Unit F u r (Trace.combinedSet X Y)
variable {h D E R}

theorem Double.separate (s : Double h D E R) :
    Trace.Separate h (ordinary D subset_union_left) (ordinary E subset_union_right)
      (ordinary R Subset.rfl) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro a ha hb i f hf w z _ ht hn
    rw [run_paint,run_paint,paint_eval,paint_eval]
    exact s.symmetric a ha hb i _ (legal_narrow hf) (erase w) (erase z) ht hn
  intro a ha hb i f hf w z
  rw [run_paint,run_paint,run_paint,paint_eval,erase_join,left_point,right_point]
  exact s.insert a ha hb i _ (legal_narrow hf) (erase w) (erase_le w) (erase z) (erase_le z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
