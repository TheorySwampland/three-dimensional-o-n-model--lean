module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Start

/-! The initialization of each two-region history agrees at every degree with the certified ordinary convolution. -/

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
variable {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r Y)}
    {U : ℕ → N (Mark F u r (X ∪ Y))}

theorem Joins.painted (h₀ : Joins h θ P Q U) :
    Trace.Glued h θ (fun i => paint (P i)) (fun i => paint (Q i)) (fun i => paint (U i)) := by
  intro l f hf
  rw [paint_eval,h₀ l _ (legal_narrow hf)]
  exact sum_congr rfl fun i _ => (dual_pair h θ f (P i) (Q (l-i))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
