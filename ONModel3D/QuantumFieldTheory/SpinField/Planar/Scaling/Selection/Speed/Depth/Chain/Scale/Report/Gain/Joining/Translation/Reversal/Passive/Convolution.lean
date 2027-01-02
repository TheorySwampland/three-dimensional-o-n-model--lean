module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Together

/-! For two evolving disjoint graphs the ordinary projected coefficients form a convolution on symmetric tests. Neither carrier nor tensor is quotiented at the measure level. -/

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

open Precision.Seed (project)
theorem Double.project_reverse (s : Double h D E R) (hd : D.Natural) (he : E.Natural)
    (hr : R.Natural) (hdj : Disjoint X Y) (h₀ : Joins h θ P Q U) (n : ℕ) :
    Direct.Stack.Same η
      (Precision.Seed.project F u r (X ∪ Y) ((Record.marked R).reverse U n))
      (∑ i ∈ range (n+1),
        h.glue η (Precision.Seed.project F u r X ((Record.marked D).reverse P i))
          (Precision.Seed.project F u r Y ((Record.marked E).reverse Q (n-i)))) := by
  simp only [paint_graph R Subset.rfl hr,paint_graph D (subset_union_left : X ⊆ X ∪ Y) hd,
    paint_graph E (subset_union_right : Y ⊆ X ∪ Y) he]
  exact s.separate.graphs (ordinary_closed D _ hd) (ordinary_closed E _ he)
    hdj h₀.painted n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
