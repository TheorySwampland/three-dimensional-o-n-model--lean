module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.ExpansionRoom

/-! Record the active product law for every subword of the same finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Shield.Frontier.Letter.Activation.Record
open Passive (Double Compatible)
variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : Wide} {B : ℝ} (D : ∀ X, Bare F u r X η θ B)
    (S : Start.Source F u r θ E) (e : E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ)

set_option maxHeartbeats 1200000

def piecesOf {T : Finset Site} (x : ↥T → A) (X : Finset Site) (hx : X ⊆ T) :=
  activity (D X) S J U W t e (subword hx x)

variable {H δ : ℝ} {m n : ℕ} {T : Finset Site}

def broad (x : ↥T → A) (hu : u ≤ v) (X : Finset Site) (hx : X ⊆ T) :=
  window hu (piecesOf D S e J U W t x X hx)

theorem pieces_split {q : ℝ} (g : Cluster.Scheme F q r H δ m n)
    (x : ↥T → A) (hu : u ≤ r*(1/2+δ))
    (hc : ∀ X Y, ∀ ha : (Register.lattice H).Apart X Y,
      Double (smaller (Precision.Circuit.Board.active_room g ha) hu hu le_rfl le_rfl) (D X) (D Y) (D (X ∪ Y)))
    (hn : ∀ Z, (D Z).Natural) (ht : t ≠ 0)
    (hs : ∀ (Z : Finset Site) (c : ↥Z → A), Summable fun n => ‖t^n • localRows D S e J U W t Z c n‖) :
    Splits g η (broad D S e J U W t x hu) := by
  intro X Y hX hY ha
  have hd : Disjoint X Y := disjoint_left.mpr fun i hi hj =>
    ha i hi i hj ((Register.lattice H).self i)
  refine window_active (smaller (Precision.Circuit.Board.active_room g ha) hu hu le_rfl le_rfl)
    (Precision.Circuit.Board.active_room g ha) hu ?_
  exact active_product D S e J U W t hd (hc _ _ ha) hn ht
    (subword (union_subset hX hY) x) hs

theorem pieces_empty (x : ↥T → A) (hu : u ≤ v)
    (hq : Shield.Frontier.Letter.Activation.Route.Trace.Quiet (Shield.Frontier.Letter.Activation.Record.marked (D ∅)) (nullMark F u r))
    (ht : t ≠ 0) :
    Direct.Stack.Same η (broad D S e J U W t x hu ∅ (empty_subset T))
      (Support.point η (Support.unit F v r ∅)) := by
  rw [broad,piecesOf,null_activity _ _ _ _ _ _ _ _ hq ht,window_point]
  exact Direct.Stack.Same.refl _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
