module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Project

/-! The passive empty-alphabet presentation has the same projected graph as the original bare history for any initial measure, including an arbitrarily large initial tag. -/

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

open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Route.Trace (State tracked measurable_tracked erase measurable_erase)
variable (D : Bare F u r X η θ B) (hv : X ⊆ V)
local notation "Thin" => Mark F u r X
local notation "WideState" => State Empty Unit F u r X
set_option maxHeartbeats 500000
open Shield.Frontier.Letter.Activation.Route
open Shield.Frontier.Letter.Activation.Record (Scope Equivalent)
open Shield.Frontier.Letter.Activation.Route.Trace (symmetric)

open Shield.Frontier.Letter.Activation.Record (activation)
open Shield.Frontier.Letter.Activation.Route.Trace (project_part graphs)

theorem paint_scope :
    Scope (Record.marked D) (ordinary D hv) Prod.fst tracked erase X where
  measurable := measurable_erase
  graph _ := rfl
  position _ := rfl
  outside a _ _ i f hf w hw := by
    change N.eval _ (D.visit a i w) f = 0
    rw [Bare.visit,N.eval_reindex]
    refine (congrArg _ (show N.pre (Bare.track w.1) (Bare.measurable_track w.1) f = 0 from
      Table.ext fun y => ?_)).trans (map_zero _)
    rw [N.pre_apply]
    apply hf
    rw [Bare.track]
    split
    · exact fun hy => hw ((subset_insert ..).trans hy)
    exact hw
  run a _ _ i f hf w := by
    rw [run_paint]
    exact paint_equivalent _ f hf

theorem paint_graph (hd : D.Natural) (P : ℕ → N Thin) (n : ℕ) :
    Precision.Seed.project F u r X ((Record.marked D).reverse P n) =
      graphs ((ordinary D hv).activation (fun i => paint (P i)) tracked measurable_tracked X n) := by
  have he := (paint_scope D hv).project (x := P) (y := fun i => paint (P i))
    (fun _ => paint_equivalent _) (marked_closed D hd) (ordinary_closed D hv hd)
    measurable_fst measurable_tracked n
  rw [activation] at he
  rw [project_part,he]
  apply N.ext
  intro f
  rw [graphs,N.eval_reindex,N.eval_reindex,N.eval_reindex]
  exact congrArg _ (Table.ext fun _ => by rw [N.pre_apply,N.pre_apply,N.pre_apply]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
