module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Project

/-! The unmarked recipe is the sector of tagged graphs supported on their visited sites. This comparison keeps the token at each derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (marked marked_closed)
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide}
set_option maxHeartbeats 500000
open Acceleration.Start (Token tag chart select deposit)
open Precision.Seed (embed mark measurable_mark project project_embed)
open Activation.Record (Scope Inside tokens unmarked_closed)
variable (D : Bare F u r X η θ B)

theorem token_scope (hd : D.Located) :
    Scope (marked D) (tokens D.unmarked) Prod.fst tag mark X where
  measurable := measurable_mark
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
  run a _ _ i f _ w := by
    change N.eval _ (D.visit a i (mark w)) f = _
    rw [D.agrees hd,embed,N.eval_reindex]
    rfl

theorem reverse_token (hd : D.Located) (hn : D.Natural) (x : ℕ → N (Token F u r X))
    (n : ℕ) :
    project F u r X ((marked D).reverse (fun l => embed F u r X (x l)) n) =
    select F u r X ((tokens D.unmarked).reverse x n) := by
  have he := (token_scope D hd).compatible (x := fun l => embed F u r X (x l)) (y := x)
    (fun _ _ _ => N.eval_reindex ..) (marked_closed D hn) (unmarked_closed D hn hd) n
  rw [← project_embed]
  apply N.ext
  intro f
  rw [project,N.eval_push,N.eval_push,he]
  · rw [embed,N.eval_reindex]
  intro w hw
  have h : w.1 ≠ X := fun e => hw e.subset
  rw [N.pull_apply,Precision.Seed.completeTag,ite_eq_right h,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
