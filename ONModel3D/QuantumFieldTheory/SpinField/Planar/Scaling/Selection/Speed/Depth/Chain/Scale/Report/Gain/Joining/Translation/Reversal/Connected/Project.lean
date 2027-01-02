module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Label

/-! The projected bare coefficient is the same ordinary tagged graph, after forgetting the private label. -/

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
open Activation.Record (activation part)
open Acceleration.Start (includeCell drop)
open Translation.Reversal.Direct.Stack (erased)
variable {v : ℝ}

def graphs : N (State I Z F u r X) →L[ℝ] Space F u r X :=
  N.reindex (fun w => w.2.2) (measurable_snd.comp measurable_snd)

theorem project_part (x : N (Mark F u r X)) :
    Precision.Seed.project F u r X x =
      N.reindex Prod.snd measurable_snd (part Prod.fst measurable_fst X x) := by
  apply N.ext
  intro f
  rw [Precision.Seed.project,N.eval_push,N.eval_reindex,part,N.eval_push]
  exact congrArg _ (Table.ext fun w => by
    rw [N.pull_apply,N.pull_apply,id_eq,N.pre_apply]; rfl)

theorem projected [Fintype Z] (P : Kernels Empty Z F u r X η θ B C K)
    {B₁ : ℝ} (D : Bare F u r X η θ B₁)
    (h : ∀ S (a : Wide), η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
      (P.ordinary S).run a i w = D.run a i w) (hd : D.Natural)
    (x : ℕ → N (State Empty Z F u r X)) (n : ℕ) :
    Precision.Seed.project F u r X
        ((marked D).reverse (fun l => N.reindex erase measurable_erase (x l)) n) =
      graphs ((shrink P (Subset.rfl : X ⊆ X)).activation x tracked measurable_tracked X n) := by
  have he := (erase_scope P D h).project (x := fun l => N.reindex erase measurable_erase (x l))
    (y := x) (fun _ _ _ => N.eval_reindex ..) (marked_closed D hd) (shrink_closed _ _)
    measurable_fst measurable_tracked n
  rw [activation] at he
  rw [project_part,he]
  apply N.ext
  intro f
  rw [graphs,N.eval_reindex,N.eval_reindex,N.eval_reindex]
  exact congrArg _ (Table.ext fun _ => by rw [N.pre_apply,N.pre_apply,N.pre_apply]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
