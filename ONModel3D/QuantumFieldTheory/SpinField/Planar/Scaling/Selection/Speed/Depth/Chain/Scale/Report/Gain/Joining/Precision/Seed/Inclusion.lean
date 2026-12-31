module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Mark

/-! Unmarked inputs were supported on the visited set itself.
After forgetting this extra restriction the exact readout
is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (select full grade)

def mark (w : Token F u r X) : Mark F u r X := (tag w,chart w)

theorem measurable_mark : Measurable (mark (F := F) (u := u) (r := r) (X := X)) :=
  measurable_tag.prodMk measurable_chart

def embed (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    N (Token F u r X) →L[ℝ] N (Mark F u r X) :=
  N.reindex mark measurable_mark

theorem embed_bound : ‖embed F u r X‖ ≤ 1 := N.norm_reindex_le _ _

theorem embed_mem {μ : N (Token F u r X)} (hm : μ ∈ grade F u r X l) :
    embed F u r X μ ∈ flag F u r X l := by
  intro f hf
  rw [embed,N.eval_reindex]
  refine hm _ fun w hw => ?_
  rw [N.pre_apply]
  exact hf (mark w) hw

theorem project_embed (μ : N (Token F u r X)) :
    project F u r X (embed F u r X μ) = select F u r X μ := by
  apply N.ext
  intro f
  rw [project,N.eval_push,embed,N.eval_reindex,select,N.eval_push]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun w => ?_
  rw [N.pre_apply,N.pull_apply,N.pull_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
