module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Layout
import Mathlib.Analysis.Analytic.Constructions

/-! Register the complete word strictly inside its parent. Changing the target aperture does not affect the normal functional on the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Grading mesh_pos)
open Network.Flow.Slot (scale Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open Acceleration.Support (Space toSingle)
open Acceleration.Start (includeCell drop)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ) (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect)
    (θ : Wide) (Y : A → Mass F u)
local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 850000

def packed (w : Word A m) : Space F (r*inside m u) r {0} :=
  toSingle r ((innerLayout ℓ D hu (indices m).toEmbedding).product θ hp hu
    (fun i => Y (w (indices m i))))

theorem include_packed (w : Word A m) :
    includeCell F r (packed_lt (F := F) (m := m) ℓ hu).le (Finset.Subset.refl {0})
      (packed ℓ D hu hp θ Y w) = word ℓ D hu hp θ Y w := by
  refine N.ext fun f => ?_
  let d := N.tensor (Slot.Local F u) (box m).card (fun i => Y (w (indices m i)))
  let e := (indices m).toEmbedding
  change N.eval _ (includeCell F r _ _ (toSingle r
    ((innerLayout ℓ D hu e).move θ hp hu d))) f =
    N.eval _ (toSingle r ((layout ℓ D hu e).move θ hp hu d)) f
  rw [includeCell,N.eval_reindex,toSingle,N.eval_reindex,toSingle,N.eval_reindex,
    Letter.Period.Magnetic.Placement.Layout.move,N.eval_push,
    Letter.Period.Magnetic.Placement.Layout.move,N.eval_push]
  refine congrArg (N.eval _ d) (Table.ext fun x => ?_)
  rw [N.pull_apply,N.pull_apply,N.pre_apply,N.pre_apply,N.pre_apply]
  rfl

theorem analytic_packed {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {t : B}
    {Z : B → A → Mass F u} (hZ : ∀ a, AnalyticAt ℝ (fun x => Z x a) t)
    (w : Word A m) :
    AnalyticAt ℝ (fun x => packed ℓ D hu hp θ (Z x) w) t := by
  have he := (innerLayout ℓ D hu (indices m).toEmbedding).analytic_product θ hp hu
    (fun i => hZ (w (indices m i)))
  exact ((toSingle r).analyticAt _).comp he

set_option maxHeartbeats 1400000 in
theorem packed_analytic [Fintype A] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {t : B} {Z : B → A → Mass F u} (hZ : AnalyticAt ℝ Z t) :
    AnalyticAt ℝ (fun x => packed ℓ D hu hp θ (Z x)) t := by
  have he (a : A) : AnalyticAt ℝ (fun x => Z x a) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => Mass F u) a).analyticAt _).comp hZ
  exact AnalyticAt.pi (fun w => analytic_packed ℓ D hu hp θ (Z := Z) he w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
