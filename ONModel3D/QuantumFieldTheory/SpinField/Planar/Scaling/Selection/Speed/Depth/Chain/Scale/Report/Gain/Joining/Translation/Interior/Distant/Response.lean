module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Distant.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Match

/-! Evaluate the entire isolated word branch with its untouched private input. All perturbative powers remain in the physical graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (localAtoms wordSlope row unmarkedGraph)
open Shield.Zoom (Columns)
open Translation (Tilt)
open scoped Classical Topology

variable {κ I Z A : Type} {F : Frame κ} {u r B C K B₁ C₁ K₁ : ℝ}
    {X Y M U V : Finset Site} {η b θ : Wide}
    (z : Z)

set_option maxHeartbeats 900000

variable [Fintype I] [DecidableEq I] [Fintype Z]
    {P : Kernels I Z F u r X η θ B C K} {Q : Kernels Empty Z F u r X η θ B₁ C₁ K₁}

open Activation.Record (narrower nest_activation)
variable [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ)
    (P₀ : Kernels I Z F u r T.zone η θ B C K)
    (Q₀ : Kernels Empty Z F u r T.zone η θ B₁ C₁ K₁)
    (hx : X ⊆ T.zone) (ha : η.val < b.val) (hb : b.val < θ.val)
    (hp : Activation.Record.Scope (record P₀) (shrink P (Subset.rfl : X ⊆ X))
      tracked tracked (nest hx) X)
    (hq : Activation.Record.Scope (record Q₀) (shrink Q (Subset.rfl : X ⊆ X))
      tracked tracked (nest hx) X)

open Translation.Reversal.Direct.Stack (Same Symmetric erased)
open Acceleration.Start (includeCell damp)

def frozen (I : Type) (z : Z) (w : Label.State Empty Z F u r X) : Label.State I Z F u r X :=
  (Label.start z,w.2)

omit [Fintype A] [MeasurableSpace A] [Nonempty A] [Fintype Z] [DecidableEq I] [Fintype I] in
theorem measurable_frozen (I : Type) :
    Measurable (frozen (F := F) (u := u) (r := r) (X := X) I z) :=
  measurable_const.prodMk measurable_snd

include hp hq in
theorem Idle.unmarked (h : Idle P Q) (hm : Disjoint X M) (t : ℝ)
    (hs : Summable fun n => ‖t^n • row T b₀ z Q₀ ha hb T.zone t X n‖) :
    unmarkedGraph T b₀ z P₀ ha hb (T.zone \ M) t X =
      N.reindex (frozen I z) (measurable_frozen z I) (unmarkedGraph T b₀ z Q₀ ha hb T.zone t X) := by
  have hf := hs.of_norm.hasSum.mapL (N.reindex (fill I z) (measurable_fill z I))
  simp only [map_smul] at hf
  simp only [unmarkedGraph,h.row_eq z T b₀ P₀ Q₀ hx ha hb hp hq hm t,hf.tsum_eq,
    N.reindex_comp]
  rfl

variable {v : ℝ} (hv : u ≤ v)
    (R : Table.Map (Label.State I Z F u r T.zone))
    (S : Table.Map (Fiber F v r T.zone))

include hp hq in
theorem Idle.evaluate (h : Idle P Q) (hm : Disjoint X M) (t : ℝ)
    (hs : Summable fun n => ‖t^n • row T b₀ z Q₀ ha hb T.zone t X n‖)
    {y : Space F v r X}
    (hx₀ : Same η (erased η ha.le hv (unmarkedGraph T b₀ z Q₀ ha hb T.zone t X))
      (includeCell F r le_rfl hx y))
    (hS : Symmetric η S)
    (hR : ∀ w : Fiber F u r T.zone, R (Label.start z,w) =
      damp F (b.val-η.val) w.val * S ⟨w.val,w.property.enlarge hv Subset.rfl⟩) :
    N.eval _ (unmarkedGraph T b₀ z P₀ ha hb (T.zone \ M) t X) R =
      N.eval _ (includeCell F r le_rfl hx y) S := by
  rw [h.unmarked z T b₀ P₀ Q₀ hx ha hb hp hq hm t hs,← hx₀ S hS,erased,
    includeCell,Acceleration.Start.drop,N.eval_reindex,N.eval_reindex,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ _) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply,N.pull_apply,N.pre_apply]
  exact hR w.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant
end
