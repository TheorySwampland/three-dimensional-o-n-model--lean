module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Recipe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Tight

/-! Embed an entire marked row, retaining the original set of visited positions and the exact price of every old graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

def mark (w : Mark G u₁ r X) : Mark G u r X :=
  (w.1,wide hu w.2)

theorem measurable_mark : Measurable (mark (G := G) (r := r) (X := X) hu) :=
  measurable_fst.prodMk ((measurable_wide hu).comp measurable_snd)

def enter (G : Frame κ) (r : ℝ) (X : Finset Site) (hu : u₁ ≤ u) :
    N (Mark G u₁ r X) →L[ℝ] N (Mark G u r X) :=
  N.reindex (mark hu) (measurable_mark hu)

def Corresponds (hu : u₁ ≤ u) (D : Bare G u₁ r X η θ B₁) (Q : Bare G u r X η θ B) :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    Q.run a i (wide hu w) = N.reindex (insert hu) (measurable_insert hu) (D.run a i w)

variable {hu}

theorem Corresponds.visit (h : Corresponds hu D Q) {a : Wide}
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (i : ℕ) (w : Mark G u₁ r X) :
    Q.visit a i (mark hu w) = enter G r X hu (D.visit a i w) := by
  rw [Bare.visit,Bare.visit,enter]
  change N.reindex _ _ (Q.run a i (wide hu w.2)) = _
  rw [h a ha hb i w.2,N.reindex_comp,N.reindex_comp]
  rfl

theorem pass (D : Bare G u₁ r X η θ B₁) (Q : Bare G u r X η θ B)
    (hu : u₁ ≤ u) (n : ℕ) (x : N (Mark G u₁ r X)) :
    Q.pass n (enter G r X hu x) = enter G r X hu (D.pass n x) := by
  refine N.ext fun f => ?_
  rw [Bare.pass,N.eval_push,enter,N.eval_reindex,N.eval_reindex,Bare.pass,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

theorem project_enter (hu : u₁ ≤ u) (x : N (Mark G u₁ r X)) :
    project G u r X (enter G r X hu x) = includeCell G r hu Subset.rfl
      (project G u₁ r X x) := by
  refine N.ext fun f => ?_
  rw [project,N.eval_push,enter,N.eval_reindex,includeCell,N.eval_reindex,project,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
