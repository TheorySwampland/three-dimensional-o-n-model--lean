module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Relocation

/-! Translate the recorded set even on intermediate marked graphs.
Completion is tested on the translated set and support together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

def relabel (e : Register.shift z X = Y) (w : Mark F u r X) : Mark F u r Y :=
  (Register.shift z w.1,slide e w.2)

theorem measurable_relabel (e : Register.shift z X = Y) :
    Measurable (relabel (F := F) (u := u) (r := r) e) :=
  ((measurable_of_countable (Register.shift z)).comp measurable_fst).prodMk
    ((measurable_slide e).comp measurable_snd)

def transmit (e : Register.shift z X = Y) : N (Mark F u r X) →L[ℝ] N (Mark F u r Y) :=
  N.reindex (relabel e) (measurable_relabel e)

theorem stamp_slide (e : Register.shift z X = Y) {U V : Finset Site}
    (f : Register.shift z U = V) (μ : Space F u r X) :
    stamp F u r Y V (displace e μ) = transmit e (stamp F u r X U μ) := by
  subst V
  apply N.ext
  intro g
  simp only [stamp,displace,transmit,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Table.ext fun w => by simp only [N.pre_apply,relabel])

theorem relabel_complete (e : Register.shift z X = Y) (w : Mark F u r X) :
    completeTag (relabel e w) = completeTag w := by
  subst Y
  simp only [completeTag,relabel,(Register.shift_injective z).eq_iff]

theorem project_slide (e : Register.shift z X = Y) (μ : N (Mark F u r X)) :
    project F u r Y (transmit e μ) = displace e (project F u r X μ) := by
  apply N.ext
  intro f
  simp only [project,displace,transmit,N.eval_push,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Table.ext fun w => by
    simp only [N.pre_apply,N.pull_apply,relabel_complete]
    rfl)

theorem Bare.track_slide (e : Register.shift z X = Y) (U : Finset Site)
    (w : Site × Fiber F u r X) :
    Bare.track (Register.shift z U) (Bare.position e w) = relabel e (Bare.track U w) :=
  Prod.ext (Bare.track_position e U w) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
