module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Label

/-! Changing the bookkeeping label commutes with the genuine graph price at all intermediate widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Calibration.Parent.Seed
open Shield.Frontier.Letter.Activation.Route.Trace (Small SilentAt)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {η θ : Wide}
    (D : Bare F u r X η θ B)

theorem quiet_natural (hd : D.Natural) : D.quiet.Natural := by
  intro a b ha hab hb i w
  change reprice F u r X Site hab (Shell.average X (D.run b i w)) =
    _ • Shell.average X (D.run a i w)
  rw [← Shell.scalar,← hd a b ha hab hb i w]
  apply N.ext
  intro f
  rw [reprice,N.eval_push,Shell.evaluate,Shell.evaluate]
  refine congrArg (_ * ·) (sum_congr rfl fun z _ => ?_)
  rw [N.eval_push]
  refine congrArg (N.eval _ _) (Table.ext fun p => ?_)
  rw [Shell.atSite_apply,N.pull_apply,N.pull_apply,id_eq,id_eq,Shell.atSite_apply]

theorem quiet_forget (a : Wide) (i : ℕ) (w : Fiber F u r X) (f : Table.Map (Fiber F u r X)) :
    N.eval _ (D.quiet.run a i w) (N.pre Prod.snd measurable_snd f) =
    N.eval _ (D.run a i w) (N.pre Prod.snd measurable_snd f) :=
  Shell.same X _ _ _ fun _ _ _ => by rw [N.pre_apply,N.pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
