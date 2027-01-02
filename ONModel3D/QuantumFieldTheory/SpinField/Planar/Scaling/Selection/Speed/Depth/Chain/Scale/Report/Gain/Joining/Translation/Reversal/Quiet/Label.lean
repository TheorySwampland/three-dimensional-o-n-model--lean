module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice

/-! An operation already confined to the old support keeps the same visited set. Only the bookkeeping label is replaced. -/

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

def quiet : Bare F u r X η θ B where
  run a i w := Shell.average X (D.run a i w)
  one := D.one
  room := D.room
  test a i f := Shell.measurable_average X (D.test a i) f
  cost a ha hb i w := (Shell.cost X _).trans (D.cost a ha hb i w)

theorem quiet_cost (hd : Shield.Frontier.Letter.Activation.Route.Trace.Small Y D) :
    Shield.Frontier.Letter.Activation.Route.Trace.Small Y D.quiet :=
  fun a i w => (Shell.cost X _).trans (hd a i w)

theorem quiet_empty (hd : SilentAt D) : SilentAt D.quiet := by
  intro a ha hb i w hw
  change Shell.average X (D.run a i w) = 0
  rw [hd a ha hb i w hw]
  simp only [Shell.average,map_zero,sum_const_zero,smul_zero]

def keep (S : Finset Site) (p : Site × Fiber F u r X) : Mark F u r X := (S,p.2)

theorem measurable_keep (S : Finset Site) :
    Measurable (keep (F := F) (u := u) (r := r) (X := X) S) :=
  measurable_const.prodMk measurable_snd

theorem quiet_visit (a : Wide) (i : ℕ) (w : Mark F u r X) :
    D.quiet.visit a i w = N.reindex (keep w.1) (measurable_keep w.1) (D.run a i w.2) := by
  apply N.ext
  intro f
  rw [visit,N.eval_reindex,N.eval_reindex]
  refine Shell.same X _ _ _ fun z hz p => ?_
  rw [N.pre_apply,N.pre_apply,track,ite_eq_right (Shell.outside hz)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
