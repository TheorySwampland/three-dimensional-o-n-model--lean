module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Choose

/-! The readdressed kernel has the same bound and price law. Every valid or invalid input tag yields the original visited state exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Calibration.Parent.Seed
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {η θ : Wide}
    (D : Bare F u r X η θ B)

def balanced : Bare F u r X η θ B where
  run a i w := spread X (D.run a i w)
  one := D.one
  room := D.room
  test a i f := by
    simp_rw [spread_eval]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ => D.test a i _)
  cost a ha hb i w := (spread_cost X _).trans (D.cost a ha hb i w)

theorem balanced_natural (hd : D.Natural) : D.balanced.Natural := by
  intro a b ha hab hb i w
  change reprice F u r X Site hab (spread X (D.run b i w)) =
    _ • spread X (D.run a i w)
  rw [← spread_scale,← hd a b ha hab hb i w]
  apply N.ext
  intro f
  rw [reprice,N.eval_push,spread_eval,spread_eval]
  refine congrArg (_ * ·) (sum_congr rfl fun k _ => ?_)
  rw [N.eval_push]
  refine congrArg (N.eval _ _) (Table.ext fun p => ?_)
  rw [directed_at,N.pull_apply,N.pull_apply,id_eq,id_eq,directed_at]

theorem redirected {k : Site} (hk : k ∈ Shell.shell X) (S : Finset Site) (p : Site × Fiber F u r X) :
    track S (redirect X k p) = track S p := by
  by_cases hx : p.1 ∈ X
  · simp only [redirect,ite_eq_left hx]
  simp only [track,redirect,ite_eq_right hx,ite_eq_right (Shell.outside hk)]

theorem balanced_visit (a : Wide) (i : ℕ) (w : Mark F u r X) :
    D.balanced.visit a i w = D.visit a i w := by
  apply N.ext
  intro f
  rw [visit,visit,N.eval_reindex,N.eval_reindex,balanced,spread_eval]
  have he (k : Site) (hk : k ∈ Shell.shell X) :
      directed X k (N.pre (track (F := F) (u := u) (r := r) (X := X) w.1)
        (measurable_track w.1) f) = N.pre (track w.1) (measurable_track w.1) f := by
    refine Table.ext fun p => ?_
    rw [directed,N.pre_apply,N.pre_apply,redirected hk,N.pre_apply]
  rw [sum_congr rfl (fun k hk => congrArg (N.eval _ (D.run a i w.2)) (he k hk)),
    sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (Shell.weight X).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
