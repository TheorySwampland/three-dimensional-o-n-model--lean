module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Point

/-! A scalar drift leaves every old carrier unchanged and tests the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark valid)
open scoped Classical
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}
open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (Setup result)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)
variable {hv : X ⊆ V} {hw : X ⊆ W}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}
    {T : Tuning κ} {c t : ℝ} {l : ℕ}
open scoped NNReal
variable {s : ℝ≥0}

theorem retain_drift {L : ℝ → ℝ} (e : VectorSeries.Series L K s t)
    (hθ : η.val < θ.val) (hK : 1 ≤ K) :
    Retains hv hw (Drift.bare F u r V e hθ hK) (Drift.bare F u r W e hθ hK) := by
  intro a j w f g he
  change N.eval _ ((Drift.point F u r V (e.bound j)).row.run _) _ =
    N.eval _ ((Drift.point F u r W (e.bound j)).row.run _) _
  rw [Drift.point_eval,Drift.point_eval,Drift.sum,Drift.sum]
  refine congrArg (e.z j * ·) (sum_congr rfl fun i _ => ?_)
  by_cases hi : IsPoint w.val i
  · have hiv : IsPoint (enlarge hv w).val i := hi
    have hiw : IsPoint (enlarge hw w).val i := hi
    rw [ite_eq_left hiv,ite_eq_left hiw]
    exact he _ _ w
  have hiv : ¬IsPoint (enlarge hv w).val i := hi
  have hiw : ¬IsPoint (enlarge hw w).val i := hi
  rw [ite_eq_right hiv,ite_eq_right hiw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
