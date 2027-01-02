module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Forecast

/-! Sum the exterior error at fixed real price by subtracting the two convergent diagonal sums. No estimate uniform in the size of the domain is used here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}

theorem evaluated (hr : Summable fun n => ‖t^n • D.reverse x n‖)
    (ht : Summable fun n => ‖t^n • T η n‖) :
    HasSum (collected T η (D.reverse x) t) (N.eval _ (D.gathered x t) (forecast T η t)) := by
  have hd := summable_pair hr ht
  have hg : HasSum (fun n => t^n * series T η (D.reverse x n) t)
      (N.eval _ (D.gathered x t) (forecast T η t)) := by
    refine (hr.of_norm.hasSum.mapL ((N.eval _).flip (forecast T η t))).congr_fun fun n => ?_
    rw [ContinuousLinearMap.flip_apply,map_smul,_root_.smul_apply,smul_eq_mul,forecast_eval ht]
  rw [← (pair_series hd).unique hg]
  exact pair_diagonal hd

theorem measured (hd : D.closed) (hs : D.Scaled T) (hu : D.Scaled U)
    (hv : Difference D T U)
    (hx : HasSum (fun n => t^n * N.eval _ (x n) (T θ 0)) z)
    (hr : Summable fun n => ‖t^n • D.reverse x n‖)
    (ht : Summable fun n => ‖t^n • T η n‖) :
    HasSum (remainder D U x t) (z - N.eval _ (D.gathered x t) (forecast T η t)) :=
  (hx.sub (evaluated hr ht)).congr_fun fun n => (coefficient hd hs hu hv x t n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
