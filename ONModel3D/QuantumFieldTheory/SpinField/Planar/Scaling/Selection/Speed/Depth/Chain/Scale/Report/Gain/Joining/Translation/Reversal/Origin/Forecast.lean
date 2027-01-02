module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Total

/-! Evaluate the entire forward table against the complete inverse history. This identity does not identify a hard cutoff evolution with the measured field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

def forecast (T : Reading W) (η : Wide) (t : ℝ) := ∑' n, t^n • T η n

theorem forecast_eval (ht : Summable fun n => ‖t^n • T η n‖) (y : N W) :
    N.eval _ y (forecast T η t) = series T η y t := by
  have h : HasSum (fun n => N.eval _ y (T η n) * t^n) (N.eval _ y (forecast T η t)) := by
    refine (ht.of_norm.hasSum.mapL (N.eval _ y)).congr_fun fun n => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
  exact h.tsum_eq.symm

theorem forecast_gathered (hd : D.closed) (hs : D.Scaled T) (hv : D.Velocity T)
    (hx : HasSum (fun n => t^n * N.eval _ (x n) (T θ 0)) z)
    (hr : Summable fun n => ‖t^n • D.reverse x n‖)
    (ht : Summable fun n => ‖t^n • T η n‖) :
    z = N.eval _ (D.gathered x t) (forecast T η t) := by
  have h := gather_measured (α := 1) hd hs hv hx hr ht (forecast T η t)
    (fun y => by rw [continuation_real,forecast_eval ht,one_mul])
  rw [one_mul] at h
  exact Complex.ofReal_injective h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
