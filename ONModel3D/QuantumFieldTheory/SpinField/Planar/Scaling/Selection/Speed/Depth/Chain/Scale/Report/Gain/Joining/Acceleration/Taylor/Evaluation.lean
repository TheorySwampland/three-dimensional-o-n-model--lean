module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Series
import Mathlib.Tactic.Positivity

/-! An extra bounded sequence records Taylor coefficients of
the moving kernel, separately from the insertion order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Acceleration.Bundle (Sheet get repeatAlong)
open Letter.Period.Magnetic.Recovery.Local
variable {t C : ℝ} {n k : ℕ}


def coordinate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  get (fun _ : ℕ => E) n

theorem coordinate_bound (n : ℕ) : ‖coordinate E n‖ ≤ 1 := Bundle.get_norm n

def evaluate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Radial.series (coordinate E)

variable [CompleteSpace E]

theorem analytic : AnalyticAt ℝ (evaluate E) 0 := by
  refine Radial.analytic (r := 1) (C := 1) (fun n => ?_) (by simp)
  simpa using (coordinate_bound (E := E) n)

theorem sum_coordinate (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => t^n • coordinate E n) (evaluate E t) := by
  refine (Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg t) ht)
    fun n => ?_).hasSum
  rw [norm_smul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (coordinate_bound n)

theorem sum_eval (ht : ‖t‖ < 1) (x : Sheet ℕ E) :
    HasSum (fun n : ℕ => t^n • x n) (evaluate E t x) :=
  (sum_coordinate (E := E) ht).mapL (ContinuousLinearMap.apply ℝ E x)

theorem evaluate_zero (x : Sheet ℕ E) : evaluate E 0 x = x 0 := by
  have hu := sum_eval (show ‖(0:ℝ)‖ < 1 by simp) x
  rw [← hu.tsum_eq,tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
