module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Channel
import Mathlib.Tactic.Positivity

/-! Pass from the actual channel values to all bounded table
tests. Convergence holds in the table norm. -/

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

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Start (Channel)
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {D : ℕ → Channel Ω Λ C} {A : Channel Ω Λ C}


theorem absolute [CompleteSpace E] {x : ℕ → E} (ht : ‖t‖ < 1) (hx : ∀ n, ‖x n‖ ≤ C) :
    Summable (fun n : ℕ => t^n • x n) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_right C) fun n => ?_
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (hx n) (by positivity)

variable (ht : ‖t‖ < 1) (h : ∀ x, HasSum (fun n : ℕ => t^n • (D n).run x) (A.run x))
include ht h

theorem test_sum (f : Table.Map Λ) :
    HasSum (fun n : ℕ => t^n • (D n).testTable f) (A.testTable f) := by
  have hs := (absolute ht (fun n => (D n).test_bound f)).hasSum
  convert hs using 1
  symm
  apply Table.ext
  intro x
  have hw := ((h x).mapL (N.eval Λ)).mapL (ContinuousLinearMap.apply ℝ ℝ f)
  refine (hs.mapL (Table.eval x)).unique (hw.congr_fun fun n => ?_)
  simp only [map_smul]
  rfl

theorem push_sum (μ : N Ω) :
    HasSum (fun n : ℕ => t^n • (D n).push μ) (A.push μ) := by
  have hs := (absolute ht (fun n => (D n).push.le_of_opNorm_le (D n).bound μ)).hasSum
  convert hs using 1
  symm
  apply N.ext
  intro f
  have hs' := (hs.mapL (N.eval Λ)).mapL (ContinuousLinearMap.apply ℝ ℝ f)
  refine hs'.unique (((test_sum ht h f).mapL (N.eval Ω μ)).congr_fun fun n => ?_)
  simp only [map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
