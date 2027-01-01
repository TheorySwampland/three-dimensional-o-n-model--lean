module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Insert
import Mathlib.Tactic.Ring

/-! Evaluation intertwines convolution with the operator
at the actual center of expansion. -/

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


variable [CompleteSpace E] [CompleteSpace F] (ht : ‖t‖ < 1)
include ht

theorem map_eval (A : E →L[ℝ] F) (x : Sheet ℕ E) :
    evaluate F t (repeatAlong id A x) = A (evaluate E t x) := by
  refine (sum_eval ht _).unique (((sum_eval ht x).mapL A).congr_fun ?_)
  intro n
  exact (map_smul A _ _).symm

theorem lifted_eval (A : ℕ → E →L[ℝ] F) (k : ℕ) (x : Sheet ℕ E) :
    evaluate F t (lifted A k x) = (t/2)^k • A k (evaluate E t x) := by
  rw [lifted,_root_.smul_apply,ContinuousLinearMap.comp_apply,map_smul,
    shift_eval ht,map_eval ht,smul_smul,← mul_pow]
  congr 2
  ring

theorem insert_eval {A : ℕ → E →L[ℝ] F} (h : ∀ k, ‖A k‖ ≤ C)
    {L : E →L[ℝ] F} (he : ∀ v, HasSum (fun k => (t/2)^k • A k v) (L v))
    (x : Sheet ℕ E) : evaluate F t (insert A x) = L (evaluate E t x) := by
  have hu := ((sum_lifted h).mapL (ContinuousLinearMap.apply ℝ (Sheet ℕ F) x)).mapL
    (evaluate F t)
  exact (hu.congr_fun fun k => (lifted_eval ht A k x).symm).unique (he _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
