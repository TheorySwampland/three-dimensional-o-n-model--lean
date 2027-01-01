module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A Taylor coefficient of the kernel shifts the running
sequence. The factor one half per order makes the operator
series summable in norm. -/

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


def lifted (A : ℕ → E →L[ℝ] F) (k : ℕ) : Sheet ℕ E →L[ℝ] Sheet ℕ F :=
  ((1:ℝ)/2)^k • (shift F k).comp (repeatAlong id (A k))

def insert (A : ℕ → E →L[ℝ] F) := ∑' k, lifted A k

variable {A : ℕ → E →L[ℝ] F} (h : ∀ k, ‖A k‖ ≤ C)
include h

theorem lifted_norm (k : ℕ) : ‖lifted A k‖ ≤ ((1:ℝ)/2)^k * C := by
  rw [lifted,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1:ℝ)/2)^k)]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) (shift_norm k)).trans
    ((Bundle.repeat_bound _ _).trans (h k))

variable [CompleteSpace F]

theorem sum_lifted : HasSum (lifted A) (insert A) :=
  (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right C)
    (lifted_norm h)).hasSum

omit [CompleteSpace F] in
theorem insert_norm : ‖insert A‖ ≤ 2*C := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right C
  have ha := hs.of_nonneg_of_le (fun k => norm_nonneg (lifted A k)) (lifted_norm h)
  refine (norm_tsum_le_tsum_norm ha).trans
    ((Summable.tsum_le_tsum (lifted_norm h) ha hs).trans_eq ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
