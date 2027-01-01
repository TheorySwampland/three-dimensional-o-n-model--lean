module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Evaluation

/-! Pad with leading zero coefficients. Evaluation turns this
operation into multiplication by the corresponding power. -/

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


def put (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] Sheet ℕ E :=
  Bundle.linear (fun n : ℕ => if n = 0 then ContinuousLinearMap.id ℝ E else 0)
    zero_le_one (fun _ => by split; exact ContinuousLinearMap.norm_id_le; simp)

theorem put_norm : ‖put E‖ ≤ 1 := Bundle.norm_linear _ _ _

theorem put_apply (x : E) (n : ℕ) : put E x n = if n = 0 then x else 0 := by
  rw [put,Bundle.linear_apply]
  split <;> rfl

def shift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Sheet ℕ E →L[ℝ] Sheet ℕ E :=
  Bundle.linear (fun n : ℕ => if k ≤ n then coordinate E (n-k) else 0)
    zero_le_one (fun _ => by split; exact coordinate_bound _; simp)

theorem shift_norm (k : ℕ) : ‖shift E k‖ ≤ 1 := Bundle.norm_linear _ _ _

theorem shift_apply (k : ℕ) (x : Sheet ℕ E) (n : ℕ) :
    shift E k x n = if k ≤ n then x (n-k) else 0 := by
  rw [shift,Bundle.linear_apply]
  split <;> rfl

variable [CompleteSpace E] (ht : ‖t‖ < 1)
include ht

theorem put_eval (x : E) : evaluate E t (put E x) = x := by
  rw [← (sum_eval ht _).tsum_eq,tsum_eq_single 0]
  · simp [put_apply]
  intro n hn
  simp [put_apply,hn]

theorem shift_eval (k : ℕ) (x : Sheet ℕ E) :
    evaluate E t (shift E k x) = t^k • evaluate E t x := by
  have hs := (sum_eval ht (shift E k x)).summable
  rw [← (sum_eval ht _).tsum_eq,← hs.sum_add_tsum_nat_add k,
    sum_eq_zero (fun n hn => by rw [shift_apply,ite_eq_right (not_le.mpr (mem_range.mp hn)),smul_zero]),
    zero_add]
  refine HasSum.tsum_eq (((sum_eval ht x).const_smul (t^k)).congr_fun ?_)
  intro n
  rw [shift_apply,ite_eq_left (Nat.le_add_left k n),Nat.add_sub_cancel,pow_add,mul_comm,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
