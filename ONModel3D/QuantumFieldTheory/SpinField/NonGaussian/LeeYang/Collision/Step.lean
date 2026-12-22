module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Sample

/-! Count one repeated position at the next draw. Conditioning on a fixed outcome bounds the second occurrence with the same two powers of the sample size as the collision second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

def gap (w : I → ℝ) (S : Finset I) (n : ℕ) :=
  mass w S * draw w S n - draw w S (n+1)

theorem gap_eq (w : I → ℝ) (S : Finset I) (n : ℕ) :
    gap w S (n+1) = ((n:ℝ)+1) * ∑ i ∈ S, w i^2 * draw w (S.erase i) n := by
  rw [gap,succ w S (n+1),mass,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [remove hi w n]
  ring

theorem gap_one (w : I → ℝ) (S : Finset I) : gap w S 1 = square w S := by
  rw [gap_eq]
  simp [draw_zero,square]

theorem gap_le (hw : 0 ≤ w) (S : Finset I) (n : ℕ) :
    gap w S (n+1) ≤ ((n:ℝ)+1) * square w S * mass w S^n := by
  rw [gap_eq,mul_assoc,square,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((erase_le hw hi _).trans (draw_le hw ..)) (sq_nonneg _)) (by positivity)

theorem cost_le (hw : 0 ≤ w) (hi : i ∈ S) (n : ℕ) :
    draw w S (n+1) ≤ (mass w S + ((n:ℝ)+1)*Real.sqrt (square w S)) * draw w (S.erase i) n := by
  have hl : mass w (S.erase i) ≤ mass w S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hw _)
  have ht : w i ≤ Real.sqrt (square w S) := by
    rw [← Real.sqrt_sq (show 0 ≤ w i from hw i)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => w i^2) (fun _ _ => sq_nonneg _) hi)
  rw [remove hi w n,add_mul (mass w S)]
  exact add_le_add ((step_le hw _ _).trans (mul_le_mul_of_nonneg_right hl (draw_nonneg hw _)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (draw_nonneg hw _))

theorem gap_lower (hw : 0 ≤ w) (S : Finset I) (n : ℕ) :
    (n:ℝ) * square w S * draw w S n ≤
      (mass w S + (n:ℝ) * Real.sqrt (square w S)) * gap w S n := by
  cases n with
  | zero => simp [gap,draw_zero,one]
  | succ n =>
    rw [Nat.cast_succ,gap_eq,mul_left_comm _ ((n:ℝ)+1),mul_assoc ((n:ℝ)+1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show square w S = ∑ i ∈ S, w i^2 from rfl,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm _ (w i^2)]
    exact mul_le_mul_of_nonneg_left (cost_le hw hi n) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
