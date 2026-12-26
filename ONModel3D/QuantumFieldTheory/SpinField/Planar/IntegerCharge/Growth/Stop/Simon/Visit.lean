module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Barrier

/-! Sum the marked-vertex barriers with nonnegative stopping costs.
The reward at the current site appears before the next jump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Bridge.Graph I E}
  {b : I} {C : ℝ}

namespace Barrier

variable (H : Barrier g b C) (η : I → ℝ)

def visit (a : I) (q : I → ℝ) : ℝ := ∑ x, η x * H.V x a q

theorem continuous_visit (a : I) : Continuous (H.visit η a) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (H.continuous x a)

theorem visit_nonneg (hη : 0 ≤ η) (a : I) {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) :
    0 ≤ H.visit η a q :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hη x) (H.nonneg x a q hq hQ)

theorem visit_step (hη : 0 ≤ η) (a : I) {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) :
    η a * source g q a b +
      (∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, H.visit η j (Function.update q a t)) ≤
      H.visit η a q := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (H.step x a q hq hQ) (hη x))
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [add_right_inj]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x j => η x * _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold visit
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun x _ => by
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
  · exact fun x _ => (continuous_const.mul
      ((H.continuous x j).comp (continuous_section q a))).intervalIntegrable _ _

theorem visit_top (hη : 0 ≤ η) (a : I) :
    H.visit η a 1 ≤ vacuum g 1 * (C * ∑ x, η x * pairResponse g 1 a b x) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (H.top x a) (hη x)).trans_eq ?_
  rw [pairResponse, mul_left_comm (vacuum g 1) C, mul_left_comm (vacuum g 1) (η x),
    mul_div_cancel₀ _ (vacuum_pos g 1).ne', mul_left_comm]

end Barrier
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
end
