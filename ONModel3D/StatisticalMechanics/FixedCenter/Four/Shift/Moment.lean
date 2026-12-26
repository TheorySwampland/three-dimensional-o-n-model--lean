module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Definition
import Mathlib.Tactic.Ring

/-! The centered test has expectation zero. Its exponential moment is
at least one and equals the affine partition ratio with the centering
factor removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram MeasureTheory

variable {I E : Type} [Fintype I] [Fintype E]
  (q : E → XY.Charge I) (A l : E → ℝ) (y : ℝ)

theorem one_le_moment : 1 ≤ moment q A l y := by
  let W := XY.angleWeight q A 1
  have hw : Continuous W := XY.continuous_angleWeight q A 1
  have hs : Continuous (fun x => y * score q A l x) :=
    continuous_const.mul (continuous_score q A l)
  have hi {f : (I → Circle) → ℝ} (hf : Continuous f) : Integrable f (XY.product I) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_mono (hi ((hs.add continuous_const).mul hw)) (hi (hs.rexp.mul hw))
    (fun x => mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (y * score q A l x)) (show 0 ≤ W x from (Real.exp_pos _).le))
  change (∫ x, (y * score q A l x + 1) * W x ∂XY.product I) ≤ _ at he
  simp only [add_mul, one_mul] at he
  have ht : Integrable (fun x => y * score q A l x * W x) (XY.product I) := hi (hs.mul hw)
  rw [integral_add ht (hi hw)] at he
  simp only [mul_assoc, integral_const_mul, W, integral_score, mul_zero, zero_add] at he
  exact (one_le_div (XY.partition_pos _ _ _)).mpr he

theorem weight_shift (x : I → Circle) :
    Real.exp (y * score q A l x) * XY.angleWeight q A 1 x =
      Real.exp (-(y * ∑ e, l e * M q A e)) * XY.angleWeight q (change A l y) 1 x := by
  rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [score, change, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [Pi.one_apply, mul_one]; ring

theorem moment_eq :
    moment q A l y = Real.exp (-(y * ∑ e, l e * M q A e)) *
      XY.partition q (change A l y) 1 / XY.partition q A 1 := by
  simp only [moment, XY.angleAverage, weight_shift, integral_const_mul]
  rfl

theorem moment_product :
    moment q A l y * moment q A l (-y) =
      XY.partition q (change A l y) 1 * XY.partition q (change A l (-y)) 1 /
        (XY.partition q A 1)^2 := by
  rw [moment_eq, moment_eq, div_mul_div_comm, mul_mul_mul_comm, ← Real.exp_add,
    neg_mul, neg_neg, neg_add_cancel, Real.exp_zero, one_mul, sq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
