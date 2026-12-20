module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Smoothing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! Translation and reflection of the smoothing test in
ising-ii/prism/sampling.md, lines 95–99. Both changes of variables
preserve Lebesgue measure. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex

theorem laplace_shift (h : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    laplace (fun x => h (x + t)) z = exp (-z * t) * laplace h z := by
  unfold laplace
  rw [← integral_add_right_eq_self (fun x : ℝ => exp (z * (x : ℂ)) * h x) t,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← mul_assoc, ← exp_add, ofReal_add, mul_add, neg_mul, add_comm (z * _),
    neg_add_cancel_left]

theorem laplace_neg (h : ℝ → ℂ) (z : ℂ) :
    laplace (fun x => h (-x)) z = laplace h (-z) := by
  unfold laplace
  rw [← integral_neg_eq_self (fun x : ℝ => exp (-z * x) * h x) volume]
  simp only [ofReal_neg, neg_mul_neg]

theorem smooth_shift (f : ℂ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    smooth f h t = smooth f (fun x => h (x + t)) 0 := by
  simp only [smooth_apply, laplace_shift, ofReal_zero, zero_mul, neg_zero, exp_zero, one_mul]
  apply congrArg (· / (2 * (Real.pi : ℂ)))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [show -((t : ℂ) * I) * y = -((y : ℂ) * I) * t by ring, mul_left_comm]

theorem smooth_neg (f : ℂ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    smooth (fun z => f (-z)) (fun x => h (-x)) t = smooth f h (-t) := by
  simp only [smooth_apply, laplace_neg]
  rw [← integral_neg_eq_self (fun y : ℝ => exp (-(((-t : ℝ) : ℂ) * I) * (y : ℂ)) *
    (f (y * I) * laplace h (y * I))) volume]
  simp only [ofReal_neg, neg_mul, mul_neg, neg_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
