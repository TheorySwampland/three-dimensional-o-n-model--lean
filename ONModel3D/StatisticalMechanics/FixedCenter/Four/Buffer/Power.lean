module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive powers of Gaussian coordinates are dominated by the
exponential square estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory

variable {c p : ℝ}

def positive (c p : ℝ) := Real.exp (p^2/(4*c)) * ceiling c

private theorem rpow_le (hc : 0 < c) (hp : 0 ≤ p) (x : ℝ) (hx : 0 ≤ x) :
    x^p ≤ Real.exp (p^2/(4*c)) * Real.exp (c*x^2) := by
  rw [← Real.exp_add]
  rcases hx.eq_or_lt with h | h
  · refine (Real.rpow_le_rpow hx (show x ≤ 1 by linarith) hp).trans ?_
    rw [Real.one_rpow, Real.one_le_exp_iff]
    positivity
  rw [Real.rpow_def_of_pos h, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right (Real.log_le_self hx) hp).trans ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*c*x - p)]

theorem power_of_square {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hc : 0 < c) (hp : 0 ≤ p) (hf : Measurable f)
    (hs : Integrable (fun x => Real.exp (c * ‖f x‖^2)) μ ∧
      (∫ x, Real.exp (c * ‖f x‖^2) ∂μ) ≤ ceiling c) :
    Integrable (fun x => ‖f x‖ ^ p) μ ∧
    (∫ x, ‖f x‖ ^ p ∂μ) ≤ positive c p := by
  refine comparison (hf.norm.pow_const p) (fun _ => Real.rpow_nonneg (norm_nonneg _) p)
    (fun x => rpow_le hc hp ‖f x‖ (norm_nonneg _)) (hs.1.const_mul _) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
