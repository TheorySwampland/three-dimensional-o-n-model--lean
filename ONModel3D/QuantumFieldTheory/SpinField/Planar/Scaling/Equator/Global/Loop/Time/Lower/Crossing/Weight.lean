module

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian weights comparing a wide half-rectangle with a narrow central strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Real
open scoped Topology

variable {A B M d w H : ℝ} {z : ℂ}

def tilt (A b : ℝ) (z : ℂ) : ℂ := Complex.exp (A * (z^2 + b*z))

theorem tilt_diff (A b : ℝ) : Differentiable ℂ (tilt A b) := by
  unfold tilt
  fun_prop

theorem tilt_norm (A b : ℝ) (z : ℂ) :
    ‖tilt A b z‖ = exp (A * (z.re^2 - z.im^2 + b*z.re)) := by
  rw [tilt,Complex.norm_exp]
  congr 1
  simp [sq,Complex.mul_re]

theorem tilt_split (A b : ℝ) (z : ℂ) :
    ‖tilt A b z‖ = ‖tilt A 0 z‖ * exp (A * (b*z.re)) := by
  rw [tilt_norm,tilt_norm,zero_mul,add_zero,mul_add,exp_add]

theorem axis_weight (hA : 0 ≤ A) (hz : z.re = 0) : ‖tilt A 0 z‖ ≤ 1 := by
  rw [tilt_norm,exp_le_one_iff,hz]
  apply mul_nonpos_of_nonneg_of_nonpos hA
  nlinarith only [sq_nonneg z.im]

private theorem attenuate {x y r s : ℝ} (h : x ≤ y * exp r) (hy : 0 ≤ y)
    (hs : r + s ≤ 0) : x * exp s ≤ y := by
  calc
    _ ≤ y * exp r * exp s := mul_le_mul_of_nonneg_right h (exp_pos s).le
    _ = y * exp (r+s) := by rw [mul_assoc,exp_add]
    _ ≤ _ := mul_le_of_le_one_right hy (exp_le_one_iff.mpr hs)

theorem edge_weight {b x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : z.re^2 = d^2) (hb : b*z.re = d^2)
    (hx : x ≤ B * exp (-(2*A*d^2))) : x * ‖tilt A b z‖ ≤ B := by
  rw [tilt_norm,he,hb]
  apply attenuate hx hB
  nlinarith only [mul_nonneg hA (sq_nonneg z.im)]

theorem cap_weight {b x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : z.re^2 ≤ d^2) (hb : b*z.re ≤ d^2) (hh : 4*d^2 ≤ z.im^2)
    (hx : x ≤ B * exp (A*d^2)) : x * ‖tilt A b z‖ ≤ B := by
  rw [tilt_norm]
  apply attenuate hx hB
  rw [← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos hA (by linarith [sq_nonneg d])

theorem tilt_reduce {b x : ℝ} (hx : x * ‖tilt A b z‖ ≤ M) :
    x * ‖tilt A 0 z‖ ≤ M * exp (-(A*(b*z.re))) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_assoc,← tilt_split]
  exact hx

theorem narrow_width (hd : 0 < d) (hA : 0 < A) (hAd : 1 ≤ A*d^2) :
    ∃ w : ℝ, 0 < w ∧ w ≤ d ∧ A*(d*w) = 1 ∧ A*w^2 ≤ 1 := by
  have h : 0 < A*d := mul_pos hA hd
  have hw : (A*d)⁻¹ ≤ d := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith only [hAd]
  have he : A*(d*(A*d)⁻¹) = 1 := by rw [← mul_assoc,mul_inv_cancel₀ h.ne']
  refine ⟨_,inv_pos.mpr h,hw,he,?_⟩
  calc
    _ ≤ A*(d*(A*d)⁻¹) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (inv_pos.mpr h).le) hA.le
    _ = 1 := he

theorem narrow_weight (hA : 0 ≤ A) (hw : A*w^2 ≤ 1)
    (hz : z.re^2 ≤ w^2) : ‖tilt A 0 z‖ ≤ 3 := by
  rw [tilt_norm]
  refine (exp_le_exp.mpr ?_).trans exp_one_lt_three.le
  exact (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg z.im] :
    z.re^2 - z.im^2 + 0 * z.re ≤ w^2) hA).trans hw

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
