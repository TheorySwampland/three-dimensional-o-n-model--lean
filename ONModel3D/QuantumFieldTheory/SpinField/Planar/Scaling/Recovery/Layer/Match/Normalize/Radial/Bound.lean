module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When the auxiliary energy is visible the radial Lipschitz
factor is small. On the remaining signals a global bound follows
from the main term in the denominator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

variable {I J : Type} [Fintype I] [Fintype J] {a b lo t : ℝ} {x : Slot I J → ℝ}

theorem visible (ha : 0 < a) (hq : 1/4 ≤ energy x) (t : ℝ) :
    a / 2 ≤ scale t (a • x) := by
  have hn : 0 ≤ scale t (a • x) := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (by positivity) hn).mp ?_
  rw [scale_sq]
  have hp : 1/4 ≤ t^2 * power x + energy x :=
    hq.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (power_nonneg _)))
  exact (show (a/2)^2 = a^2*(1/4) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hp (sq_nonneg a)).trans (le_add_of_nonneg_left (sq_nonneg t)))

theorem norm_eq (a b t : ℝ) (x : Slot I J → ℝ) :
    ‖read t (b • x) - read t (a • x)‖ =
      |a/scale t (a • x) - b/scale t (b • x)| * ‖main x‖ := by
  have he : read t (a • x) - read t (b • x) =
      (a/scale t (a • x) - b/scale t (b • x)) • main x := by
    funext i
    simp only [Pi.sub_apply,read,main,Pi.smul_apply,smul_eq_mul]
    ring
  rw [norm_sub_rev,he,norm_smul,Real.norm_eq_abs]

theorem good (hl : 0 < lo) (ha : lo ≤ a) (hb : lo ≤ b)
    (hq : 1/4 ≤ energy x) (t : ℝ) :
    ‖read t (b • x) - read t (a • x)‖ ≤ t^2 * ‖main x‖ / (lo/2)^3 * |a-b| := by
  have hr := half_pos hl
  have h₁ := hl.trans_le ha
  have h₂ := hl.trans_le hb
  rw [norm_eq]
  refine (estimate h₁ h₂ hr
    ((div_le_div_of_nonneg_right ha zero_le_two).trans (visible h₁ hq t))
    ((div_le_div_of_nonneg_right hb zero_le_two).trans (visible h₂ hq t)) (scale_sq ..) (scale_sq ..)
    (show 0 ≤ ‖main x‖/(lo/2) by positivity) ?_).trans_eq ?_
  · rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right ha zero_le_two).trans (visible h₁ hq t)) (norm_nonneg _)
  · ring

theorem overall (hl : 0 < lo) (ha : lo ≤ a) (hb : lo ≤ b)
    (ht : 0 < t) (x : Slot I J → ℝ) :
    ‖read t (b • x) - read t (a • x)‖ ≤ (t*lo)⁻¹ * |a-b| := by
  have h₁ := hl.trans_le ha
  have h₂ := hl.trans_le hb
  rw [norm_eq]
  refine (estimate h₁ h₂ ht (le_scale t (a • x)) (le_scale t (b • x))
    (scale_sq ..) (scale_sq ..) (show 0 ≤ (t*lo)⁻¹ by positivity) ?_).trans_eq ?_
  · have hd := ht.trans_le (le_scale t (a • x))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    have h := main_le ht (a • x) i
    rw [main,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h₁,← mul_assoc] at h
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha ht.le)
      (abs_nonneg _)).trans h
  · field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
