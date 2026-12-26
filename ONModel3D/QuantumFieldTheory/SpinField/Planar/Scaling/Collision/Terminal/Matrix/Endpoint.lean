module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two endpoints have reciprocal slopes. Their initial vectors
have the same coefficients in the respective eigenbases, including
when the sign of the first coordinate is reversed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

open Filter
open scoped Topology

variable {s a : ℝ}

private theorem left_root (hs : 0 < s) : √(2 * (2*s^2)) = 2*s := by
  rw [show 2 * (2*s^2) = (2*s)^2 by ring, Real.sqrt_sq (mul_pos zero_lt_two hs).le]

private theorem right_root (hs : 0 < s) : √(2*s^2 * 2) = 2*s := by
  rw [mul_comm, left_root hs]

theorem left_slope (hs : 0 < s) : slope 2 (2*s^2) = s := by
  rw [slope, left_root hs, mul_div_cancel_left₀ _ two_ne_zero]

theorem right_slope (hs : 0 < s) : slope (2*s^2) 2 = s⁻¹ := by
  rw [slope, right_root hs]
  field_simp

private theorem shifted (hs : 0 < s) : (s^2)⁻¹ / s⁻¹ = 1 / s := by
  field_simp

private theorem plus_shift (hs : 0 < s) (a : ℝ) :
    plusCoeff s⁻¹ (a,(s^2)⁻¹) = plusCoeff s (a,1) := by
  change (a + (s^2)⁻¹ / s⁻¹) / 2 = (a + 1 / s) / 2
  rw [shifted hs]

private theorem minus_shift (hs : 0 < s) (a : ℝ) :
    minusCoeff s⁻¹ (a,(s^2)⁻¹) = minusCoeff s (a,1) := by
  change ((s^2)⁻¹ / s⁻¹ - a) / 2 = (1 / s - a) / 2
  rw [shifted hs]

theorem plusCoeff_pos (hs : 0 < s) (h1 : s < 1) (ha : -1 ≤ a) :
    0 < plusCoeff s (a, 1) := by
  have h := (one_lt_inv₀ hs).mpr h1
  change 0 < (a + 1 / s) / 2
  rw [one_div]
  linarith only [h, ha]

theorem minusCoeff_pos (hs : 0 < s) (h1 : s < 1) (ha : a ≤ 1) :
    0 < minusCoeff s (a, 1) := by
  have h := (one_lt_inv₀ hs).mpr h1
  change 0 < (1 / s - a) / 2
  rw [one_div]
  linarith only [h, ha]

private theorem rate_pos (hs : 0 < s) : 0 < 2*s^2 :=
  mul_pos zero_lt_two (sq_pos_of_pos hs)

theorem left_euler (hs : 0 < s) (a T : ℝ) :
    Tendsto (euler 2 (2*s^2) T (a,1)) atTop
      (𝓝 (modes s (Real.exp (2*s*T) * plusCoeff s (a,1))
        (Real.exp (-(2*s*T)) * minusCoeff s (a,1)))) := by
  simpa only [left_root hs, left_slope hs] using
    tendsto_euler_explicit zero_lt_two (rate_pos hs) T (a,1)

theorem right_euler (hs : 0 < s) (a T : ℝ) :
    Tendsto (euler (2*s^2) 2 T (a,(s^2)⁻¹)) atTop
      (𝓝 (modes s⁻¹ (Real.exp (2*s*T) * plusCoeff s (a,1))
        (Real.exp (-(2*s*T)) * minusCoeff s (a,1)))) := by
  rw [← plus_shift hs a, ← minus_shift hs a]
  simpa only [right_root hs, right_slope hs] using
    tendsto_euler_explicit (rate_pos hs) zero_lt_two T (a,(s^2)⁻¹)

theorem left_forward (hs : 0 < s) (a : ℝ) :
    Tendsto (fun T : ℝ => Real.exp (-(2*s*T)) • flow 2 (2*s^2) T (a,1)) atTop
      (𝓝 (plusCoeff s (a,1) • ((1,s) : ℝ × ℝ))) := by
  simpa only [left_root hs, left_slope hs] using forward zero_lt_two (rate_pos hs) (a,1)

theorem left_backward (hs : 0 < s) (a : ℝ) :
    Tendsto (fun T : ℝ => Real.exp (-(2*s*T)) • flow 2 (2*s^2) (-T) (a,1)) atTop
      (𝓝 (minusCoeff s (a,1) • ((-1,s) : ℝ × ℝ))) := by
  simpa only [left_root hs, left_slope hs] using backward zero_lt_two (rate_pos hs) (a,1)

theorem right_forward (hs : 0 < s) (a : ℝ) :
    Tendsto (fun T : ℝ => Real.exp (-(2*s*T)) • flow (2*s^2) 2 T (a,(s^2)⁻¹)) atTop
      (𝓝 (plusCoeff s (a,1) • ((1,s⁻¹) : ℝ × ℝ))) := by
  rw [← plus_shift hs a]
  simpa only [right_root hs, right_slope hs] using
    forward (rate_pos hs) zero_lt_two (a,(s^2)⁻¹)

theorem right_backward (hs : 0 < s) (a : ℝ) :
    Tendsto (fun T : ℝ => Real.exp (-(2*s*T)) • flow (2*s^2) 2 (-T) (a,(s^2)⁻¹)) atTop
      (𝓝 (minusCoeff s (a,1) • ((-1,s⁻¹) : ℝ × ℝ))) := by
  rw [← minus_shift hs a]
  simpa only [right_root hs, right_slope hs] using
    backward (rate_pos hs) zero_lt_two (a,(s^2)⁻¹)

/-- The two simultaneous projections used for the complementary positive
endpoints. Both normalizing denominators are strictly positive. -/
theorem paired (hs : 0 < s) (h1 : s < 1) :
    Tendsto (fun T : ℝ =>
      ((Real.exp (-(2*s*T)) / plusCoeff s (1,1)) • flow 2 (2*s^2) T (1,1),
       (Real.exp (-(2*s*T)) / minusCoeff s (1,1)) • flow (2*s^2) 2 (-T) (1,(s^2)⁻¹)))
      atTop (𝓝 ((1,s),(-1,s⁻¹))) :=
  (normalize (plusCoeff_pos hs h1 (by norm_num : (-1 : ℝ) ≤ 1)).ne' (left_forward hs 1)).prodMk_nhds
    (normalize (minusCoeff_pos hs h1 le_rfl).ne' (right_backward hs 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix
