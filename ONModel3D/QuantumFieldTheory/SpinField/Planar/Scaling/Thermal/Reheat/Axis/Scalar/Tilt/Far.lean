module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Ring

/-! A distant insertion can be put across a positive-time slice from
both magnetic points while keeping their separation fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation Matrix
open NonGaussian.Harmonic.Pair (axisPoint)

theorem tilt_far (x : Point 2) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : R ≤ radius x) (hsep : 16*r < R) :
    ∃ (O : Stress.Tensor), O.transpose * O = 1 ∧
      let Y : Config 2 2 := fun k => O.mulVec (![0, axisPoint r] k - x) + axisPoint (-(R/16))
      Rotation.Positive 0 Y ∧ (∀ k, R/16 < Y k 0) ∧ radius (Y 1 - Y 0) = r := by
  let A : Stress.Tensor := !![1/3, 2/3, 2/3; 2/3, 1/3, -2/3; 2/3, -2/3, 1/3]
  let s (k : Fin 3) : ℝ := if 0 ≤ x k then -1 else 1
  let D := diagonal s
  let O := A * D
  have hA : A.transpose * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hsquare (k : Fin 3) : s k * s k = 1 := by
    by_cases hk : 0 ≤ x k <;> simp [s, hk]
  have hD : D.transpose * D = 1 := by
    simp only [D, diagonal_transpose, diagonal_mul_diagonal, hsquare, diagonal_one]
  have hO : O.transpose * O = 1 := by
    change (A * D).transpose * (A * D) = 1
    rw [transpose_mul, mul_assoc, ← mul_assoc A.transpose A D, hA, one_mul, hD]
  have hs (k : Fin 3) : s k * x k = -|x k| := by
    by_cases hk : 0 ≤ x k
    · simp [s, hk, abs_of_nonneg hk]
    · simp [s, hk, abs_of_neg (lt_of_not_ge hk)]
  have hb (k : Fin 3) : |s k| = 1 := by
    by_cases hk : 0 ≤ x k <;> simp [s, hk]
  have hrad : radius x ≤ |x 0| + |x 1| + |x 2| := by
    rw [radius, Fin.sum_univ_three, Real.sqrt_le_left (by positivity)]
    nlinarith only [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2),
      mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
      mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
      mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
  have hrow : O.mulVec x 0 = -(|x 0| + 2 * |x 1| + 2 * |x 2|) / 3 := by
    simp only [O, D, Matrix.mulVec, dotProduct, Matrix.mul_diagonal, mul_assoc, hs,
      Fin.sum_univ_three]
    norm_num [A]
    ring
  have hfar : R/3 ≤ -(O.mulVec x 0) := by
    linarith only [h, hrad, hrow, abs_nonneg (x 1), abs_nonneg (x 2)]
  let Y : Config 2 2 := fun k => O.mulVec (![0, axisPoint r] k - x) + axisPoint (-(R/16))
  have hY₀ : Y 0 0 = -(O.mulVec x 0) - R/16 := by
    change (O.mulVec (0-x)) 0 + axisPoint (-(R/16)) 0 = _
    simp [Matrix.mulVec_neg, axisPoint, sub_eq_add_neg]
  have hYdiff : Y 1 - Y 0 = O.mulVec (axisPoint r) := by
    change O.mulVec (axisPoint r - x) + axisPoint (-(R/16)) -
      (O.mulVec (0 - x) + axisPoint (-(R/16))) = _
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    simp
  have htime : Y 1 0 - Y 0 0 = s 0 * r / 3 := by
    change (Y 1 - Y 0) 0 = _
    rw [hYdiff, axisPoint, Matrix.mulVec_single]
    change O 0 0 * r = _
    rw [show O 0 0 = A 0 0 * s 0 from Matrix.mul_diagonal s A 0 0]
    norm_num [A]
    ring
  have htime_abs : |Y 1 0 - Y 0 0| = r/3 := by
    rw [htime, abs_div, abs_mul, hb, abs_of_pos hr, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have htime_ne : Y 1 0 ≠ Y 0 0 := by
    intro he
    rw [he, sub_self, abs_zero] at htime_abs
    linarith only [htime_abs, hr]
  have hY (k : Fin 2) : R/16 < Y k 0 := by
    fin_cases k
    · change R/16 < Y 0 0
      linarith only [hR, hY₀, hfar]
    · change R/16 < Y 1 0
      have hlow := neg_abs_le (Y 1 0 - Y 0 0)
      rw [htime_abs] at hlow
      linarith only [hR, hY₀, hfar, hlow, hsep]
  refine ⟨O, hO, ⟨fun k => (by positivity : 0 < R/16).trans (hY k), ?_⟩, hY, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (htime_ne hij.symm).elim
    · exact (htime_ne hij).elim
    · rfl
  · change radius (Y 1 - Y 0) = r
    rw [hYdiff, Stress.Geometry.radius_mulVec hO]
    simp [radius, axisPoint, Fin.sum_univ_three, Real.sqrt_sq hr.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
