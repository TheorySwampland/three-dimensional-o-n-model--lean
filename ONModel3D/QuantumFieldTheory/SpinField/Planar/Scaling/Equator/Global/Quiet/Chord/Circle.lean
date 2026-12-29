module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Near a horizontal tangent, both signed circles have the same
Lipschitz and quadratic remainder bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real

variable {r x y : ℝ}

/-- Vertical offset on the upper or lower branch, according to the
sign of the radius. -/
def lift (r x : ℝ) := r * √(1-(x/r)^2)

def grade (r x : ℝ) := -x / lift r x

theorem root_min (hr : r ≠ 0) (hx : |x| ≤ |r|/128) :
    1/2 ≤ √(1-(x/r)^2) := by
  have he : |x/r| ≤ 1/128 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hr)]
    linarith only [hx]
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h
  exact le_sqrt_of_sq_le (by linarith only [h])

theorem lift_sq (hr : r ≠ 0) (hx : |x| ≤ |r|/128) :
    x^2 + lift r x ^ 2 = r^2 := by
  have he : 0 ≤ 1-(x/r)^2 := by
    by_contra! h
    have ht := root_min hr hx
    rw [sqrt_eq_zero_of_nonpos h.le] at ht
    norm_num at ht
  rw [lift,mul_pow,sq_sqrt he]
  field_simp
  ring

theorem lift_far (hr : r ≠ 0) (hx : |x| ≤ |r|/128) :
    |r|/2 ≤ |lift r x| := by
  rw [lift,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left (root_min hr hx) (abs_nonneg r)]

theorem lift_ne (hr : r ≠ 0) (hx : |x| ≤ |r|/128) : lift r x ≠ 0 :=
  abs_pos.mp ((half_pos (abs_pos.mpr hr)).trans_le (lift_far hr hx))

theorem grade_le (hr : r ≠ 0) (hx : |x| ≤ |r|/128) :
    |grade r x| ≤ 1/32 := by
  rw [grade,abs_div,abs_neg,div_le_iff₀ (abs_pos.mpr (lift_ne hr hx))]
  linarith only [hx,lift_far hr hx,abs_nonneg r]

theorem lift_dist (hr : r ≠ 0) (hx : |x| ≤ |r|/128) (hy : |y| ≤ |r|/128) :
    |lift r y - lift r x| ≤ 1/32 * |y-x| := by
  have hm : |r| ≤ |lift r y + lift r x| := by
    rw [lift,lift,← mul_add,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (by linarith only [root_min hr hx,root_min hr hy])
  have hq : (lift r y - lift r x)*(lift r y + lift r x) = (y-x)*(-(y+x)) := by
    linarith only [lift_sq hr hx,lift_sq hr hy]
  have ht : |y+x| ≤ 1/32 * |r| := (abs_add_le y x).trans
    (by linarith only [hx,hy,abs_nonneg r])
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hr)
  refine (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans ?_
  rw [← abs_mul,hq,abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by ring)

theorem lift_error (hr : r ≠ 0) (hx : |x| ≤ |r|/128) (hy : |y| ≤ |r|/128) :
    |lift r y - lift r x - grade r x*(y-x)| ≤ 2/|r| * (y-x)^2 := by
  have he : (lift r y - lift r x - grade r x*(y-x))*(2*lift r x) =
      -((lift r y - lift r x)^2 + (y-x)^2) := by
    have hg : grade r x * lift r x = -x := div_mul_cancel₀ _ (lift_ne hr hx)
    linarith only [lift_sq hr hx,lift_sq hr hy,congrArg (fun t => t*(y-x)) hg]
  have hf : |r| ≤ |2*lift r x| := by
    rw [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
    linarith only [lift_far hr hx]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hr)
  refine (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans ?_
  rw [← abs_mul,he,abs_neg,abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    mul_right_comm,div_mul_cancel₀ _ (abs_pos.mpr hr).ne']
  have hh := pow_le_pow_left₀ (abs_nonneg _) (lift_dist hr hx hy) 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  linarith only [hh,sq_nonneg (y-x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
