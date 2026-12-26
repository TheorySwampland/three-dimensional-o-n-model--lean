module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Log
import Mathlib.Tactic

/-! First-order remainders for the logarithms and for the squared radius. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Set Real

variable {b d : ℝ} {f g : ℝ → ℝ}

namespace LogBound

theorem abs_sub_le (h : LogBound b f g) (x y : ℝ) :
    |log (f x) - log (f y)| ≤ scale b * |x - y| := by
  have hd (z : ℝ) (_ : z ∈ (univ : Set ℝ)) := (h.deriv z).hasDerivWithinAt (s := univ)
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖g z‖ ≤ scale b := h.first_le _
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (mem_univ y) (mem_univ x)

theorem abs_slope_sub_le (h : LogBound b f g) (x y : ℝ) :
    |g x - g y| ≤ 2 * scale b ^ 2 * |x - y| := by
  choose q hq hq' using h.second_le
  have hd (z : ℝ) (_ : z ∈ (univ : Set ℝ)) := (hq z).hasDerivWithinAt (s := univ)
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖q z‖ ≤ 2 * scale b ^ 2 := hq' _
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (mem_univ y) (mem_univ x)

theorem taylor_le (h : LogBound b f g) (x y : ℝ) :
    |log (f y) - log (f x) - g x * (y - x)| ≤ 2 * scale b ^ 2 * (y - x) ^ 2 := by
  let F := fun z => log (f z) - g x * z
  have hd (z : ℝ) (_ : z ∈ uIcc x y) : HasDerivWithinAt F (g z - g x) (uIcc x y) z := by
    simpa only [F, mul_one] using!
      ((h.deriv z).sub ((hasDerivAt_id' z).const_mul (g x))).hasDerivWithinAt (s := uIcc x y)
  have hb (z : ℝ) (hz : z ∈ uIcc x y) : ‖g z - g x‖ ≤ 2 * scale b ^ 2 * |y - x| :=
    (h.abs_slope_sub_le z x).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) (by positivity))
  have hs := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc (2 * scale b ^ 2), ← sq, sq_abs] at hs
  rwa [show log (f y) - log (f x) - g x * (y - x) = F y - F x by unfold F; ring]

theorem tangent (h : LogBound b f g) (x p : ℝ) :
    g x * p - 2 * scale b ^ 2 * p ^ 2 ≤ log (f (x + p)) - log (f x) := by
  have ht := h.taylor_le x (x + p)
  rw [add_sub_cancel_left] at ht
  linarith only [(abs_le.mp ht).1]

end LogBound

theorem radius_sub_le (hb : 0 < b) (hd : 0 < d) (x p : ℝ) :
    |radius b d (x + p) - radius b d x| ≤ |p| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] using
    (lipschitz_radius hb hd).dist_le_mul (x + p) x

theorem radius_taylor_le (hb : 0 < b) (hd : 0 < d) (x p : ℝ) :
    |radius b d (x + p) - radius b d x - speed b d x * p| ≤ scale b * p ^ 2 := by
  have h := (chart (d := fun _ : Unit => d) hb (fun _ => hd)).taylor_le () x (x + p)
  simp only [Function.comp_apply, sub_add_cancel_left, neg_sq] at h
  rwa [show radius b d (x + p) - radius b d x - speed b d x * p =
      -p * speed b d x - (radius b d x - radius b d (x + p)) by ring]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
