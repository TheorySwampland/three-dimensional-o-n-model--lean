module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Step
import Mathlib.Tactic

/-! A continuous cutoff separates the small central fluctuations from the fixed-precision exceptional event when the logarithmic field is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Angle (delta change_sub)

def cut (m d y : ℝ) := min 1 (max 0 ((|y-m| - d) / d))

theorem continuous_cut (m d : ℝ) : Continuous (cut m d) := by
  unfold cut
  fun_prop

variable {L H x y m d : ℝ}

theorem cut_zero (hd : 0 < d) (hy : |y-m| ≤ d) : cut m d y = 0 := by
  rw [cut, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd.le),
    min_eq_right zero_le_one]

theorem cut_one (hd : 0 < d) (hy : 2*d ≤ |y-m|) : cut m d y = 1 := by
  exact min_eq_left (((le_div_iff₀ hd).mpr (by linarith : 1*d ≤ |y-m| - d)).trans
    (le_max_right _ _))

theorem cut_range (m d y : ℝ) : cut m d y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem change_down (N : ℕ+) (hH : 0 ≤ H) (hL : H ≤ √L * (m/2))
    (hx : m/2 ≤ x) (hy : 0 ≤ y) :
    |delta N H 0 y - delta N H 0 x| ≤ √L * |y^2 - x^2| := by
  refine (change_sub _ _ _ _ _).trans ?_
  rw [abs_zero, zero_add, abs_of_nonneg hH, sq_sub_sq, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_left
    ((by linarith : m/2 ≤ y+x).trans (le_abs_self _)) (Real.sqrt_nonneg _))) (abs_nonneg _)

theorem down_lower (N : ℕ+) (hH : 0 ≤ H) (hL : H ≤ √L * (m/2))
    (hx : m/2 ≤ x) (hy : 0 ≤ y) :
    1 - √L * |y^2 - x^2| ≤ Angle.weight N H 0 x y :=
  le_trans (by linarith [(abs_le.mp (change_down N hH hL hx hy)).1])
    (Real.add_one_le_exp (delta N H 0 y - delta N H 0 x))

theorem down_near (N : ℕ+) (hH : 0 ≤ H) (hL : H ≤ √L * (m/2)) (hl : 0 < L)
    (hx : m/2 ≤ x) (hy : 0 ≤ y) (hd : H * (3*d) ≤ Real.log L / 2)
    (hx' : |x-m| ≤ d) (hy' : |y-m| ≤ 2*d) :
    Angle.weight N H 0 x y ≤ 1 + L * |y^2 - x^2| := by
  have he : |delta N H 0 y - delta N H 0 x| ≤ Real.log L / 2 := by
    refine (change_sub N H 0 x y).trans ?_
    rw [abs_zero, zero_add, abs_of_nonneg hH]
    refine (mul_le_mul_of_nonneg_left ?_ hH).trans hd
    linarith [abs_sub_le y m x, abs_sub_comm x m]
  have ht := exp_change ((abs_nonneg _).trans he) (abs_le.mp he).2
  have hu := ht.trans (mul_le_mul_of_nonneg_left (change_down N hH hL hx hy)
    (Real.exp_pos _).le)
  rw [show Real.exp (Real.log L / 2) = √L by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hl]; congr 1; ring,
    ← mul_assoc, Real.mul_self_sqrt hl.le] at hu
  unfold Angle.weight
  linarith [(abs_le.mp hu).2]

theorem down_upper (N : ℕ+) (hH : 0 ≤ H) (hL : H ≤ √L * (m/2)) (hl : 0 < L)
    (hm : m/2 ≤ x) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (hd' : H * (3*d) ≤ Real.log L / 2) (hx' : |x-m| ≤ d) :
    |y^2 - x^2| * Angle.weight N H 0 x y ≤
      |y^2 - x^2| + L * (y^2 - x^2)^2 + cut m d y * Angle.weight N H 0 x y := by
  rcases le_total |y-m| (2*d) with he | he
  · have h := mul_le_mul_of_nonneg_left (down_near N hH hL hl hm hy.1 hd' hx' he)
      (abs_nonneg (y^2 - x^2))
    rw [mul_add, mul_one, mul_left_comm, ← sq, sq_abs] at h
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (cut_range m d y).1
      (Angle.weight_pos _ _ _ _ _).le))
  · rw [cut_one hd he, one_mul]
    have h : |y^2 - x^2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    exact (mul_le_of_le_one_left (Angle.weight_pos _ _ _ _ _).le h).trans
      (le_add_of_nonneg_left (by positivity))


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
