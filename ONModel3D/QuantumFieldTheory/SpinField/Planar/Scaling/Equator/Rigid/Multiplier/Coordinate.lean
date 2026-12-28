module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Rim
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded holomorphic coordinate on both closed half-strips. The
real diameter and semicircle formulas retain the sign of imaginary
time in the lower half-strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set Complex
open scoped Real

def disk (z : ℂ) := (Complex.exp (z / 2) - 1) / (Complex.exp (z / 2) + 1)

def base (t : ℝ) := (Real.exp (t / 2) - 1) / (Real.exp (t / 2) + 1)

def ratio (t : ℝ) := 1 / (1 + Real.exp t)

variable {z : ℂ}

private theorem exp_right (hz : |z.im| ≤ π) : 0 ≤ (Complex.exp (z / 2)).re := by
  rw [exp_re, div_ofNat_im]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp hz).1])
      (by linarith [(abs_le.mp hz).2]))

theorem disk_ne (hz : |z.im| ≤ π) : Complex.exp (z / 2) + 1 ≠ 0 := by
  have h : 0 < (Complex.exp (z / 2) + 1).re := by
    rw [add_re, one_re]
    exact add_pos_of_nonneg_of_pos (exp_right hz) one_pos
  exact fun he => h.ne' (by rw [he, zero_re])

theorem disk_norm (hz : |z.im| ≤ π) : ‖disk z‖ ≤ 1 := by
  rw [disk, norm_div, div_le_iff₀ (norm_pos_iff.mpr (disk_ne hz)), one_mul,
    Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero]
  nlinarith only [exp_right hz]

theorem disk_diff (hz : |z.im| ≤ π) : DifferentiableAt ℂ disk z := by
  exact ((differentiableAt_id.div_const (2 : ℂ)).cexp.sub_const 1).div
    ((differentiableAt_id.div_const (2 : ℂ)).cexp.add_const 1) (disk_ne hz)

@[simp] theorem disk_zero : disk 0 = 0 := by simp [disk]

theorem disk_deriv : HasDerivAt disk (1 / 4) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).div_const 2).cexp
  convert! (h.sub_const 1).div (h.add_const 1) (disk_ne (by simpa using Real.pi_pos.le)) using 1
  norm_num

theorem disk_base (t : ℝ) : disk t = base t := by simp [disk, base, ofReal_exp]

theorem ratio_mem (t : ℝ) : ratio t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by unfold ratio; positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact lt_add_of_pos_right 1 (Real.exp_pos t)

theorem ratio_height (t : ℝ) : height (ratio t) = 2 * Real.exp (t / 2) / (1 + Real.exp t) := by
  have ha : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add, add_halves]
  have he : ratio t * (1 - ratio t) = (Real.exp (t / 2) / (1 + Real.exp t)) ^ 2 := by
    unfold ratio
    rw [div_pow, ha]
    field_simp
    ring
  rw [height, he, Real.sqrt_sq (by positivity), mul_div_assoc]

theorem disk_rim (t : ℝ) : disk ((t : ℂ) - π * I) = rim (ratio t) := by
  have hne := disk_ne (z := (t : ℂ) - π * I) (by simp)
  have he : Complex.exp (((t : ℂ) - π * I) / 2) = Real.exp (t / 2) * (-I) := by
    rw [show ((t : ℂ) - π * I) / 2 = ((t / 2 : ℝ) : ℂ) + (-(π : ℂ)) / 2 * I by
      push_cast; ring, Complex.exp_add, exp_neg_pi_div_two_mul_I, ofReal_exp]
  have ha : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
  rw [disk, div_eq_iff hne, he]
  apply Complex.ext
  · simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im,
      one_re, one_im, add_re, add_im, rim_re, rim_im, ratio_height]
    unfold ratio
    field_simp
    nlinarith only [ha]
  simp only [sub_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im,
    one_re, one_im, add_re, add_im, rim_re, rim_im, ratio_height]
  unfold ratio
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
