module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Step
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two radii on a common hyperboloid retain a gap proportional
to its height. The exact radial identities give the time translation
and the modular parameter for each of the two horizontal disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set

variable {u r p : ℝ}

def radius (u r : ℝ) := (sqrt (u^2+r^2)-u)/r

theorem radius_eq (hu : 0 < u) (hr : 0 < r) :
    radius u r = r/(u+sqrt (u^2+r^2)) := by
  rw [radius,div_eq_div_iff hr.ne' (by positivity)]
  linarith only [sq_sqrt (show 0 ≤ u^2+r^2 by positivity)]

theorem radius_mem (hu : 0 < u) (hr : 0 < r) : radius u r ∈ Ioo (0:ℝ) 1 := by
  have hh : r ≤ sqrt (u^2+r^2) := le_sqrt_of_sq_le (by linarith only [sq_nonneg u])
  rw [radius_eq hu hr]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hu,hh])⟩

theorem radius_height {u : ℝ} (hr : 0 < r) :
    2*u*radius u r = r*(1-radius u r ^ 2) := by
  have he : radius u r * r + u = sqrt (u^2+r^2) := by
    rw [radius,div_mul_cancel₀ _ hr.ne',sub_add_cancel]
  have hs := sq_sqrt (show 0 ≤ u^2+r^2 by positivity)
  rw [← he] at hs
  apply (mul_right_cancel₀ hr.ne')
  linarith only [hs]

theorem radial (hu : 0 < u) (hr : 0 < r) :
    2*u*radius u r / (1-radius u r ^ 2) = r ∧
      u*(1+radius u r ^ 2)/(1-radius u r ^ 2) = sqrt (u^2+r^2) := by
  obtain ⟨hp,hq⟩ := radius_mem hu hr
  have ha : 0 < 1-radius u r ^ 2 := by nlinarith only [hp,hq]
  have he := radius_height (u := u) hr
  refine ⟨(div_eq_iff ha.ne').mpr he,(div_eq_iff ha.ne').mpr ?_⟩
  have ht : sqrt (u^2+r^2) = radius u r*r + u := by
    rw [radius,div_mul_cancel₀ _ hr.ne',sub_add_cancel]
  rw [ht]
  linarith only [congrArg (fun x : ℝ => x * radius u r) he]

theorem rapidity (hu : 0 < u) (hr : 0 < r) :
    log ((1+radius u r)/(1-radius u r)) = arsinh (r/u) := by
  obtain ⟨hp,hq⟩ := radius_mem hu hr
  have he := radius_height (u := u) hr
  have hl : 0 < 1-radius u r := sub_pos.mpr hq
  apply sinh_injective
  rw [sinh_arsinh,sinh_eq,exp_neg,exp_log (by positivity),inv_div]
  field_simp
  linarith only [he]

theorem radius_gap (hu : 0 < u) (hl : u ≤ 1/8) :
    Strip (radius u 1) (radius u 2) u ∧
      u/4 ≤ radius u 2-radius u 1 ∧ radius u 2 ≤ 1-u/4 := by
  have h₂ := radius_mem hu two_pos
  have a : 1-u ≤ radius u 1 := by
    rw [radius,div_one]
    linarith only [le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ u^2+1^2 by linarith only [sq_nonneg u])]
  have b : 1-u/2 ≤ radius u 2 := by
    rw [radius,show 1-u/2 = (2-u)/2 by ring]
    exact div_le_div_of_nonneg_right (sub_le_sub (le_sqrt_of_sq_le
      (show (2:ℝ)^2 ≤ u^2+2^2 by linarith only [sq_nonneg u])) le_rfl) zero_le_two
  have h₃ := radius_height (u := u) one_pos
  have h₄ := radius_height (u := u) two_pos
  have c : radius u 1 ≤ 1-3*u/4 := by
    linarith only [sq_nonneg (radius u 1 - 1),h₃,mul_le_mul_of_nonneg_left a hu.le,
      mul_le_mul_of_nonneg_left hl hu.le,hu]
  exact ⟨⟨hu,hl,a,by linarith only [b,c,hu],h₂.2.le⟩,by linarith only [b,c],
    by linarith only [sq_nonneg (radius u 2 - 1),h₄,mul_le_mul_of_nonneg_left b hu.le,
      mul_le_mul_of_nonneg_left hl hu.le,hu]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
