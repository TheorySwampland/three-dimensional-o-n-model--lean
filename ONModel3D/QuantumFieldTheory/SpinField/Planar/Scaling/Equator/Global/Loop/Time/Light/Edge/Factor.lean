module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A scalar comparison for normalized sibling amplitudes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Complex

theorem ratio_inv {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c)
    (hab : a ≤ c*b) (hba : b ≤ c*a) : a⁻¹ ≤ c*b⁻¹ := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  rcases ha.eq_or_lt with h|h
  · rw [← h,inv_zero]
    positivity
  have hbp : 0 < b := pos_of_mul_pos_right (h.trans_le hab) hc'.le
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ h hbp,one_mul]
  exact hba

theorem ratio_root {a b c : ℝ} (hb : 0 ≤ b) (hc : 1 ≤ c)
    (hab : a ≤ c*b) : Real.sqrt a ≤ c*Real.sqrt b := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hs : c ≤ c^2 := by rw [sq]; exact le_mul_of_one_le_left hc' hc
  refine (Real.sqrt_le_sqrt (hab.trans (mul_le_mul_of_nonneg_right hs hb))).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc']

theorem rel_abs {a b d : ℝ} (hd : 1 ≤ d) (hab : a ≤ d*b) (hba : b ≤ d*a) :
    |a-b| ≤ (d-1)*a := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hba]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hab,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd)]

theorem ratio_error {a b c G H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c)
    (hab : a ≤ c^3*b) (hba : b ≤ c^3*a) {g h : ℂ}
    (hg : ‖g‖ ≤ G) (hH : 0 ≤ H) (hgh : ‖g-h‖ ≤ 2*(c-1)*H) :
    ‖(a:ℂ)*g - (b:ℂ)*h‖ ≤ (c^3-1)*(a*G + 2*(b*H)) := by
  have hc' : 1 ≤ c^3 := one_le_pow₀ hc
  have hl : c ≤ c^3 := by simpa only [pow_one] using pow_le_pow_right₀ hc (by norm_num : 1 ≤ (3:ℕ))
  rw [show (a:ℂ)*g-(b:ℂ)*h = ((a:ℂ)-b)*g+(b:ℂ)*(g-h) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← ofReal_sub,norm_real,norm_real,Real.norm_eq_abs,Real.norm_of_nonneg hb]
  refine (add_le_add (mul_le_mul (rel_abs hc' hab hba) hg (norm_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hc') ha)) (mul_le_mul_of_nonneg_left hgh hb)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hb hH)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
