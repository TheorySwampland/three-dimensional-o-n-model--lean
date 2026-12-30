module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Horizon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exponential prediction panel contains every polynomial test
radius needed for the signed interior estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Filter Real Meet
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (depth_room)

variable {σ : Type*} {F : Filter σ} {y : σ → ℝ} {K S : σ → ℕ} {H : ℝ} {R : ℕ}

private theorem polynomial {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hH : 1 ≤ H) (hu : 4*H*x ≤ 1) :
    1+H*(1+(x^3)⁻¹+(1-log x)) ≤ exp (4*(1-log x)) := by
  have h₁ : 1-log x ≤ x⁻¹ := by
    have h := Real.add_one_le_exp (-log x)
    rw [Real.exp_neg,Real.exp_log hx] at h
    linarith only [h]
  have h₂ : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx'
  have h₃ : x⁻¹ ≤ (x^3)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one hx.le hx' (by decide))
  have h₄ := h₂.trans h₃
  have h₅ : 1 ≤ H*(x^3)⁻¹ := one_le_mul_of_one_le_of_one_le hH h₄
  have h₆ : 1+(x^3)⁻¹+(1-log x) ≤ 3*(x^3)⁻¹ := by linarith only [h₄,h₁,h₃]
  calc
    _ ≤ 4*H*(x^3)⁻¹ := by
      linarith only [h₅,mul_le_mul_of_nonneg_left h₆ (zero_le_one.trans hH)]
    _ ≤ (x^4)⁻¹ := by field_simp; exact hu
    _ = exp (-(4*log x)) := by
      rw [Real.exp_neg,show 4*log x = log (x^4) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem support (hy : PositiveScale F y) (hK : K = depth y R) (hR : 4 ≤ R)
    (he : ∀ᶠ s in F, exp (K s) ≤ 1+(S s:ℝ)) (hH : 1 ≤ H) :
    ∀ᶠ s in F, H*(1+(y s^3)⁻¹+(1-log (y s))) ≤ S s := by
  have h₀ := (hy.zero.const_mul (4*H))
  rw [mul_zero] at h₀
  subst K
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,h₀.eventually_le_const one_pos,
    depth_room hy (show (4:ℝ) ≤ R by exact_mod_cast hR),he] with s hs hs' ht hR h
  exact le_of_add_le_add_left ((polynomial hs hs' hH ht).trans ((Real.exp_le_exp.mpr hR).trans h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
