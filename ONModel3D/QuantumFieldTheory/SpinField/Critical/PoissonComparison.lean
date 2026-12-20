module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Poisson
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! The two monotonicity statements of infrared/scale.md. Concavity
of sine controls the square-weighted density up to the endpoint π. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set Real

variable {t x y : ℝ}

theorem cosine_gap_compare (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π) :
    x^2 * (1 - Real.cos y) ≤ y^2 * (1 - Real.cos x) := by
  have hy' := hx.trans_le hxy
  have h1 : x / y ≤ 1 := (div_le_one hy').mpr hxy
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    (show y/2 ∈ Icc (0:ℝ) π from ⟨by positivity,by linarith⟩)
    (sub_nonneg.mpr h1) (div_nonneg hx.le hy'.le) (by ring)
  simp only [smul_eq_mul,mul_zero,Real.sin_zero,zero_add] at h
  rw [show x/y * (y/2) = x/2 by field_simp,div_mul_eq_mul_div,(div_le_iff₀ hy')] at h
  have h2 := pow_le_pow_left₀ (mul_nonneg hx.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))) h 2
  rw [mul_pow,mul_pow,Real.sin_sq_eq_half_sub,Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h2
  linarith only [h2]

theorem poissonDensity_decreasing (ht : 0 ≤ t) (ht' : t < 1) :
    AntitoneOn (poissonDensity t) (Icc 0 π) := by
  intro x hx y hy hxy
  have hd : poissonDenom t x ≤ poissonDenom t y :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.strictAntiOn_cos.antitoneOn hx hy hxy) _) (by positivity))
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by nlinarith) (poissonDenom_pos ht ht' x) hd) (by positivity)

theorem poissonDensity_weighted (ht : 0 ≤ t) (ht' : t < 1) :
    MonotoneOn (fun x => x^2 * poissonDensity t x) (Ioc 0 π) := by
  intro x hx y hy hxy
  have hd : x^2 * poissonDenom t y ≤ y^2 * poissonDenom t x := by
    have h1 := mul_le_mul_of_nonneg_left (cosine_gap_compare hx.1 hxy hy.2)
      (show 0 ≤ 2*t by positivity)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hxy 2) (sq_nonneg (1-t))
    unfold poissonDenom
    linarith only [h1,h2]
  have hnum : 0 ≤ 1-t^2 := by nlinarith
  simp only [poissonDensity,← mul_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (poissonDenom_pos ht ht' x) (poissonDenom_pos ht ht' y)).mpr
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (2*π)⁻¹ * (1-t^2) by positivity)]

/-- Uniform bound at each fixed nonzero angle, including all t near 1. -/
theorem poissonDensity_bound (ht : 0 ≤ t) (hx : x ∈ Ioc (0:ℝ) π) :
    poissonDensity t x ≤ (2*π)⁻¹ * (1 / ((1-Real.cos x)/2)) := by
  have hc : 0 < 1 - Real.cos x := by
    simpa using Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      ⟨hx.1.le,hx.2⟩ hx.1
  have hd : (1 - Real.cos x)/2 ≤ poissonDenom t x := by
    have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) (sq_nonneg (1-t))
    have h2 := mul_nonneg (sq_nonneg t) hc.le
    unfold poissonDenom
    linarith only [h1,h2,mul_nonneg ht hc.le]
  have hd' : 0 < (1 - Real.cos x)/2 := by positivity
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg t)) (hd'.le.trans hd)).trans
      (div_le_div_of_nonneg_left zero_le_one hd' hd)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
