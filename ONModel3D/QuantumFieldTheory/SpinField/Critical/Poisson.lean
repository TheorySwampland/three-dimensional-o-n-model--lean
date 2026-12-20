module

public import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! The real Poisson density on a circle of angles, with respect to
Lebesgue measure on [-π,π]. Its nth Fourier coefficient is t^n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set Real

def poissonDenom (t θ : ℝ) : ℝ := (1-t)^2 + 2*t*(1-Real.cos θ)

def poissonDensity (t θ : ℝ) : ℝ := (2*π)⁻¹ * ((1-t^2) / poissonDenom t θ)

theorem poissonDenom_pos {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (θ : ℝ) :
    0 < poissonDenom t θ :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr ht'))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ)))

theorem poissonDenom_eq (t θ : ℝ) :
    ‖circleMap 0 1 θ - (t:ℂ)‖^2 = poissonDenom t θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, circleMap_zero, Complex.ofReal_one, one_mul,
    Complex.norm_exp_ofReal_mul_I,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
  unfold poissonDenom
  ring

theorem poissonDensity_even (t θ : ℝ) : poissonDensity t (-θ) = poissonDensity t θ := by
  simp [poissonDensity,poissonDenom]

theorem poissonDensity_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (θ : ℝ) :
    0 ≤ poissonDensity t θ := by
  have h := sub_nonneg.mpr (Real.cos_le_one θ)
  have h' : 0 ≤ 1-t^2 := by nlinarith
  unfold poissonDensity poissonDenom
  positivity

theorem continuous_poissonDensity {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Continuous (poissonDensity t) := by
  unfold poissonDensity
  exact continuous_const.mul (continuous_const.div
    (by unfold poissonDenom; fun_prop) (fun θ => (poissonDenom_pos ht ht' θ).ne'))

theorem poisson_integral_mode {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) :
    (∫ θ in Icc (-π) π, poissonDensity t θ • (circleMap 0 1 θ)^n) = (t:ℂ)^n := by
  have hc : DiffContOnCl ℂ (fun z : ℂ => z^n) (Metric.ball 0 1) :=
    (differentiable_id.pow n).diffContOnCl
  have hm : (t:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball,Complex.norm_real,abs_of_nonneg ht] using ht'
  have h := hc.circleAverage_poissonKernel_smul' hm
  let g (z : ℂ) := ((‖z-0‖^2 - ‖(t:ℂ)-0‖^2) / ‖z-0-((t:ℂ)-0)‖^2) • z^n
  change Real.circleAverage g 0 1 = (t:ℂ)^n at h
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => g (circleMap 0 1 θ)),
    zero_add,show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    ← integral_Icc_eq_integral_Ioc,← integral_smul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with θ
  simp only [g,sub_zero,poissonDenom_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← smul_assoc,smul_eq_mul,poissonDensity]
  rw [circleMap_zero,Complex.ofReal_one,one_mul,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem poisson_integral {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (∫ θ in Icc (-π) π, poissonDensity t θ) = 1 := by
  have h := poisson_integral_mode ht ht' 0
  simpa only [pow_zero,Complex.real_smul,mul_one,integral_complex_ofReal,
    Complex.ofReal_eq_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
