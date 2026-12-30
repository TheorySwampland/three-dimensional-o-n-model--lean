module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Unit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform bounds for the smooth unit. The ratio of the units at two
lengths is bounded below, and above by the power three quarters of the
ratio of the lengths. Every logarithmic derivative is bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory Filter Set Real
open NonGaussian.Threshold (axial)
open scoped Topology Convolution ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : ℝ → ℝ}

theorem bump_nonneg (v : ℝ) : 0 ≤ bump v := window.nonneg_normed v

theorem bump_even (v : ℝ) : bump (-v) = bump v := window.normed_neg v

theorem bump_smooth : ContDiff ℝ ∞ bump := window.contDiff_normed

theorem bump_compact : HasCompactSupport bump := window.hasCompactSupport_normed

theorem bump_integral : ∫ v, bump v = 1 := window.integral_normed

theorem bump_support {v : ℝ} (hv : 1 < |v|) : bump v = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  rw [bump,window.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  exact not_le.mpr hv

theorem smooth_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : ℝ → ℝ) (t : ℝ) :
    smooth ν f t = ∫ v, f v * level ν (t-v) := rfl

theorem smooth_integrable (hν : IsFreeBoundaryState betaChi ν) (hf : Continuous f)
    (hc : HasCompactSupport f) (t : ℝ) : Integrable fun v => f v * level ν (t-v) :=
  hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf (integrable_level hν) t

theorem smooth_contDiff (hν : IsFreeBoundaryState betaChi ν) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (smooth ν f) :=
  hc.contDiff_convolution_left _ hf (integrable_level hν)

theorem smooth_deriv (hν : IsFreeBoundaryState betaChi ν) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (t : ℝ) : HasDerivAt (smooth ν f) (smooth ν (deriv f) t) t :=
  hc.hasDerivAt_convolution_left _ (hf.of_le (by exact_mod_cast le_top)) (integrable_level hν) t

private theorem weighted_le (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ v, 1 < |v| → f v = 0) {g : ℝ → ℝ} {A : ℝ} (hg : ∀ v, |v| ≤ 1 → |g v| ≤ A) :
    |∫ v, f v * g v| ≤ A * ∫ v, |f v| := by
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((hf.abs.integrable_of_hasCompactSupport hc.abs).const_mul A) (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  rcases le_or_gt |v| 1 with h | h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hg v h) (abs_nonneg _)
  · rw [hs v h,abs_zero,zero_mul,mul_zero]

/-- A test of mean zero sees only the increments of the level. -/
theorem smooth_zero (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      (∀ v, 1 < |v| → f v = 0) → (∫ v, f v) = 0 → ∀ t, |smooth ν f t| ≤ C * ∫ v, |f v| := by
  obtain ⟨C,hC,h⟩ := level_near hν
  refine ⟨C+3/2,by positivity,fun {f} hf hc hs hz t => ?_⟩
  have he : smooth ν f t = ∫ v, f v * (level ν (t-v) - level ν t) := by
    simp_rw [mul_sub]
    rw [integral_sub (smooth_integrable hν hf hc t)
      ((hf.integrable_of_hasCompactSupport hc).mul_const _),integral_mul_const,hz,zero_mul,sub_zero]
    rfl
  rw [he]
  refine weighted_le hf hc hs fun v hv => ?_
  have hx := h t (-v)
  rw [abs_neg,← sub_eq_add_neg] at hx
  linarith only [hx,hv]

theorem smooth_bump (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, |smooth ν bump t - level ν t| ≤ C := by
  obtain ⟨C,hC,h⟩ := level_near hν
  refine ⟨C+3/2,by positivity,fun t => ?_⟩
  have hb := bump_smooth.continuous
  have he : smooth ν bump t - level ν t = ∫ v, bump v * (level ν (t-v) - level ν t) := by
    simp_rw [mul_sub]
    rw [integral_sub (smooth_integrable hν hb bump_compact t)
      ((hb.integrable_of_hasCompactSupport bump_compact).mul_const _),integral_mul_const,
      bump_integral,one_mul]
    rfl
  rw [he]
  refine (weighted_le (A := C+3/2) hb bump_compact (fun _ => bump_support) fun v hv => ?_).trans_eq ?_
  · have hx := h t (-v)
    rw [abs_neg,← sub_eq_add_neg] at hx
    linarith only [hx,hv]
  · simp_rw [abs_of_nonneg (bump_nonneg _)]
    rw [bump_integral,mul_one]

theorem amp_ratio (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t l : ℝ, 0 ≤ l →
      C⁻¹ ≤ amp ν t / amp ν (t+l) ∧ amp ν t / amp ν (t+l) ≤ C * exp (3/4*l) := by
  obtain ⟨C,hC,h⟩ := level_step hν
  refine ⟨exp (C/2),one_le_exp (by positivity),fun t l hl => ?_⟩
  have hb := bump_smooth.continuous
  have he : smooth ν bump t - smooth ν bump (t+l) =
      ∫ v, bump v * (level ν (t-v) - level ν (t-v+l)) := by
    simp_rw [mul_sub,sub_add_eq_add_sub]
    rw [integral_sub (smooth_integrable hν hb bump_compact t)
      (smooth_integrable hν hb bump_compact (t+l))]
    rfl
  have hi : Integrable fun v => bump v * (level ν (t-v) - level ν (t-v+l)) := by
    simp_rw [mul_sub,sub_add_eq_add_sub]
    exact (smooth_integrable hν hb bump_compact t).sub (smooth_integrable hν hb bump_compact (t+l))
  have hj (A : ℝ) : Integrable fun v => bump v * A :=
    (hb.integrable_of_hasCompactSupport bump_compact).mul_const A
  have hm (A : ℝ) : ∫ v, bump v * A = A := by rw [integral_mul_const,bump_integral,one_mul]
  have h₁ : -C ≤ smooth ν bump t - smooth ν bump (t+l) := by
    rw [he,← hm (-C)]
    exact integral_mono (hj _) hi fun v => mul_le_mul_of_nonneg_left (h _ _ hl).1 (bump_nonneg v)
  have h₂ : smooth ν bump t - smooth ν bump (t+l) ≤ C+3/2*l := by
    rw [he,← hm (C+3/2*l)]
    exact integral_mono hi (hj _) fun v => mul_le_mul_of_nonneg_left (h _ _ hl).2 (bump_nonneg v)
  rw [amp,amp,← exp_sub,← exp_neg,← exp_add,exp_le_exp,exp_le_exp]
  constructor <;> linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
