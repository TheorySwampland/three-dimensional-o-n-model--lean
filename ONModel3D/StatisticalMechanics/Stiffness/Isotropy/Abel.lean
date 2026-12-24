module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Poisson
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Mixture
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.SpecificLimits.Normed

/-! Abel sums of cosine coefficients. The Poisson average of an integrable
function converges at each interior point of continuity, and its even part is
the damped cosine series of the function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Real
open scoped Topology
open QuantumFieldTheory.SpinField.Critical (poissonDensity poissonDenom poissonDenom_pos
  poissonDensity_nonneg continuous_poissonDensity poisson_integral)

/-- The Poisson average on the circle of angles. -/
def abel (f : ℝ → ℝ) (r θ : ℝ) : ℝ := ∫ φ in Icc (-π) π, poissonDensity r (θ - φ) * f φ

theorem hasSum_mode {η : ℝ} (hη : |η| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => η^n * Real.cos ((n + 1) * θ)) (mode η (Real.cos θ)) := by
  have hz : ‖(η : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left
    (Complex.exp (θ * Complex.I)))
  have he : (Complex.exp (θ * Complex.I) * (1 - (η : ℂ) * Complex.exp (θ * Complex.I))⁻¹).re =
      mode η (Real.cos θ) := by
    have hn : Complex.normSq (1 - (η : ℂ) * Complex.exp (θ * Complex.I)) = denom η (Real.cos θ) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      rw [denom]
      linear_combination η^2 * Real.sin_sq_add_cos_sq θ
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hn, mode]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rw [mul_div_assoc', mul_div_assoc', ← sub_div]
    congr 1
    linear_combination -η * Real.sin_sq_add_cos_sq θ
  rw [he] at hs
  refine hs.congr_fun fun n => ?_
  rw [mul_pow, ← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul,
    show (θ : ℂ) * Complex.I + n * (θ * Complex.I) = ((n + 1) * θ : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]

theorem poisson_eq (r τ : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    poissonDensity r τ = (2 * π)⁻¹ * (1 + 2 * (r * mode r (Real.cos τ))) := by
  have hd : poissonDenom r τ = denom r (Real.cos τ) := by
    unfold poissonDenom denom
    ring
  have hp := (hd ▸ poissonDenom_pos h₀ h₁ τ).ne'
  rw [poissonDensity, hd, mode]
  congr 1
  field_simp
  unfold denom
  ring

private theorem integral_poisson_shift {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (θ : ℝ) :
    (∫ φ in Icc (-π) π, poissonDensity r (θ - φ)) = 1 := by
  have hp : Function.Periodic (poissonDensity r) (2 * π) := by
    intro τ
    simp [poissonDensity, poissonDenom]
  have h := poisson_integral h₀ h₁
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])] at h ⊢
  rw [intervalIntegral.integral_comp_sub_left]
  have := hp.intervalIntegral_add_eq (θ - π) (-π)
  rw [show θ - π + 2 * π = θ - -π by ring, show -π + 2 * π = π by ring] at this
  rw [this, h]

private theorem uniform_decay {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) {u : Set ℝ} (hu : IsOpen u)
    (hm : θ ∈ u) : TendstoUniformlyOn (fun r φ => poissonDensity r (θ - φ)) 0 (𝓝[<] 1)
      (Icc (-π) π \ u) := by
  have hc : IsCompact (Icc (-π) π \ u) := isCompact_Icc.diff hu
  obtain ⟨δ, hδ, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ Icc (-π) π \ u, δ ≤ 1 - Real.cos (θ - φ) := by
    rcases (Icc (-π) π \ u).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hn
      (by fun_prop : ContinuousOn (fun φ => 1 - Real.cos (θ - φ)) _)
    refine ⟨_, sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_), hmin⟩
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, hx.1.2]) (by linarith [hθ.2, hx.1.1])).mp h1
    exact hx.2 (by rwa [← sub_eq_zero.mp this])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hl : Tendsto (fun r : ℝ => (2 * π)⁻¹ * ((1 - r^2) / δ)) (𝓝[<] 1) (𝓝 0) := by
    have : Continuous fun r : ℝ => (2 * π)⁻¹ * ((1 - r^2) / δ) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [hl.eventually (gt_mem_nhds hε),
    Ico_mem_nhdsLT (by norm_num : (1/2 : ℝ) < 1)] with r hr hr' φ hφ
  have h₀ : 0 ≤ r := by linarith [hr'.1]
  rw [Pi.zero_apply, dist_comm, dist_zero_right, Real.norm_of_nonneg (poissonDensity_nonneg h₀ hr'.2.le _)]
  refine lt_of_le_of_lt ?_ hr
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ?_ hδ ?_) (by positivity)
  · nlinarith [hr'.2]
  · have := hb φ hφ
    unfold poissonDenom
    nlinarith [sq_nonneg (1 - r), hr'.1]

theorem tendsto_abel {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π)) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π)
    (hc : ContinuousAt f θ) : Tendsto (fun r => abel f r θ) (𝓝[<] 1) (𝓝 (f θ)) := by
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT one_pos
  refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto (x₀ := θ)
    measurableSet_Icc measurableSet_Icc subset_rfl self_mem_nhdsWithin measure_Icc_lt_top.ne
    (he.mono fun r hr φ _ => poissonDensity_nonneg hr.1 hr.2.le _)
    (fun u hu hm => uniform_decay hθ hu hm)
    (tendsto_const_nhds.congr' (he.mono fun r hr => (integral_poisson_shift hr.1 hr.2 θ).symm))
    (he.mono fun r hr => ?_) hf (hc.mono_left nhdsWithin_le_nhds)
  exact ((continuous_poissonDensity hr.1 hr.2).comp (continuous_const.sub continuous_id)).aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
