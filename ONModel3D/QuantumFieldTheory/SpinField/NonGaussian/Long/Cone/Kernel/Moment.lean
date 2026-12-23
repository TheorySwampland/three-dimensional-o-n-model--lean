module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Moment determinacy for finite laws on the half line whose moments of order j are bounded by a multiple of j! C^j. The moment generating function is a power series near zero and extends analytically to the left half plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Nat

/-- A finite law on the half line with moments of order j equal to j! m j. -/
structure Moments (ρ : Measure ℝ) (m : ℕ → ℝ) : Prop where
  finite : IsFiniteMeasure ρ
  nonneg : ∀ᵐ t ∂ρ, 0 ≤ t
  integrable : ∀ j : ℕ, Integrable (fun t => t^j) ρ
  value : ∀ j : ℕ, ∫ t, t^j ∂ρ = j ! * m j

/-- Geometric growth of the normalized moments. -/
def Tame (m : ℕ → ℝ) (C : ℝ) := ∃ A : ℝ, ∀ j : ℕ, |m j| ≤ A * C^j

variable {ρ σ : Measure ℝ} {m : ℕ → ℝ} {C s : ℝ}

theorem Moments.exp_integrable (h : Moments ρ m) (hm : Tame m C) (hC : 0 < C)
    (hs : s < C⁻¹) : Integrable (fun t => Real.exp (s*t)) ρ := by
  have := h.finite
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (s*t)) ρ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rcases le_total s 0 with h0 | h0
  · refine (integrable_const (1:ℝ)).mono' hmeas ?_
    filter_upwards [h.nonneg] with t ht
    rw [Real.norm_eq_abs,Real.abs_exp]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h0 ht)
  obtain ⟨A,hA⟩ := hm
  have hq : s*C < 1 := by rwa [← lt_div_iff₀ hC,one_div]
  have hq0 : 0 ≤ s*C := mul_nonneg h0 hC.le
  have hsum : Summable fun j : ℕ => A * (s*C)^j := (summable_geometric_of_lt_one hq0 hq).mul_left A
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  refine ⟨hmeas,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hterm (j : ℕ) : (∫⁻ t, ENNReal.ofReal ((s*t)^j / j !) ∂ρ) ≤ ENNReal.ofReal (A * (s*C)^j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [mul_pow]
      rw [integral_div,integral_const_mul,h.value]
      have hf : (0:ℝ) < j ! := by positivity
      rw [show s^j * (j ! * m j) / j ! = s^j * m j by field_simp]
      calc s^j * m j ≤ s^j * (A*C^j) := by
            gcongr
            exact (le_abs_self _).trans (hA j)
        _ = _ := by ring
    · simp_rw [mul_pow]
      exact ((h.integrable j).const_mul _).div_const _
    · filter_upwards [h.nonneg] with t ht
      positivity
  calc (∫⁻ t, ENNReal.ofReal ‖Real.exp (s*t)‖ ∂ρ)
      = ∫⁻ t, ∑' j : ℕ, ENNReal.ofReal ((s*t)^j / j !) ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h.nonneg] with t ht
        rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
        exact ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          (NormedSpace.expSeries_div_summable (s*t))
    _ = ∑' j : ℕ, ∫⁻ t, ENNReal.ofReal ((s*t)^j / j !) ∂ρ :=
        lintegral_tsum fun j => (by fun_prop)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (A * (s*C)^j) := tsum_le_tsum hterm
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
        exact ENNReal.ofReal_lt_top

theorem Moments.interior (h : Moments ρ m) (hm : Tame m C) (hC : 0 < C) (hs : s < C⁻¹) :
    s ∈ interior (integrableExpSet id ρ) :=
  mem_interior.mpr ⟨Iio C⁻¹,fun _ ht => h.exp_integrable hm hC ht,isOpen_Iio,hs⟩

/-- Near zero the moment generating function is the power series of the normalized moments. -/
theorem Moments.series (h : Moments ρ m) (hm : Tame m C) (hC : 0 < C) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasSum (fun j => s^j * m j) (mgf id ρ s) := by
  have hp := hasFPowerSeriesAt_mgf (h.interior hm hC (inv_pos.mpr hC))
  filter_upwards [hp.eventually_hasSum] with s hs
  rw [zero_add] at hs
  refine hs.congr_fun fun j => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [zero_mul,Real.exp_zero,mul_one,id,smul_eq_mul,h.value]
  have hf : (j ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- Two laws with the same tame moments coincide. -/
theorem Moments.unique (h : Moments ρ m) (h' : Moments σ m) (hm : Tame m C) (hC : 0 < C) :
    ρ = σ := by
  have := h.finite
  have := h'.finite
  let S : Set ℂ := {z | z.re < C⁻¹}
  have hr : AnalyticOnNhd ℂ (complexMGF id ρ) S := fun z hz =>
    analyticAt_complexMGF (h.interior hm hC hz)
  have hq : AnalyticOnNhd ℂ (complexMGF id σ) S := fun z hz =>
    analyticAt_complexMGF (h'.interior hm hC hz)
  have hS : IsPreconnected S := (convex_halfSpace_re_lt C⁻¹).isPreconnected
  have h0 : (0:ℂ) ∈ S := by simpa [S] using inv_pos.mpr hC
  have hf : ∃ᶠ z in 𝓝[≠] (0:ℂ), complexMGF id ρ z = complexMGF id σ z := by
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.mpr hx
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [(h.series hm hC).filter_mono nhdsWithin_le_nhds,
      (h'.series hm hC).filter_mono nhdsWithin_le_nhds] with s ha hb
    rw [complexMGF_ofReal,complexMGF_ofReal,ha.unique hb]
  have he := hr.eqOn_of_preconnected_of_frequently_eq hq hS h0 hf
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  exact he (by simpa [S] using inv_pos.mpr hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
