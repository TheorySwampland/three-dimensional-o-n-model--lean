module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Central
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Even moments of a finite positive spectral measure with analytic
characteristic function. A centered second difference followed by Fatou
gives the next integrable power. Mathlib then differentiates the characteristic
function under the integral for the next step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Filter MeasureTheory Complex
open scoped Topology

/-- Fatou in L¹ for nonnegative approximants on a countably generated filter. -/
theorem fatou_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {u : ι → Ω → ℝ} {v : Ω → ℝ} {C : ℝ}
    (hi : ∀ i, Integrable (u i) μ) (hn : ∀ i x, 0 ≤ u i x)
    (hv : AEStronglyMeasurable v μ)
    (ht : ∀ x, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (hb : ∀ᶠ i in l, (∫ x, u i x ∂μ) ≤ C) :
    Integrable v μ ∧ (∫ x, v x ∂μ) ≤ C := by
  have hpos (x) : 0 ≤ v x := ge_of_tendsto (ht x) (Eventually.of_forall fun i => hn i x)
  obtain ⟨i,hiC⟩ := hb.exists
  have hC : 0 ≤ C := (integral_nonneg (hn i)).trans hiC
  have hl : eLpNorm v 1 μ ≤ ENNReal.ofReal C := by
    refine Lp.eLpNorm_le_of_ae_tendsto (f := u) (u := l) ?_
      (fun i => (hi i).aestronglyMeasurable) hv (Eventually.of_forall ht)
    filter_upwards [hb] with j hj
    rw [eLpNorm_one_eq_lintegral_eNorm (hi j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi j)]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn j _)] using ENNReal.ofReal_le_ofReal hj
  have hI : Integrable v μ :=
    memLp_one_iff_integrable.mp (hl.trans_lt ENNReal.ofReal_lt_top)
  rw [eLpNorm_one_eq_lintegral_eNorm hv,← ofReal_integral_norm_eq_lintegral_eNorm hI] at hl
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff hC).mp
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos _)] using hl)⟩

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℕ} {F : ℂ → ℂ}

theorem even_integrable (hm : MemLp id ((2*m : ℕ) : ENNReal) μ) :
    Integrable (fun x : ℝ => x^(2*m)) μ := by
  simpa only [id_eq,Real.norm_eq_abs,(even_two_mul m).pow_abs] using hm.integrable_norm_pow'

theorem even_cos_integrable (hm : MemLp id ((2*m : ℕ) : ENNReal) μ) (t : ℝ) :
    Integrable (fun x => x^(2*m) * Real.cos (t*x)) μ := by
  apply (even_integrable hm).mono' (by fun_prop)
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ((even_two_mul m).pow_nonneg x),
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right ((even_two_mul m).pow_nonneg _) (Real.abs_cos_le_one _)

theorem even_cos_trace (hF : AnalyticAt ℂ F 0)
    (he : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun μ)
    (hm : MemLp id ((2*m : ℕ) : ENNReal) μ) :
    ∀ᶠ t : ℝ in 𝓝 0, ((I^(2*m))⁻¹ * iteratedDeriv (2*m) F t).re =
      ∫ x, x^(2*m) * Real.cos (t*x) ∂μ := by
  filter_upwards [(real_jet hF he (2*m)).2] with t ht
  change iteratedDeriv (2*m) F t = iteratedDeriv (2*m) (charFun μ) t at ht
  rw [ht,iteratedDeriv_charFun hm,inv_mul_cancel_left₀ (pow_ne_zero _ I_ne_zero)]
  let G (x : ℝ) := (x:ℂ)^(2*m) * Complex.exp ((t:ℂ) * x * I)
  have hG : Integrable G μ := by
    apply (even_integrable hm).mono' (by unfold G; fun_prop)
    filter_upwards with x
    unfold G
    rw [norm_mul,← ofReal_mul,norm_exp_ofReal_mul_I,mul_one,norm_pow,norm_real,
      Real.norm_eq_abs,(even_two_mul m).pow_abs]
  change RCLike.re (∫ x, G x ∂μ) = _
  rw [← integral_re hG]
  apply integral_congr_ae
  filter_upwards with x
  change (G x).re = _
  unfold G
  rw [← ofReal_mul,← ofReal_pow,re_ofReal_mul,exp_ofReal_mul_I_re]

theorem even_central_integral (hm : MemLp id ((2*m : ℕ) : ENNReal) μ) (t : ℝ) :
    Integrable (fun x => x^(2*m) * centralWeight t x) μ ∧
      (∫ x, x^(2*m) * centralWeight t x ∂μ) =
        (2 * (∫ x, x^(2*m) ∂μ) - (∫ x, x^(2*m) * Real.cos (t*x) ∂μ) -
          (∫ x, x^(2*m) * Real.cos (-t*x) ∂μ)) / t^2 := by
  have he : (fun x : ℝ => x^(2*m) * centralWeight t x) =
      fun x => (2 * x^(2*m) - x^(2*m) * Real.cos (t*x) - x^(2*m) * Real.cos (-t*x))/t^2 := by
    funext x
    rw [centralWeight,neg_mul,Real.cos_neg]
    ring
  have h₀ := (even_integrable hm).const_mul 2
  have h₁ := even_cos_integrable hm t
  have h₂ := even_cos_integrable hm (-t)
  rw [he]
  refine ⟨((h₀.sub h₁).sub h₂).div_const _,?_⟩
  have hsub : Integrable (fun x => 2 * x^(2*m) - x^(2*m) * Real.cos (t*x)) μ := h₀.sub h₁
  rw [integral_div,integral_sub hsub h₂,integral_sub h₀ h₁,integral_const_mul]

theorem even_next (hF : AnalyticAt ℂ F 0)
    (he : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun μ)
    (hm : MemLp id ((2*m : ℕ) : ENNReal) μ) :
    MemLp id ((2*(m+1) : ℕ) : ENNReal) μ := by
  let G (z : ℂ) := (I^(2*m))⁻¹ * iteratedDeriv (2*m) F z
  have hG : AnalyticAt ℂ G 0 := analyticAt_const.mul (real_jet hF he (2*m)).1
  obtain ⟨C,hC⟩ := central_bounded hG
  have hc := even_cos_trace hF he hm
  have hz : (G 0).re = ∫ x, x^(2*m) ∂μ := by
    simpa [G] using hc.self_of_nhds
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [neg_zero] using hu.neg
  have he' : ∀ᶠ t : ℝ in 𝓝[≠] 0, (∫ x, x^(2*m) * centralWeight t x ∂μ) ≤ C := by
    filter_upwards [hC,hc.filter_mono nhdsWithin_le_nhds,ht.eventually hc] with t hC hpos hneg
    have hn : (G (-t)).re = ∫ x, x^(2*m) * Real.cos (-t*x) ∂μ := by
      simpa only [G,ofReal_neg] using hneg
    rw [(even_central_integral hm t).2,← hz,← hn,← hpos]
    exact hC
  have hi : Integrable (fun x : ℝ => x^(2*(m+1))) μ := by
    apply (fatou_bound (u := fun t x => x^(2*m) * centralWeight t x)
      (fun t => (even_central_integral hm t).1)
      (fun t x => mul_nonneg ((even_two_mul m).pow_nonneg x) (centralWeight_nonneg t x))
      (by fun_prop) _ he').1
    intro x
    rw [mul_add,mul_one,pow_add]
    exact (tendsto_centralWeight x).const_mul _
  apply (integrable_norm_rpow_iff (f := id) aestronglyMeasurable_id
    (by positivity) (ENNReal.natCast_ne_top _)).mp
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,id_eq,Real.norm_eq_abs,
    (even_two_mul (m+1)).pow_abs] using hi

/-- No prior moment or growth assumption on the measure. -/
theorem even_moments (hF : AnalyticAt ℂ F 0)
    (he : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun μ) (n : ℕ) :
    MemLp id ((2*n : ℕ) : ENNReal) μ := by
  induction n with
  | zero =>
    rw [mul_zero,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact aestronglyMeasurable_id
  | succ n ih => exact even_next hF he ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
