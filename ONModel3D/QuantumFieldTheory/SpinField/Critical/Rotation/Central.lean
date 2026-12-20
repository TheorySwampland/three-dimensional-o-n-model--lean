module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Centered differences for a real trace through the origin. The
analytic side is bounded by a twice iterated divided difference, and the
positive Fourier multiplier converges pointwise to the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Filter Complex
open scoped Topology

variable {F : ℂ → ℂ} {f : ℝ → ℂ}

/-- Complex derivatives remain the ordinary derivatives of the real trace
on some neighborhood of zero, for each fixed order. -/
theorem real_jet (hF : AnalyticAt ℂ F 0)
    (hf : (fun x : ℝ => F x) =ᶠ[𝓝 0] f) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n F) 0 ∧
      (fun x : ℝ => iteratedDeriv n F x) =ᶠ[𝓝 0] iteratedDeriv n f := by
  induction n with
  | zero => simpa using And.intro hF hf
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    refine ⟨ih.1.deriv,?_⟩
    have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa only [ofReal_zero] using continuous_ofReal.tendsto 0
    apply EventuallyEq.trans _ ih.2.deriv
    filter_upwards [ht.eventually ih.1.eventually_analyticAt] with x hx
    exact hx.differentiableAt.hasDerivAt.comp_ofReal.deriv.symm

/-- Only boundedness of the second difference is needed for the Fatou step. -/
theorem central_bounded (hF : AnalyticAt ℂ F 0) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (2 * (F 0).re - (F t).re - (F (-t)).re) / t^2 ≤ C := by
  let H := dslope (dslope F 0) 0
  have h₂ : ContinuousAt H 0 := ((hF.dslope 0).dslope 0).continuousAt
  have he (z : ℂ) : F z = F 0 + z * (dslope F 0 0 + z * H z) := by
    have h := sub_smul_dslope F 0 z
    have k := sub_smul_dslope (dslope F 0) 0 z
    simp only [sub_zero,smul_eq_mul] at h k
    unfold H
    rw [k,add_sub_cancel,h,add_sub_cancel]
  have he' (t : ℝ) :
      2 * (F 0).re - (F t).re - (F (-t)).re = t^2 * (-(H t).re - (H (-t)).re) := by
    rw [he t,he (-t)]
    simp only [add_re,mul_re,neg_re,neg_im,ofReal_re,ofReal_im]
    ring
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
    simpa only [ofReal_zero] using continuous_ofReal.tendsto 0
  have hn : Tendsto (fun t : ℝ => -(t:ℂ)) (𝓝 0) (𝓝 0) := by simpa using ht.neg
  have hr := (continuous_re.tendsto _).comp h₂.tendsto
  have hp := (hr.comp ht).neg.sub (hr.comp hn)
  refine ⟨-(H 0).re - (H 0).re + 1,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hp.eventually (gt_mem_nhds (lt_add_one _)))] with t ht hb
  rw [he',mul_div_cancel_left₀ _ (pow_ne_zero 2 (show t ≠ 0 from ht))]
  exact le_of_lt hb

def centralWeight (t x : ℝ) : ℝ := 2 * (1 - Real.cos (t*x)) / t^2

theorem centralWeight_nonneg (t x : ℝ) : 0 ≤ centralWeight t x :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)

theorem tendsto_centralWeight (x : ℝ) :
    Tendsto (fun t => centralWeight t x) (𝓝[≠] 0) (𝓝 (x^2)) := by
  let f (t : ℝ) := 2 * Real.sin (t*x/2)
  have hf : HasDerivAt f x 0 := by
    simpa [f,show 2*(x/2) = x by ring] using (((hasDerivAt_id' (0:ℝ)).mul_const x).div_const 2).sin.const_mul 2
  have he (t : ℝ) : centralWeight t x = (t⁻¹ * (f (0+t) - f 0))^2 := by
    have hc : Real.cos (t*x) = 1 - 2 * Real.sin (t*x/2)^2 := by
      have h := Real.cos_two_mul' (t*x/2)
      rw [show 2 * (t*x/2) = t*x by ring] at h
      linarith [Real.sin_sq_add_cos_sq (t*x/2)]
    simp only [centralWeight,f,zero_add,zero_mul,zero_div,Real.sin_zero,mul_zero,sub_zero,hc]
    ring
  simp_rw [he]
  exact (hasDerivAt_iff_tendsto_slope_zero.mp hf).pow 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
