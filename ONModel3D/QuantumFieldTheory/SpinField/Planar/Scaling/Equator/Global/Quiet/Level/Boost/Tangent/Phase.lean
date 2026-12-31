module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimeDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The phase derivative at a general real reading. This uses
the same dominated slope argument as Margin.TimeDerivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent

open MeasureTheory Filter
open scoped InnerProductSpace Topology

variable {D : Type*} [MeasurableSpace D] {σ : Measure D}

def symbol (f : D → ℝ) (t : ℝ) (z : D) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (f z : ℂ))

omit [MeasurableSpace D] in
theorem unit (f : D → ℝ) (t : ℝ) (z : D) : ‖symbol f t z‖ = 1 := by
  simp [symbol,Complex.norm_exp]

variable (f : D → ℝ)

private def oscillation (X : Lp ℂ 2 σ) (z : D) (t : ℝ) := symbol f t z * X z

private theorem oscillation_deriv (X : Lp ℂ 2 σ) (z : D) :
    HasDerivAt (oscillation f X z) (Complex.I * ((f z : ℂ) * X z)) 0 := by
  unfold oscillation symbol
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, one_mul, mul_one, mul_assoc] using!
    ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).mul_const
      (f z : ℂ)).cexp.mul_const (X z))

private theorem oscillation_slope (X : Lp ℂ 2 σ) (z : D) {t : ℝ} (ht : t ≠ 0) :
    ‖slope (oscillation f X z) 0 t‖ ≤ ‖(f z : ℂ) * X z‖ := by
  rw [slope_def_module, norm_smul, norm_inv, mul_comm, ← div_eq_mul_inv, sub_zero,
    div_le_iff₀ (norm_pos_iff.mpr ht)]
  unfold oscillation symbol
  rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, ← sub_mul, norm_mul, norm_mul,
    Complex.norm_real, mul_comm _ ‖t‖, ← mul_assoc, mul_assoc Complex.I, ← Complex.ofReal_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (norm_mul _ _)) (norm_nonneg _)

theorem phase_deriv (X : Lp ℂ 2 σ) (W : ℝ → Lp ℂ 2 σ)
    (hw : ∀ t, ⇑(W t) =ᵐ[σ] fun z => symbol f t z * X z)
    (hm : MemLp (fun z => (f z : ℂ) * X z) 2 σ) :
    HasDerivAt (fun t : ℝ => W t) (Complex.I • hm.toLp _) 0 := by
  let Y := Complex.I • hm.toLp (fun z => (f z : ℂ) * X z)
  let U (t : ℝ) := slope (fun t : ℝ => W t) 0 t
  let a (t : ℝ) (z : D) := slope (oscillation f X z) 0 t
  let g (z : D) := Complex.I * ((f z : ℂ) * X z)
  have hU (t : ℝ) : ⇑(U t) =ᵐ[σ] a t := by
    simp only [U, slope_def_module]
    have he := (Lp.coeFn_sub ..).trans ((hw t).sub (hw 0))
    filter_upwards [Lp.coeFn_smul (t-0)⁻¹ (W t - W 0), he] with z hz hsub
    rw [hz, Pi.smul_apply, hsub, Pi.sub_apply]
    exact (slope_def_module (oscillation f X z) 0 t).symm
  have hY : ⇑Y =ᵐ[σ] g := by
    filter_upwards [Lp.coeFn_smul Complex.I (hm.toLp _), hm.coeFn_toLp] with z hz hM
    change Y z = _ at hz
    rw [hz, Pi.smul_apply, hM, smul_eq_mul]
  have hdiff (t : ℝ) : ⇑(U t - Y) =ᵐ[σ] fun z => a t z - g z :=
    (Lp.coeFn_sub ..).trans ((hU t).sub hY)
  have hnorm (t : ℝ) : ‖U t - Y‖ ^ 2 = ∫ z, ‖a t z - g z‖ ^ 2 ∂σ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (U t - Y) (U t - Y))]
    apply integral_congr_ae
    filter_upwards [hdiff t] with z hz
    rw [hz, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have he : Tendsto (fun t => ∫ z, ‖a t z - g z‖ ^ 2 ∂σ) (𝓝[≠] 0) (𝓝 0) := by
    suffices Tendsto (fun t => ∫ z, ‖a t z - g z‖ ^ 2 ∂σ) (𝓝[≠] 0)
        (𝓝 (∫ _ : D, (0 : ℝ) ∂σ)) by
      simpa only [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence (fun z => (2 * ‖(f z : ℂ) * X z‖) ^ 2)
      (.of_forall fun t => (((Lp.aestronglyMeasurable (U t - Y)).congr (hdiff t)).norm).pow 2)
      ?_ ((hm.norm.const_mul 2).integrable_sq) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans ?_) _
      change ‖a t z‖ + ‖Complex.I * ((f z : ℂ) * X z)‖ ≤ _
      rw [norm_mul, Complex.norm_I, one_mul, two_mul]
      exact add_le_add (oscillation_slope f X z ht) le_rfl
    · refine .of_forall fun z => ?_
      simpa only [g, sub_self, norm_zero, zero_pow two_ne_zero] using
        ((oscillation_deriv f X z).tendsto_slope.sub_const (g z)).norm.pow 2
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun t => ‖U t - Y‖) (𝓝[≠] 0) (𝓝 0)
  have he' : Tendsto (fun t => ‖U t - Y‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hnorm] using he
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he'.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent
end
