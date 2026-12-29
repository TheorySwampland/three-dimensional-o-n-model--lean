module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimePhase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The strong infinitesimal time shift and its first energy matrix element. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Filter
open Critical.Rotation (EnergyPoint)
open scoped InnerProductSpace Topology

variable {σ : Measure EnergyPoint}

private def oscillation (X : Lp ℂ 2 σ) (z : EnergyPoint) (t : ℝ) := timePhaseSymbol t z * X z

private theorem oscillation_deriv (X : Lp ℂ 2 σ) (z : EnergyPoint) :
    HasDerivAt (oscillation X z) (Complex.I * ((z.1 : ℂ) * X z)) 0 := by
  unfold oscillation timePhaseSymbol
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, one_mul, mul_one, mul_assoc] using!
    ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).mul_const
      (z.1 : ℂ)).cexp.mul_const (X z))

private theorem oscillation_slope (X : Lp ℂ 2 σ) (z : EnergyPoint) {t : ℝ} (ht : t ≠ 0) :
    ‖slope (oscillation X z) 0 t‖ ≤ ‖(z.1 : ℂ) * X z‖ := by
  rw [slope_def_module, norm_smul, norm_inv, mul_comm, ← div_eq_mul_inv, sub_zero,
    div_le_iff₀ (norm_pos_iff.mpr ht)]
  unfold oscillation timePhaseSymbol
  rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, ← sub_mul, norm_mul, norm_mul,
    Complex.norm_real, mul_comm _ ‖t‖, ← mul_assoc, mul_assoc Complex.I, ← Complex.ofReal_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (norm_mul _ _)) (norm_nonneg _)

theorem timePhase_deriv (X : Lp ℂ 2 σ) (hm : MemLp (fun z => (z.1 : ℂ) * X z) 2 σ) :
    HasDerivAt (fun t : ℝ => timePhase t X) (Complex.I • hm.toLp _) 0 := by
  let Y := Complex.I • hm.toLp (fun z => (z.1 : ℂ) * X z)
  let U (t : ℝ) := slope (fun t : ℝ => timePhase t X) 0 t
  let f (t : ℝ) (z : EnergyPoint) := slope (oscillation X z) 0 t
  let g (z : EnergyPoint) := Complex.I * ((z.1 : ℂ) * X z)
  have hU (t : ℝ) : ⇑(U t) =ᵐ[σ] f t := by
    simp only [U, slope_def_module]
    have he := (Lp.coeFn_sub ..).trans ((timePhase_apply t X).sub (timePhase_apply 0 X))
    filter_upwards [Lp.coeFn_smul (t-0)⁻¹ (timePhase t X - timePhase 0 X), he] with z hz hsub
    rw [hz, Pi.smul_apply, hsub, Pi.sub_apply]
    exact (slope_def_module (oscillation X z) 0 t).symm
  have hY : ⇑Y =ᵐ[σ] g := by
    filter_upwards [Lp.coeFn_smul Complex.I (hm.toLp _), hm.coeFn_toLp] with z hz hM
    change Y z = _ at hz
    rw [hz, Pi.smul_apply, hM, smul_eq_mul]
  have hdiff (t : ℝ) : ⇑(U t - Y) =ᵐ[σ] fun z => f t z - g z :=
    (Lp.coeFn_sub ..).trans ((hU t).sub hY)
  have hnorm (t : ℝ) : ‖U t - Y‖ ^ 2 = ∫ z, ‖f t z - g z‖ ^ 2 ∂σ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (U t - Y) (U t - Y))]
    apply integral_congr_ae
    filter_upwards [hdiff t] with z hz
    rw [hz, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have he : Tendsto (fun t => ∫ z, ‖f t z - g z‖ ^ 2 ∂σ) (𝓝[≠] 0) (𝓝 0) := by
    suffices Tendsto (fun t => ∫ z, ‖f t z - g z‖ ^ 2 ∂σ) (𝓝[≠] 0)
        (𝓝 (∫ _ : EnergyPoint, (0 : ℝ) ∂σ)) by
      simpa only [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence (fun z => (2 * ‖(z.1 : ℂ) * X z‖) ^ 2)
      (.of_forall fun t => (((Lp.aestronglyMeasurable (U t - Y)).congr (hdiff t)).norm).pow 2)
      ?_ ((hm.norm.const_mul 2).integrable_sq) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans ?_) _
      change ‖f t z‖ + ‖Complex.I * ((z.1 : ℂ) * X z)‖ ≤ _
      rw [norm_mul, Complex.norm_I, one_mul, two_mul]
      exact add_le_add (oscillation_slope X z ht) le_rfl
    · refine .of_forall fun z => ?_
      simpa only [g, sub_self, norm_zero, zero_pow two_ne_zero] using
        ((oscillation_deriv X z).tendsto_slope.sub_const (g z)).norm.pow 2
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun t => ‖U t - Y‖) (𝓝[≠] 0) (𝓝 0)
  have he' : Tendsto (fun t => ‖U t - Y‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hnorm] using he
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he'.sqrt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem shiftedEmbedding_deriv (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (X : Lp ℂ 2 σ)
    (hm : MemLp (fun z => (z.1 : ℂ) * X z) 2 σ) :
    HasDerivAt (fun t : ℝ => shiftedEmbedding J t X) (J (Complex.I • hm.toLp _)) 0 :=
  (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (timePhase_deriv X hm)

theorem shiftedEmbedding_derivative_energy (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (X : Lp ℂ 2 σ)
    (hm : MemLp (fun z => (z.1 : ℂ) * X z) 2 σ) :
    Integrable (fun z => z.1 * ‖X z‖ ^ 2) σ ∧
      (⟪J X, J (Complex.I • hm.toLp _)⟫_ℂ).im = ∫ z, z.1 * ‖X z‖ ^ 2 ∂σ := by
  let M := hm.toLp (fun z => (z.1 : ℂ) * X z)
  let Y := Complex.I • M
  have he : (fun z => (⟪X z, Y z⟫_ℂ).im) =ᵐ[σ] fun z => z.1 * ‖X z‖ ^ 2 := by
    filter_upwards [Lp.coeFn_smul Complex.I M, hm.coeFn_toLp] with z hz hM
    change Y z = (Complex.I • ⇑M) z at hz
    change M z = (z.1 : ℂ) * X z at hM
    rw [hz, Pi.smul_apply, hM, RCLike.inner_apply, smul_eq_mul, mul_assoc Complex.I,
      mul_assoc (z.1 : ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.I_mul_im, Complex.ofReal_re]
  have hi := L2.integrable_inner (𝕜 := ℂ) X Y
  change Integrable _ σ ∧ (⟪J X, J Y⟫_ℂ).im = _
  rw [LinearIsometry.inner_map_map, L2.inner_def]
  exact ⟨hi.im.congr he, (integral_im hi).symm.trans (integral_congr_ae he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
