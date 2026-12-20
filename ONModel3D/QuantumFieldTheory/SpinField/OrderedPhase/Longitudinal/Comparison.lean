module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Signed perturbations of a fixed finite-volume law. The two Ward
identities and the comparison in the background field imply the desired
variance inequality after sending the auxiliary field to zero. The
perturbing observable may be any continuous real linear combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω) {V Z H A : Ω → ℝ}

private theorem continuous_tilted_reading (hZ : Continuous Z) (hV : Continuous V) :
    Continuous (fun s : ℝ => ∫ ω, V ω ∂(μ.toMeasure.tilted (fun ω => s * Z ω))) := by
  have hint := Critical.mem_interior_integrableExpSet μ hZ
  have hc : Continuous (cgf Z μ.toMeasure) :=
    continuous_iff_continuousAt.mpr fun s => (analyticAt_cgf (hint s)).continuousAt
  let K (s : ℝ) (ω : Ω) := Real.exp (s * Z ω - cgf Z μ.toMeasure s) • V ω
  have hk : Continuous (Function.uncurry K) :=
    (((continuous_fst.mul (hZ.comp continuous_snd)).sub (hc.comp continuous_fst)).rexp).smul
      (hV.comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hk isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h.congr fun s => (integral_tilted_mul_eq_cgf V (interior_subset (hint s))).symm

theorem tendsto_variance_tilted (hV : Continuous V) (hZ : Continuous Z) :
    Tendsto (fun s : ℝ => Var[V; μ.toMeasure.tilted (fun ω => s * Z ω)])
      (𝓝[>] 0) (𝓝 (Var[V; μ.toMeasure])) := by
  have hc : Continuous (fun s : ℝ => Var[V; μ.toMeasure.tilted (fun ω => s * Z ω)]) := by
    refine ((continuous_tilted_reading μ hZ (hV.pow 2)).sub
      ((continuous_tilted_reading μ hZ hV).pow 2)).congr fun s => ?_
    have : IsProbabilityMeasure (μ.toMeasure.tilted (fun ω => s * Z ω)) :=
      isProbabilityMeasure_tilted ((continuous_const.mul hZ).rexp.integrable_of_hasCompactSupport
        (.of_compactSpace _))
    exact (variance_eq_sub (hV.memLp_of_hasCompactSupport (.of_compactSpace _))).symm
  have h₀ : (fun ω => (0 : ℝ) * Z ω) = 0 := funext fun _ => zero_mul _
  simpa only [h₀,tilted_zero] using (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem tendsto_tilted_mean_div (hZ : Continuous Z) (h₀ : (∫ ω, Z ω ∂μ.toMeasure) = 0) :
    Tendsto (fun s : ℝ => (∫ ω, Z ω ∂(μ.toMeasure.tilted (fun ω => s * Z ω))) / s)
      (𝓝[>] 0) (𝓝 (∫ ω, (Z ω)^2 ∂μ.toMeasure)) := by
  have hint := Critical.mem_interior_integrableExpSet μ hZ
  let m := deriv (cgf Z μ.toMeasure)
  have hm : DifferentiableAt ℝ m 0 := (analyticAt_cgf (hint 0)).deriv.differentiableAt
  have hm₀ : m 0 = 0 := by unfold m; rw [deriv_cgf_zero (hint 0),h₀,zero_div]
  have hd : deriv m 0 = ∫ ω, (Z ω)^2 ∂μ.toMeasure := by
    have he : iteratedDeriv 2 (cgf Z μ.toMeasure) 0 = deriv m 0 := by
      rw [iteratedDeriv_succ,iteratedDeriv_one]
    rw [← he,iteratedDeriv_two_cgf (hint 0)]
    simp [show deriv (cgf Z μ.toMeasure) 0 = 0 from hm₀]
  have h := hm.hasDerivAt.tendsto_slope_zero_right
  rw [hd] at h
  refine h.congr fun s => ?_
  rw [zero_add,hm₀,sub_zero,smul_eq_mul,inv_mul_eq_div,integral_tilted_mul_self (hint s)]

/-- Here `V` and `Z` are the two observables with the same arbitrary
signed coefficients. The background comparison applies only to `H`. -/
theorem variance_le_of_tilted_ward (hV : Continuous V) (hZ : Continuous Z)
    (h₀ : (∫ ω, Z ω ∂μ.toMeasure) = 0)
    (hdom : ∀ s : ℝ, 0 < s →
      let ρ := μ.toMeasure.tilted (fun ω => s * Z ω)
      Var[H; ρ] ≤ ∫ ω, A ω ∂ρ)
    (h₁ : ∀ s : ℝ, 0 < s →
      let ρ := μ.toMeasure.tilted (fun ω => s * Z ω)
      (∫ ω, A ω ∂ρ) = Var[H; ρ] - s * cov[H, V; ρ])
    (h₂ : ∀ s : ℝ, 0 < s →
      let ρ := μ.toMeasure.tilted (fun ω => s * Z ω)
      (-(∫ ω, Z ω ∂ρ)) = cov[V, H; ρ] - s * Var[V; ρ]) :
    Var[V; μ.toMeasure] ≤ ∫ ω, (Z ω)^2 ∂μ.toMeasure := by
  refine le_of_tendsto_of_tendsto (tendsto_variance_tilted μ hV hZ)
    (tendsto_tilted_mean_div μ hZ h₀) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  let ρ := μ.toMeasure.tilted (fun ω => s * Z ω)
  have hnonpos : cov[V, H; ρ] ≤ 0 := by
    rw [covariance_comm]
    exact nonpos_of_mul_nonpos_right
      (by linarith only [hdom s hs,h₁ s hs]) hs
  apply (le_div_iff₀ hs).mpr
  rw [mul_comm]
  linarith only [h₂ s hs,hnonpos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
