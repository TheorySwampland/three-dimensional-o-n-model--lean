module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A family on a fixed interval that concentrates at the scale of its
parameter. Its rescaled integral converges to the Cauchy integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped Topology

theorem tendsto_scale {Ψ : ℝ → ℝ → ℂ} {D κ : ℝ}
    (hc : ∀ s ∈ Set.Ioo 0 Real.pi, ContinuousOn (Ψ s) (Set.Ioo (-Real.pi) Real.pi))
    (hb : ∀ s ∈ Set.Ioo 0 Real.pi, ∀ t ∈ Set.Ioo (-Real.pi) Real.pi,
      (s ^ 2 + t ^ 2) * ‖Ψ s t‖ ≤ D * s ^ 2)
    (hl : ∀ q : ℝ, Tendsto (fun s => Ψ s (s * q)) (𝓝[>] 0) (𝓝 ((κ * (1 + q ^ 2)⁻¹ : ℝ) : ℂ))) :
    Tendsto (fun s : ℝ => s⁻¹ • ∫ t in Set.Icc (-Real.pi) Real.pi, Ψ s t) (𝓝[>] 0)
      (𝓝 ((κ * Real.pi : ℝ) : ℂ)) := by
  let I := Set.Ioo (-Real.pi) Real.pi
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
  have hd : 0 ≤ D := by
    have h : (1:ℝ) ∈ Set.Ioo 0 Real.pi := ⟨one_pos,by linarith [Real.two_le_pi]⟩
    have h0 := hb 1 h 0 ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
    have hn := norm_nonneg (Ψ 1 0)
    linarith only [h0,hn]
  have he : (fun s : ℝ => ∫ q : ℝ, I.indicator (Ψ s) (s * q)) =ᶠ[𝓝[>] 0]
      fun s => s⁻¹ • ∫ t in Set.Icc (-Real.pi) Real.pi, Ψ s t := by
    filter_upwards [hs] with s h
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr h.1),
      integral_indicator measurableSet_Ioo,integral_Icc_eq_integral_Ioo]
  have hv : (∫ q : ℝ, ((κ * (1 + q ^ 2)⁻¹ : ℝ) : ℂ)) = ((κ * Real.pi : ℝ) : ℂ) := by
    rw [integral_complex_ofReal,integral_const_mul,integral_univ_inv_one_add_sq]
  rw [← hv]
  refine Tendsto.congr' he ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun q => D * (1 + q ^ 2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul D) (.of_forall fun q => ?_)
  · filter_upwards [hs] with s h
    have hm : Measurable (I.indicator (Ψ s)) := by
      classical
      rw [← Set.piecewise_eq_indicator]
      exact (hc s h).measurable_piecewise continuousOn_const measurableSet_Ioo
    exact (hm.comp (measurable_const_mul s)).aestronglyMeasurable
  · filter_upwards [hs] with s h
    refine .of_forall fun q => ?_
    have hq : 0 < 1 + q ^ 2 := by positivity
    by_cases hI : s * q ∈ I
    · rw [Set.indicator_of_mem hI,← div_eq_mul_inv,le_div_iff₀ hq]
      have hh := hb s h _ hI
      refine le_of_mul_le_mul_right ?_ (pow_pos h.1 2)
      linarith only [hh]
    · rw [Set.indicator_of_notMem hI,norm_zero]
      positivity
  · refine (hl q).congr' ?_
    have hz : Tendsto (fun s : ℝ => s * q) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun s : ℝ => s * q) 0 := by fun_prop
      rw [ContinuousAt,zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hz (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with s h
    exact (Set.indicator_of_mem (s := I) h (Ψ s)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
