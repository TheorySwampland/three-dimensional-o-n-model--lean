module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergy

/-! The Ward inequality at arbitrary positive real scales and at every
subsequential field limit. The lattice calculation uses compact spatial
tests and does not assume a Gaussian limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open Infrared

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {e : Spin N} {μ : FieldLaw N} {R : ℕ → Scale}

theorem scaled_ward (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hβ : 0 ≤ β)
    (hmag : magnetization ν = m • e.val) (r : Scale) (b : SpinSpace N) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg' : HasCompactSupport (⇑g)) :
    (r.val⁻¹ ^ 3 * (∑ x ∈ (compactSample r f hf).support,
        f (samplePoint r x) * g (samplePoint r x)) * (m * ‖transverse e b‖)) ^ 2 ≤
      β * (r.val⁻¹ * stiffness (compactSample r f hf)) *
        ∫ σ, (fluctuation (m • e.val) r σ (directionTest b g))^2 ∂ν.toMeasure := by
  obtain ⟨B,hB,hB'⟩ := exists_planeGenerator_axis b (show ‖e.val‖ = 1 by simp)
  have h := ward_bound ht hg hβ B hB (compactSample r f hf) (directionSource r b g hg')
  rw [directionSource_pairing,hmag,hB',← transverse_apply] at h
  simp only [compactSample_apply,centered_directionSource ht hmag] at h
  have he : (r.val ^ (-(5 : ℝ)/2)) ^ 2 = (r.val⁻¹)^5 := by
    rw [← Real.rpow_mul_natCast r.property.le,
      show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg r.property.le,Real.rpow_natCast,inv_pow]
  rw [mul_pow,he] at h
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h
    (inv_pos.mpr r.property).le).trans_eq ?_) <;> ring

theorem tendsto_fluctuation_sq {v : SpinSpace N}
    (h : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ) (g : SpinTest N) :
    Tendsto (fun n => ∫ σ, (fluctuation v (R n) σ g)^2 ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, (ω g)^2 ∂μ.toMeasure)) := by
  have hl := (h.2 2 (fun _ => g)).2.2
  simp only [mixedMoment_fluctuation] at hl
  simpa only [mixedMoment,Fin.prod_univ_two,sq] using hl

theorem ward_limit (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hβ : 0 ≤ β)
    (hmag : magnetization ν = m • e.val) (hR : Tendsto R atTop atTop)
    (h : HasFieldLimit atTop (fun n => ν.map (fluctuation (m • e.val) (R n))) μ)
    (b : SpinSpace N) (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (hg' : HasCompactSupport (⇑g)) :
    ((∫ y, f y * g y) * (m * ‖transverse e b‖)) ^ 2 ≤
      β * gradientEnergy f * ∫ ω, (ω (directionTest b g))^2 ∂μ.toMeasure := by
  refine le_of_tendsto_of_tendsto
    (((tendsto_sample_product hR f g hf).mul_const _).pow 2)
    (((tendsto_stiffness hR f hf).const_mul β).mul
      (tendsto_fluctuation_sq h (directionTest b g))) ?_
  exact Eventually.of_forall fun n => scaled_ward ht hg hβ hmag (R n) b f g hf hg'

theorem ward_laplace_lower (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hβ : 0 ≤ β) (hmag : magnetization ν = m • e.val) (hR : Tendsto R atTop atTop)
    (h : HasFieldLimit atTop (fun n => ν.map (fluctuation (m • e.val) (R n))) μ)
    (b : SpinSpace N) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (m * ‖transverse e b‖)^2 * gradientEnergy f ≤
      β * ∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure := by
  by_cases hne : f = 0
  · subst f
    have hz : gradientEnergy 0 = 0 := by
      rw [← integral_mul_negativeLaplace]
      simp
    rw [hz,mul_zero]
    exact mul_nonneg hβ (integral_nonneg fun _ => sq_nonneg _)
  have hh := ward_limit ht hg hβ hmag hR h b f (negativeLaplace f) hf
    (hasCompactSupport_negativeLaplace hf)
  rw [integral_mul_negativeLaplace] at hh
  apply (mul_le_mul_iff_right₀ (gradientEnergy_pos hne)).mp
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
