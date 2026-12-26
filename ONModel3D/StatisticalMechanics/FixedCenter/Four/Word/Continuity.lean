module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Budget

/-! A scalar entropy bound transfers null sets. This also transfers nonnegativity of the physical coupling table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram
open Five.Change (Moment)
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  {μ ν : Measure Ω} {D B : ℝ} {R : Ω → S} {θ : Ω → V → Circle}
  {χ : E → XY.Charge V} {A : S → E → ℝ}

theorem entropy_ac [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (hD : Shift.Entropy ν μ D) :
    ν ≪ μ := by
  intro s hs
  let t := toMeasurable μ s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hz : μ t = 0 := (measure_toMeasurable s).trans hs
  refine measure_mono_null (subset_toMeasurable μ s) ?_
  by_contra hn
  have hp : 0 < ν.real t := ENNReal.toReal_pos hn (measure_ne_top _ _)
  let c := (D + 1) / ν.real t
  let F := t.indicator fun _ : Ω => c
  have h₀ : ∀ᵐ ω ∂μ, ω ∉ t := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
  have hm : Moment μ F 0 := by
    refine ⟨(measurable_const.indicator ht).aemeasurable, ?_⟩
    have he : (fun ω => ENNReal.ofReal (Real.exp (F ω))) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [h₀] with ω hω
      simp [F, hω]
    rw [lintegral_congr_ae he]
    simp
  have h₁ := hD hm ((integrable_const c).indicator ht) (ae_of_all _ fun _ => le_rfl)
  rw [integral_indicator ht, setIntegral_const, smul_eq_mul] at h₁
  unfold c at h₁
  rw [mul_div_cancel₀ _ hp.ne'] at h₁
  linarith only [h₁]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
