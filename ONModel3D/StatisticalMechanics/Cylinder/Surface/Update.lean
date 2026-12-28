module

public import ONModel3D.StatisticalMechanics.Cylinder.Surface.Outside

/-! A field on the complement leaves the zero-field resampling identity on the patch unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw)
open Real (exp)
open scoped Classical

variable {N : ℕ+} {β h κ : ℝ} {π : ProbabilityMeasure (SpinConfiguration N)}
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {R : ℕ} {Λ : Finset Site}

theorem resamples (N : ℕ+) (β h : ℝ) (hp : Set.InjOn p (neighborhood Λ : Set Site)) :
    ResamplesWindow β Λ (periodLaw p (outside N β p Λ h)) := by
  intro F
  let G := fun σ => observe F σ - resample β Λ (observe F) σ
  have hg : Continuous G := (observe F).continuous.sub (continuous_resample _ _ _)
  have hi : Set.InjOn p (↑(neighborhood Λ ∪ Λ) : Set Site) := by
    rwa [Finset.union_eq_left.mpr (subset_neighborhood _)]
  apply sub_eq_zero.mp
  rw [← integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ σ, G σ ∂(periodLaw p (outside N β p Λ h)).toMeasure) = 0
  rw [integral_periodLaw p _ hg, integral_outside, integral_torusLaw]
  refine div_eq_zero_iff.mpr (.inl (div_eq_zero_iff.mpr (.inl ?_)))
  let j := patchEmbedding p Λ (hp.mono (subset_neighborhood Λ))
  apply integral_spinProduct_zero_of_overwrite j
  · exact (((hg.comp (continuous_extendPeriod N p)).mul (continuous_source N p Λ h).rexp).mul
      (continuous_torusWeight N β p)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro σ
  obtain ⟨c,hc⟩ := factor_torusWeight β hp σ
  have he (η : Pattern N Λ) :
      G (extendPeriod p (overwrite j σ η)) = G (fillRegion Λ (extendPeriod p σ) η) :=
    overwrite_local_identity β hi F σ η
  simp only [he, j, source_overwrite, hc, mul_mul_mul_comm _ (exp _) _ c, integral_mul_const]
  exact mul_eq_zero_of_left (integral_centered β Λ (observe F) (extendPeriod p σ)) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface
end
