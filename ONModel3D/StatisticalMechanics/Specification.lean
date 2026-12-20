module

public import ONModel3D.StatisticalMechanics.GibbsLimit
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter

/-! The continuous-cylinder definition of a Gibbs state is equivalent to
invariance under each finite-volume probability kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Update a region against the actual exterior spins. -/
def updateLaw (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  volumeLaw β Λ (fun x => (σ x).val) σ

theorem integral_updateLaw (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure) = resample β Λ F σ :=
  integral_volumeLaw _ _ _ _ _

theorem continuous_updateLaw (N : ℕ+) (β : ℝ) (Λ : Finset Site) :
    Continuous (updateLaw (N := N) β Λ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_updateLaw]
  exact continuous_resample β Λ F

theorem measurable_updateLaw (N : ℕ+) (β : ℝ) (Λ : Finset Site) :
    Measurable fun σ : SpinConfiguration N => (updateLaw β Λ σ).toMeasure :=
  Measure.measurable_of_measurable_coe _
    (PhaseDiagram.measurable_event_of_continuous (continuous_updateLaw N β Λ))

/-- The probability kernel sending an exterior configuration to a full
configuration, unchanged outside the resampled region. -/
def specification (N : ℕ+) (β : ℝ) (Λ : Finset Site) :
    Kernel (SpinConfiguration N) (SpinConfiguration N) :=
  ⟨fun σ => (updateLaw β Λ σ).toMeasure,
    measurable_updateLaw N β Λ⟩

instance (N : ℕ+) (β : ℝ) (Λ : Finset Site) : IsMarkovKernel (specification N β Λ) :=
  ⟨fun σ => (updateLaw β Λ σ).property⟩

theorem integral_specification (β : ℝ) (Λ : Finset Site)
    (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hF : Integrable F (specification N β Λ ∘ₘ ν.toMeasure)) :
    (∫ τ, F τ ∂(specification N β Λ ∘ₘ ν.toMeasure)) =
      ∫ σ, ∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure ∂ν.toMeasure := by
  rw [Measure.comp_eq_comp_const_apply] at hF ⊢
  exact Kernel.integral_comp hF

theorem gibbs_iff_specification (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    IsGibbsState β ν ↔ ∀ Λ, specification N β Λ ∘ₘ ν.toMeasure = ν.toMeasure := by
  constructor
  · intro h Λ
    let μ : ProbabilityMeasure (SpinConfiguration N) :=
      ⟨specification N β Λ ∘ₘ ν.toMeasure, inferInstance⟩
    suffices μ = ν from congrArg ProbabilityMeasure.toMeasure this
    apply ext_of_observe
    intro S F
    have hi : Integrable (observe F) (specification N β Λ ∘ₘ ν.toMeasure) :=
      (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_specification β Λ ν hi).trans ?_
    simp only [integral_updateLaw]
    exact (h Λ S F).symm
  · intro h Λ S F
    have hi : Integrable (observe F) (specification N β Λ ∘ₘ ν.toMeasure) :=
      (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have ht := integral_specification β Λ ν hi
    simp only [h Λ, integral_updateLaw] at ht
    exact ht

/-- DLR for any integrable observable of the full configuration. -/
theorem integral_update_of_gibbs (h : IsGibbsState β ν) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
    (∫ τ, F τ ∂ν.toMeasure) =
      ∫ σ, ∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure ∂ν.toMeasure := by
  have he := (gibbs_iff_specification β ν).mp h Λ
  have hi : Integrable F (specification N β Λ ∘ₘ ν.toMeasure) := he.symm ▸ hF
  simpa only [he] using integral_specification β Λ ν hi

theorem integrable_update_of_gibbs (h : IsGibbsState β ν) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
    Integrable (fun σ => ∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure) ν.toMeasure := by
  have he := (gibbs_iff_specification β ν).mp h Λ
  have hi : Integrable F (specification N β Λ ∘ₘ ν.toMeasure) := he.symm ▸ hF
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact hi.integral_comp
/-- The oscillation over deterministic boundary configurations controls the
discrepancy of any two Gibbs averages. -/
theorem norm_sub_le_of_update {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hi : Integrable F μ.toMeasure) (hj : Integrable F ν.toMeasure)
    {ε : ℝ} (hb : ∀ σ τ : SpinConfiguration N,
      ‖(∫ ρ, F ρ ∂(updateLaw β Λ σ).toMeasure) -
        (∫ ρ, F ρ ∂(updateLaw β Λ τ).toMeasure)‖ ≤ ε) :
    ‖(∫ σ, F σ ∂μ.toMeasure) - (∫ σ, F σ ∂ν.toMeasure)‖ ≤ ε := by
  let g := fun σ : SpinConfiguration N => ∫ ρ, F ρ ∂(updateLaw β Λ σ).toMeasure
  have hm := integrable_update_of_gibbs hμ Λ hi
  have hn := integrable_update_of_gibbs hν Λ hj
  have h1 (σ : SpinConfiguration N) : ‖g σ - ∫ τ, g τ ∂ν.toMeasure‖ ≤ ε := by
    have he : (∫ τ, g σ - g τ ∂ν.toMeasure) = g σ - ∫ τ, g τ ∂ν.toMeasure := by
      rw [integral_sub (integrable_const _) hn]
      simp [g]
    rw [← he]
    simpa using norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (f := fun τ => g σ - g τ) (Eventually.of_forall (hb σ))
  rw [integral_update_of_gibbs hμ Λ hi, integral_update_of_gibbs hν Λ hj]
  have he : (∫ σ, g σ - (∫ τ, g τ ∂ν.toMeasure) ∂μ.toMeasure) =
      (∫ σ, g σ ∂μ.toMeasure) - ∫ τ, g τ ∂ν.toMeasure := by
    rw [integral_sub hm (integrable_const _)]
    simp [g]
  simpa only [he, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
      (f := fun σ => g σ - ∫ τ, g τ ∂ν.toMeasure) (Eventually.of_forall h1)


end QFTModel.ONModel3D.StatisticalMechanics
end
