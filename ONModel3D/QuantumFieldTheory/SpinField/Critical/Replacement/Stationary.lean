module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Covariance

/-! Replacing the sign law in every environment. Event measurability
follows by closed-set approximation as in PhaseDiagram.Barycenter,
using the finite-window kernels to read continuous functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

open scoped ENNReal

theorem tendsto_box : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box

theorem measurable_event (u : Spin N) (hβ : 0 ≤ β) :
    ∀ E, MeasurableSet E → Measurable fun σ => (limitLaw u β σ).toMeasure E := by
  have hm : Measurable fun σ => (limitLaw u β σ).toMeasure := by
    apply Measurable.measure_of_isPiSystem
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    · intro E hE
      have h : IsClosed E := hE
      refine measurable_of_tendsto_metrizable
        (f := fun n σ => ∫⁻ τ, (h.apprSeq n τ : ℝ≥0∞) ∂(limitLaw u β σ).toMeasure)
        (fun n => ?_) (tendsto_pi_nhds.mpr fun σ => ?_)
      · have hc := ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (h.apprSeq n)
        refine measurable_of_tendsto_metrizable
          (f := fun r σ => ∫⁻ τ, (h.apprSeq n τ : ℝ≥0∞) ∂(plusLaw u β (box r) σ).toMeasure)
          (fun r => (hc.comp (continuous_plusLaw u β (box r))).measurable) ?_
        exact tendsto_pi_nhds.mpr fun σ => (hc.tendsto _).comp
          ((tendsto_plusLaw u hβ σ).comp tendsto_box)
      · exact HasOuterApproxClosed.tendsto_lintegral_apprSeq h _
    · simp
  exact fun _ hE => (Measure.measurable_coe hE).comp hm

def replacement (u : Spin N) (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  mixture (limitLaw u β) (measurable_event u hβ) μ

theorem integral_replacement (u : Spin N) (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, F τ ∂(replacement u hβ μ).toMeasure) =
      ∫ σ, ∫ τ, F τ ∂(limitLaw u β σ).toMeasure ∂μ.toMeasure :=
  integral_mixture (measurable_event u hβ) μ hf

theorem stationary (u : Spin N) (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ) :
    IsTranslationInvariant (replacement u hβ μ) := by
  intro a
  refine ⟨(continuous_shift a).measurable,?_⟩
  apply Measure.ext
  intro E hE
  change (replacement u hβ μ).toMeasure.map (shift a) E = _
  rw [Measure.map_apply (continuous_shift a).measurable hE,replacement,
    mixture_apply _ _ ((continuous_shift a).measurable hE),mixture_apply _ _ hE]
  refine Eq.trans ?_ ((ht a).lintegral_comp (measurable_event u hβ E hE))
  apply lintegral_congr
  intro σ
  change _ = (limitLaw u β (shift a σ)).toMeasure E
  rw [← limitLaw_shift u hβ a σ,translate,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_shift a).measurable hE]

theorem integral_replacement_update (u : Spin N) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, update u β Λ F τ ∂(replacement u hβ μ).toMeasure) =
      ∫ τ, F τ ∂(replacement u hβ μ).toMeasure := by
  rw [integral_replacement u hβ μ (continuous_update u β Λ hf),integral_replacement u hβ μ hf]
  exact integral_congr_ae (Eventually.of_forall fun σ => integral_update_limit u hβ σ Λ hf)

theorem integral_replacement_positive (u : Spin N) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, F (positive u τ) ∂(replacement u hβ μ).toMeasure) = ∫ σ, F (positive u σ) ∂μ.toMeasure := by
  rw [integral_replacement (F := fun τ => F (positive u τ)) u hβ μ
    (hf.comp (continuous_positive u))]
  exact integral_congr_ae (Eventually.of_forall fun σ => integral_positive u hβ σ hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
