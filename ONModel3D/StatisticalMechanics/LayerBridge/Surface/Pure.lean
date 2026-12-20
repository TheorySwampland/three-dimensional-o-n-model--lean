module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PureMixture
public import Mathlib.MeasureTheory.Measure.Support

/-! Purity of the barycenter forces the Gibbs laws to agree on the
support of the mixing measure, os/vector/surface.md, lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] {π : ProbabilityMeasure A}
    {P : A → ProbabilityMeasure (SpinConfiguration N)}

theorem eq_of_pure_of_mem_support (hc : Continuous P) (hg : ∀ a, IsGibbsState β (P a))
    (hu : IsPureGibbsState β (mixture P (measurable_event_of_continuous hc) π))
    {a : A} (ha : a ∈ π.toMeasure.support) :
    P a = mixture P (measurable_event_of_continuous hc) π := by
  apply ext_of_observe
  intro S F
  have h := ae_reading_of_pure_mixture hc hg hu (observe F)
  have hf := (ProbabilityMeasure.continuous_integral_continuousMap (observe F)).comp hc
  exact Measure.support_subset_of_isClosed (isClosed_eq hf continuous_const) h ha

theorem ae_eq_of_pure [SecondCountableTopology A] (hc : Continuous P)
    (hg : ∀ a, IsGibbsState β (P a))
    (hu : IsPureGibbsState β (mixture P (measurable_event_of_continuous hc) π)) :
    ∀ᵐ a ∂π.toMeasure, P a = mixture P (measurable_event_of_continuous hc) π := by
  have hs : ∀ᵐ a ∂π.toMeasure, a ∈ π.toMeasure.support := Measure.support_mem_ae
  exact hs.mono fun _ ha => eq_of_pure_of_mem_support hc hg hu ha

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
