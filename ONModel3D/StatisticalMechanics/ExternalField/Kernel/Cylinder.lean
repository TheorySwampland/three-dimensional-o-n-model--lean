module

public import ONModel3D.StatisticalMechanics.Specification
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter

/-! Invariance under a continuous family of probability laws follows from
the continuous cylinder tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace ProbabilityTheory Topology


variable {N : ℕ+}

theorem integral_of_cylinder {k : SpinConfiguration N → ProbabilityMeasure (SpinConfiguration N)}
    (hk : Continuous k) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
      (∫ σ, observe F σ ∂ν.toMeasure) = ∫ σ, ∫ τ, observe F τ ∂(k σ).toMeasure ∂ν.toMeasure)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, ∫ τ, F τ ∂(k σ).toMeasure ∂ν.toMeasure := by
  let κ : ProbabilityTheory.Kernel (SpinConfiguration N) (SpinConfiguration N) :=
    ⟨fun σ => (k σ).toMeasure, Measure.measurable_of_measurable_coe _
      (PhaseDiagram.measurable_event_of_continuous hk)⟩
  have hp : ProbabilityTheory.IsMarkovKernel κ := ⟨fun σ => (k σ).property⟩
  let μ : ProbabilityMeasure (SpinConfiguration N) := ⟨κ ∘ₘ ν.toMeasure, inferInstance⟩
  have hi (G : C(SpinConfiguration N, ℝ)) :
      (∫ τ, G τ ∂μ.toMeasure) = ∫ σ, ∫ τ, G τ ∂(k σ).toMeasure ∂ν.toMeasure := by
    have hg : Integrable G (κ ∘ₘ ν.toMeasure) :=
      G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    change (∫ τ, G τ ∂(κ ∘ₘ ν.toMeasure)) = _
    rw [Measure.comp_eq_comp_const_apply] at hg ⊢
    exact ProbabilityTheory.Kernel.integral_comp hg
  have he : μ = ν := ext_of_observe fun S F => (hi (observe F)).trans (h S F).symm
  rw [← hi F, he]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
