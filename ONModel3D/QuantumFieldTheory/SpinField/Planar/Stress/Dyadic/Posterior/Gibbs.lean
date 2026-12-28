module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Local

/-! The Gibbs specification after conditioning on a fixed noisy report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

open LayerBridge.Surface

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ Λ' : Finset Site}

/-- Every invariance of the prior under an interior update passes
to the corresponding posterior at every output. -/
theorem conditioned.invariant (hu : Updates betaChi Λ ν) :
    conditioned.kernel S hS y Λ ∘ₘ Heat.post ν.toMeasure (table S) 1 y =
      Heat.post ν.toMeasure (table S) 1 y := by
  have hp := Heat.probability_post ν.toMeasure (measurable_table hS) one_pos y
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  obtain ⟨hf, A, ha⟩ := IsBoundedObservable.of_continuous F.continuous
  have ht : Gap.Report.Test (fun σ => F σ) A := ⟨hf, ha⟩
  refine Eq.trans ?_ (conditioned.updates S hS y hu ht)
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp (ht.integrable _)

theorem conditioned.nested (h : Λ' ⊆ Λ) (σ : SpinConfiguration 2) :
    conditioned.kernel S hS y Λ' ∘ₘ (conditioned S hS y Λ σ).toMeasure =
      (conditioned S hS y Λ σ).toMeasure :=
  conditioned.invariant S hS y (LayerBridge.Exterior.updates_kernel betaChi h σ)

theorem conditioned.of_gibbs (hν : IsGibbsState betaChi ν) (Λ : Finset Site) :
    conditioned.kernel S hS y Λ ∘ₘ Heat.post ν.toMeasure (table S) 1 y =
      Heat.post ν.toMeasure (table S) 1 y :=
  conditioned.invariant S hS y (ν := ν) (Λ := Λ)
    ((gibbs_iff_specification betaChi ν).mp hν Λ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
