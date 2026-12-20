module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LowerLimit

/-! A convex summand of a Gibbs law is bounded by a finite multiple
of that law. The projection and recovery statements are used on the
summands themselves, which need not be translation invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped NNReal ENNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N}

theorem pure_of_dominated (hg : IsGibbsState β ν)
    (he : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ →
      ∀ C : ℝ≥0, μ.toMeasure ≤ C • ν.toMeasure → μ = ν) : IsPureGibbsState β ν := by
  refine ⟨⟨ν,hg,rfl⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ρ,_,rfl⟩ ⟨a,b,ha,_,_,hab⟩
  refine congrArg ProbabilityMeasure.toMeasure (he μ hμ a⁻¹ ?_)
  rw [← hab,smul_add,inv_smul_smul₀ ha.ne']
  exact Measure.le_add_right le_rfl

/-- Recover the full law from the common record of the other components.
Both comparisons include arbitrary Gibbs summands of stationary states. -/
theorem zeroPhase_of_projection {e : Charge.Residual i j}
    (hp : ∀ k, Activation.HasPressure β e k) (hm : spontaneousMagnetization N β = 0)
    (hr : ∀ {μ ν μ' ν' : ProbabilityMeasure (SpinConfiguration N)},
      IsTranslationInvariant μ → IsGibbsState β μ →
      IsTranslationInvariant ν → IsGibbsState β ν →
      IsGibbsState β μ' → IsGibbsState β ν' →
      μ'.toMeasure ≪ μ.toMeasure → ν'.toMeasure ≪ ν.toMeasure →
      μ'.toMeasure.map (Activation.pr i j) = ν'.toMeasure.map (Activation.pr i j) →
      μ' = ν') :
    UniqueIsotropic N β ∧ IsPureGibbsState β (isotropicState N β) := by
  have he {μ ν μ' : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant μ)
      (hg : IsGibbsState β μ) (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
      (hμ : IsGibbsState β μ') {C : ℝ≥0} (hc : μ'.toMeasure ≤ C • μ.toMeasure) :
      μ' = ν := by
    have ha : μ'.toMeasure ≪ μ.toMeasure :=
      Measure.absolutelyContinuous_of_le_smul ((Measure.coe_nnreal_smul C μ.toMeasure).symm ▸ hc :
        μ'.toMeasure ≤ (C : ℝ≥0∞) • μ.toMeasure)
    have hd : ν.toMeasure ≤ (1 : ℝ≥0) • ν.toMeasure := by rw [one_smul]
    exact hr ht hg ht' hg' hμ hg' ha .rfl
      (Activation.map_pr_eq_of_pressure hp hm ht hg ht' hg' hμ hg' hc hd)
  constructor
  · intro μ hμ ν hν
    exact he hμ.1 hμ.2.1 hν.1 hν.2.1 hμ.2.1 (C := 1) (by rw [one_smul])
  · obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
    exact pure_of_dominated hg fun _ hμ _ hc => he ht hg ht hg hμ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
