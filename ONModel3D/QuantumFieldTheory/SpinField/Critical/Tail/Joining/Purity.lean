module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.TwoStep
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DominatedPhase
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Surface
import ONModel3D.StatisticalMechanics.PhaseDiagram.LowTemperature

/-! Purity from the two reflected tail pairings. The nonzero two-step
shift forces every continuous exterior conditional mean to be constant,
and absolute continuity transfers it to all convex Gibbs summands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics
open Tail Tail.Joining Tail.Layer
open scoped NNReal ENNReal

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem IsLowerLimit.pure_of_reflected_pairs (h : IsLowerLimit ν) (hz : ZeroPhase N)
    (h₀ : (law ν 0).map reflectPair = law ν 0)
    (h₁ : (law ν step).map reflectPair = law ν step) :
    IsPureGibbsState (criticalBeta N) ν := by
  obtain ⟨ht,hg,_⟩ := h.spec
  have he (F : C(SpinConfiguration N,ℝ)) :
      P ν F =ᵐ[ν.toMeasure] fun _ => ∫ σ, P ν F σ ∂ν.toMeasure :=
    h.ae_constant hz step_add_ne (P_memLp ν F) (two_step ht h₀ h₁ F)
  apply pure_of_dominated hg
  intro μ hμ C hC
  have hac : μ.toMeasure ≪ ν.toMeasure :=
    Measure.absolutelyContinuous_of_le_smul
      ((Measure.coe_nnreal_smul C ν.toMeasure).symm ▸ hC : μ.toMeasure ≤ (C : ℝ≥0∞) • ν.toMeasure)
  apply ext_of_observe
  intro S F
  exact (integral_of_P_const hg hμ hac (he (observe F))).trans
    (integral_P hg hg .rfl (observe F)).symm

theorem IsLowerLimit.pure_of_exchange (h : IsLowerLimit ν) (hz : ZeroPhase N)
    (hx : ∀ ρ : ProbabilityMeasure (Pair N),
      Stationary ρ → SurfaceBound (criticalBeta N) ρ → Exchange ρ) :
    IsPureGibbsState (criticalBeta N) ν := by
  obtain ⟨ht,hg,_⟩ := h.spec
  have hr (v : Site) : (law ν v).map reflectPair = law ν v :=
    Removal.reflected_law (PhaseDiagram.criticalBeta_pos N) (law_gibbs ht hg v)
      (hx _ (law_stationary ht v) (law_gibbs ht hg v).surface)
  exact h.pure_of_reflected_pairs hz (hr 0) (hr step)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
