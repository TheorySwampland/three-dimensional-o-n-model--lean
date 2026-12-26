module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Divergence
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Stack

/-! The complete change of prior for the two-level Gaussian experiment. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Replica

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ℝ}
  {ρ μ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

theorem stackPrior_change (h : ρ ≪ μ) (κ : Type) [Fintype κ] :
    stackPrior ρ κ = (stackPrior μ κ).withDensity (priorRatio ρ μ κ) := by
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite ρ μ
  have he := Measure.withDensity_rnDeriv_eq _ _ h
  have hi : IsProbabilityMeasure (μ.withDensity (ρ.rnDeriv μ)) := he.symm ▸
    (inferInstance : IsProbabilityMeasure ρ)
  have hstack := stackPrior_withDensity μ κ (Measure.measurable_rnDeriv ρ μ)
  rw [he] at hstack
  exact hstack

theorem law_eq_weighted (h : ρ ≪ μ) (b : κ → Bool) (hσ : 0 < σ) :
    law ρ b σ = (law μ b σ).withDensity (ratio ρ μ b σ) :=
  law_change (stackPrior_change h κ) (measurable_likelihood μ b hσ) hσ

theorem law_ac (h : ρ ≪ μ) (b : κ → Bool) (hσ : 0 < σ) :
    law ρ b σ ≪ law μ b σ := by
  rw [law_eq_weighted h b hσ]
  exact withDensity_absolutelyContinuous _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
