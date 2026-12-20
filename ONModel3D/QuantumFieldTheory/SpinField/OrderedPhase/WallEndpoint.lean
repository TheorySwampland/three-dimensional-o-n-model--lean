module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallScalar

/-! Spatial reflection positivity for both one-component endpoint laws.
This uses the magnetization of the given law and requires no
classification in the ordered interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QFTModel.ONModel3D.Ising (spinEquiv)

theorem reflectionPositive_one_of_maximal {β : ℝ} (hβ : 0 ≤ β)
    {ν : ProbabilityMeasure (SpinConfiguration 1)} (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hm : ‖magnetization ν‖ = spontaneousMagnetization 1 β) :
    IsReflectionPositiveState ν.toMeasure := by
  have hp := pure_of_maximal_one hβ ht hg hm
  rw [Ising.norm_coordinate] at hm
  rcases le_total 0 (magnetization ν 0) with h|h
  · rw [abs_of_nonneg h] at hm
    have hl : Wall.BoundaryLimit β (spinEquiv true) ν := tendsto_updateLaw_plus hβ ht hg hm
    exact hl.reflectionPositive hβ ht hp hg
  · rw [abs_of_nonpos h] at hm
    have hl : Wall.BoundaryLimit β (spinEquiv false) ν :=
      tendsto_updateLaw_minus hβ ht hg (by linarith only [hm])
    exact hl.reflectionPositive hβ ht hp hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
