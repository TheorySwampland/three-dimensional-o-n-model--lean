module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallRotation

/-! Complete spatial reflection positivity for every ergodic planar
Gibbs state. The aligned state is obtained on all symmetric exhaustions
and the classification gives all other ergodic states by rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

theorem reflectionPositive_planar_plus {β : ℝ} (hβ : 0 ≤ β) :
    IsReflectionPositiveState (XY.plusState β).toMeasure := by
  have h : Wall.BoundaryLimit β XY.axis (XY.plusState β) :=
    fun _ hΩ => XY.tendsto_plusLaw hβ hΩ
  exact h.reflectionPositive hβ (XY.plus_stationary hβ) (XY.plus_pure hβ) (XY.plus_gibbs β)

theorem reflectionPositive_two {β : ℝ} (hβ : 0 < β)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (he : IsErgodicGibbsState β ν) :
    IsReflectionPositiveState ν.toMeasure :=
  reflectionPositive_two_of_plus hβ (reflectionPositive_planar_plus hβ.le) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
