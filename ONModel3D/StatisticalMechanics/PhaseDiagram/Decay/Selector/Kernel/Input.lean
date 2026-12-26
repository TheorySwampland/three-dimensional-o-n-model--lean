module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Input

/-! The vanishing of the residual two-point function in the normalization of the
double labels, non-gaussianity/plateau/selector.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- The two-point function of the double labels is exhausted by their magnetic projection. -/
def Exhausted {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ p q : Space, p ≠ q → Tendsto (fun R => Chain.read i j ν [.pole true p, .pole false q] R -
    2 * Chain.coefficient i j ν R ^ 2 * ‖p - q‖⁻¹ ^ 2) atTop (𝓝 0)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector
end
