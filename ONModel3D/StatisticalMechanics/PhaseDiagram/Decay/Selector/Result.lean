module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Generate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Form
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Result

/-! The selector identity for the double labels, decay-vanish.md, section five.
The reflected form first vanishes on the diagonal. Its positivity then gives
the identity at all distinct pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The magnetic part exhausts the two-point function of the double labels. -/
theorem exhausted (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hf : Chain.IsFree i j ν) (hc : Chain.Colour i j ν) :
    Exhausted i j ν :=
  Kernel.exhausted_of_generated h hij hf (Hit.tube (by omega) h hij hq)
    (State.generated hN h hij hf hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector
end
