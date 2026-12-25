module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Visit

/-! The Hilbert–Schmidt bound of arrival/hilbert.md, (1), without inputs, for every
boundary state and every number of components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The Hilbert–Schmidt bound for the reflected readings of net charge one. -/
theorem hilbert_schmidt (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Hilbert i j ν :=
  Trace.hilbert h hij (Product.positive hij h) (Trace.Seam.seam h hij) (Trace.Shift.spread h)
    (Trace.Shift.maximal h hij) (Trace.near h hij)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
