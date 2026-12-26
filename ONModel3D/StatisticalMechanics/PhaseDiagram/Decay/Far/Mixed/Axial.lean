module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Direct

/-! The two-far-leg estimate and the single-scale inputs now use the same
selector. Thus the axial decay has only the three selector outputs left. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Axial decay for at least three components from the outputs of the selector. -/
theorem axial_decay_of_selected (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hs : Combine.Quadratic ν → Far.Selected i j ν) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R : ℝ) * spinTwoPoint ν (Pi.single k (R : ℤ))) atTop (𝓝 0) :=
  axial_decay_of_second hN h hij hs (fun hq => Far.Mixed.eventually_second hN h hij hq (hs hq)) k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
