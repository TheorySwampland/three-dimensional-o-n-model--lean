module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Analytic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Reduce

/-! A single far spin is read by a box like the Laplace window at its scale,
non-gaussianity/arrival/flux.md (1). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The strong prediction at single outer points, for a boundary state with quadratic growth
of the susceptibility. -/
theorem near (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : Far.Near i j ν :=
  Near.near_of_analytic Near.analytic hN h hij hq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
