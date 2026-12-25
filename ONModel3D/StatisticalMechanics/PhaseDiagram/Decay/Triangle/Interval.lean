module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Result

/-! The interval bound in the form used by the combination,
non-gaussianity/summable/triangle.md, (1). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem interval (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hS : PairSeam i j ν)
    (hh : Ratio.Hilbert i j ν) : Combine.Interval i j ν := by
  obtain ⟨μ, e, hc, ht, hs, _⟩ := exists_cost h hij hS
  exact Combine.interval_of_cost h (two_le hij) hij (Product.positive hij h) hc ht hs hh

/-- The two inputs from one family of seams, plateau/seamfield.md. -/
theorem inputs_of_seam (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hS : ∀ (k : Fin 3) (up : Bool) (m : ℤ), Odd m → ∃ ω,
      Ratio.Trace.IsSeam i j ν k up m ω ∧ Ratio.Trace.IsSeamPair i j ν k up m ω) :
    PairSeam i j ν ∧ Ratio.Hilbert i j ν := by
  refine ⟨fun m hm => ?_, Ratio.Trace.hilbert h hij (Product.positive hij h) (fun k up m hm => ?_)
    (Ratio.Trace.Shift.spread h) (Ratio.Trace.Shift.maximal h hij) (Ratio.Trace.near h hij)⟩
  · obtain ⟨ω, _, hω⟩ := hS 0 false m hm
    exact ⟨ω, hω⟩
  · obtain ⟨ω, hω, _⟩ := hS k up m hm
    exact ⟨ω, hω⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
