module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Half
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Maximum

/-! The estimates for translates used by arrival/hilbert.md, for every boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- plateau/spread.md (2). -/
theorem spread (h : Threshold.BoundaryState β ν) : Spread ν := by
  intro κ
  obtain ⟨C, hC, hs⟩ := spread_half (Growth.reflected h).1 κ
  refine ⟨C, hC, fun D r hr hD hκ k up => ?_⟩
  obtain ⟨μ, hμ, hh, hU⟩ := hs D r hr hD hκ k up
  exact ⟨μ, hμ, hh, fun U hc hd => hU U (box (D / 2)) hc hd (side_near (by omega))⟩

/-- summable/collar.md (5), the second estimate. -/
theorem maximal (h : Threshold.BoundaryState β ν) (_hij : i ≠ j) : Maximal i j ν :=
  maximum (Growth.reflected h).1 i j

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
