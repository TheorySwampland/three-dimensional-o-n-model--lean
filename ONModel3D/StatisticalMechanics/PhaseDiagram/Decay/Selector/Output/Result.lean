module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Replace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Result

/-! The consequences of the selector identity for the comparison of scales.
A boundary state with quadratic susceptibility growth and at least three
components satisfies the adjacent ratio, the smooth response, and the mean
square replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector

open MeasureTheory
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The three consequences of the vanishing residual two-point function. -/
theorem Output.selected (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hf : Chain.IsFree i j ν) (he : Exhausted i j ν) :
    Far.Selected i j ν := by
  have hs := Backward.Double.setting hN h hij hq
  have hu := steady h hij hs.amplitude he
  have hm := smooth h hij hs hf he hu
  exact ⟨hu, hm, replace hN h hij hq hs hf he hu hm⟩

/-- The selector output for a critical state under the quadratic growth hypothesis. -/
theorem selected (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : Far.Selected i j ν := by
  have h2 : 2 ≤ N.val := by omega
  have hf : Chain.IsFree i j ν := ⟨Frame.newtonian h2 h hij hq, Frame.wick h2 h hij hq⟩
  obtain ⟨m, hm, hjm⟩ := State.third hN i j
  have hc := Chain.colour h hij hm hjm hf
  exact Output.selected h2 h hij hq hf (exhausted hN h hij hq hf hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector
end
