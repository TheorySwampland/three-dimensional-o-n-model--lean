module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Covariance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Row

/-! The fourth-order deficit at the fast records, with the stability of the responses as the
only premise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Stable responses give the deficit for every boundary state with three or four components. -/
theorem has_deficit_of_response (h : Setting β ν i j) (hr : Response i j ν) :
    HasDeficit i j ν :=
  deficit_of_response h (Source.source_deficit h) (Source.source_positive h)
    (Source.source_moment h) (Source.source_lower h) (Source.source_row h) hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
