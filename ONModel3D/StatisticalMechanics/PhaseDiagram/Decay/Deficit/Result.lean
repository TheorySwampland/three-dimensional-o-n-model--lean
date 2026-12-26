module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Response

/-! The change of the two observed columns and the resulting fourth-order deficit at fast records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The initial tests and the tests during the observation use the same mirror moment bound. -/
theorem column_change (h : Setting β ν i j) : ColumnChange i j ν := by
  have hm := mirror_moment h
  exact Joint.column h (Terminal.terminal_start h hm) (Terminal.cap_input h hm)

/-- At every sufficiently late fast record the fourth-order deficit is bounded below. -/
theorem has_deficit (h : Setting β ν i j) : HasDeficit i j ν :=
  has_deficit_of_change h (column_change h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
