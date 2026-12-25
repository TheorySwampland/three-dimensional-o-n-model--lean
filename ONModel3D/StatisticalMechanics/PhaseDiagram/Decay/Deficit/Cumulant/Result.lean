module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Schatten
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Choice

/-! The bounds of module 五 of research/phase-diagram/work/deficit.md for the joint cumulants of
the amplitudes without a report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem result (h : Setting β ν i j) : CumulantSquare i j ν ∧ CumulantLow i j ν ∧
    CumulantBox i j ν ∧ CumulantExcept i j ν ∧ CumulantStart i j ν :=
  ⟨Count.cumulant_square h, Count.cumulant_low h, Count.cumulant_full h, Count.cumulant_except h,
    Start.cumulant_start h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
