module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Deviation

/-! The two estimates for sparse records, research/critical-state/work/moderate.md,
section 三, items 1 to 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} {β : ℝ}

/-- Sparse records predict a mean-zero lattice coordinate only weakly. -/
theorem predictionBound (hβ : 0 < β) (hab : a ≠ b) : PredictionBound hab β := prediction_le hab hβ

/-- The predicted magnetization of a lattice spin has a small tail. -/
theorem tailBound (hβ : 0 < β) (hab : a ≠ b) : TailBound hab β := tail_le hab hβ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
