module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Average
import Mathlib.Tactic.Linarith

/-! Full-window first moments for the physical field. The bound is
uniform over large periodic graphs, punctures outside the intact chart
and positive terminal radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

variable {ρ F : ℝ}

/-- A uniform dyadic block bound with the starting point anywhere
in the same intact chart. -/
theorem block_average (hρ : 0 ≤ ρ) (hr : ρ < 3) : Weak.BlockAverage ρ :=
  Weak.block_of_improves hr (improves hρ hr)

/-- Weak-field whole-window bound for the first-arrival clock. -/
theorem average (hρ : 2 ≤ ρ) (hr : ρ < 3) (hF : 1 ≤ F) : Weak.AverageAt ρ F :=
  (block_average (by linarith only [hρ]) hr).average hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
