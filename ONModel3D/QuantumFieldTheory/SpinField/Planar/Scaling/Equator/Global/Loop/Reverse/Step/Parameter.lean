module

public import UniqueCFT.Geometry.Polygon.Parameter

/-! The two time translations for the polygon secant at a fixed opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Real Set
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {v : ℝ}

def advance (n : ℕ) (v : ℝ) := log (1 + v / (2 * tan (turn n / 2)))

def retreat (n : ℕ) := log (1 - turn n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
