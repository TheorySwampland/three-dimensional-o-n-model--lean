module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Mode

/-! The transverse image sum, the constant mode, and the nonzero oscillator modes at positive mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

def axial (t : ℝ) (k : Mode) :=
  (1 + Energy.length k * √t) * Real.exp (-(Energy.length k * √t)) / (Energy.length k)^3

def surface (t : ℝ) := 1 / (2 * Real.pi) * ∑' k : Mode, axial t k

def cStar := 1 / (2 * Real.pi) * ∑' k : Mode, 1 / (Energy.length k)^3

def shifted (r : ℕ) (t : ℝ) (k : Mode) :=
  Real.log (1 - Real.exp (-(r : ℝ) * √(omega k ^ 2 + t)))

def F (r : ℕ) (t : ℝ) :=
  (r : ℝ) * surface t - 2 * Real.log (1 - Real.exp (-(r : ℝ) * √t)) -
    2 * ∑' k : Mode, shifted r t k

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
