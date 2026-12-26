module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Geometry

/-! A uniform constant for words of bounded length and fixed total
dose. In particular it does not depend on the distance to a far leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica

def price (d : ℕ) (T : ℝ) :=
  1 + (Layer.penalty d T + Layer.ceiling d T +
    2 * Real.exp (4 * Layer.cap T ^ 2) * Gate.fee d (3 * Layer.cap T) *
      (d:ℝ) * (32 * Layer.growth (Layer.cap T))^(d+d)) * 32^(d+d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
