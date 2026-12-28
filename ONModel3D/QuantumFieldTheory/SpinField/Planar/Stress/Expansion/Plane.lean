module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Packet

/-! # Four-spin measurement at the mirror perpendicular to the third coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open Insertion.Radial (Index color dir)

/-- Reflection through the plane at height q in the third coordinate. -/
def plane (q : ℝ) (x : Point 2) : Point 2 :=
  Function.update x 2 (2 * q - x 2)

/-- The two antipodal pairs, in the same magnetic unit and at the same physical radius. -/
def planePair (K : Kernel 2) (Δ B : ℝ) (A : Tensor) (q u : ℝ) : ℝ :=
  ∑ i : Index, ∑ j : Index,
    Insertion.Radial.coefficient Δ B u A i * Insertion.Radial.coefficient Δ B u A j *
      K 4 ![color i, color i, color j, color j]
        ![plane q (u • dir i), plane q (-(u • dir i)), u • dir j, -(u • dir j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
