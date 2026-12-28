module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Definition

/-! # One-step energy and the multiplier at a complex plane angle -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Complex

/-- Low-energy support and the principal transverse momentum in the
rotation plane. The second transverse direction is not rotated. -/
def Low (C R E p : ℝ) : Prop :=
  0 ≤ E ∧ E ≤ R ^ (-(1/4:ℝ)) ∧ |p| ≤ (1 + C * R ^ (-(1/2:ℝ))) * E

def time (z t x : ℂ) : ℂ := t * cos z + x * sin z

def space (z t x : ℂ) : ℂ := x * cos z - t * sin z

/-- At `z = -b * I` the boost has the sign convention of the lattice
imaginary-angle formula. The low spectral projection is separate. -/
def multiplier (R : ℝ) (z t x y : ℂ) (E p q : ℝ) : ℂ :=
  exp (-(R * time z t x * E) + I * R * (space z t x * p + y * q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
