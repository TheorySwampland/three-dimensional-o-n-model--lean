module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path

/-! # Repeated observations on a closed angled path -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

variable (n : ℕ) (L b : ℕ+) (h : ℕ)

/-- The forward half of block `i` in the repeated closed path. -/
def native (i : ℕ) (x : ZMod (2*L.val) → Layer n L b) (u : Fin (h+1)) : Layer n L b :=
  rot n L b ((i : ℤ)*(h : ℤ)) (x (↑(2*i*h+u.val) : ZMod (2*L.val)))

/-- The reversed half of block `i`, including its longitudinal rotation. -/
def reflected (i : ℕ) (x : ZMod (2*L.val) → Layer n L b) (u : Fin (h+1)) : Layer n L b :=
  rot n L b (((i : ℤ)+1)*(h : ℤ)-(u.val : ℤ))
    (x (↑(2*(i+1)*h-u.val) : ZMod (2*L.val)))

/-- The product of the original and adjoint observables around the cycle. -/
def repeatMark (p : ℕ) (f : (Fin (h+1) → Layer n L b) → ℂ)
    (x : ZMod (2*L.val) → Layer n L b) : ℂ :=
  ∏ i : Fin p, f (native n L b h i.val x) * star (f (reflected n L b h i.val x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
