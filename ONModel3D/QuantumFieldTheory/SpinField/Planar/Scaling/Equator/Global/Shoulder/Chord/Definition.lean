module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! The affine pieces on either shoulder are indexed from the wall
outwards. Their horizontal order may run in either direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord

open Set

structure Control (f p : ℝ → ℝ) (d K L : ℝ) : Prop where
  slope : ∀ x ∈ Icc (-d) d, |p x| ≤ K
  error : ∀ x ∈ Icc (-d) d, ∀ y ∈ Icc (-d) d,
    |f y - f x - p x*(y-x)| ≤ K/L*(y-x)^2

def slope (f : ℝ → ℝ) (L t A x y : ℝ) :=
  (f y + A*(t/2)^2/L - (f x + A*t^2/L))/(y-x)

def line (f : ℝ → ℝ) (L t A x y z : ℝ) :=
  f x + A*t^2/L + slope f L t A x y * (z-x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord
end
