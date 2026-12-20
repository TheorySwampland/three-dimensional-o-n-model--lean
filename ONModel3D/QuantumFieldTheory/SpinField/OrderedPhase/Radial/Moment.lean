module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Root
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RotationMomentLow

/-! The even and odd moments needed in continuity/small.md, lines 43–58.
The extra transverse square T is zero for rank one. For rank two it is the
square of the transverse coordinate perpendicular to the rotation plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

namespace Radial

variable {Ω : Type}

structure Moments (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X Y T : Ω → ℝ) (N k : ℝ) : Prop where
  square : E (X^2) + (N-1)*E (Y^2) = E 1
  main : E (X^4) + (N-1)*E (X^2 * Y^2) = E (X^2)
  side : E (X^2 * Y^2) + ((N+1)/3)*E (Y^4) = E (Y^2)
  xy : E (X*Y) = 0
  xxxy : E (X^3*Y) = 0
  xyyy : E (X*Y^3) = 0
  extra : E T = (k-1) * E (Y^2)
  extra_sq : E (T^2) = ((k^2-1)/3) * E (Y^4)
  extra_xx : E (T*X^2) = (k-1) * E (X^2 * Y^2)
  extra_yy : E (T*Y^2) = ((k-1)/3) * E (Y^4)
  extra_xy : E (T*(X*Y)) = 0

def tilted (X Y T : Ω → ℝ) (c d : ℝ) := (c • X + d • Y)^2 + T

def mixed (X Y : Ω → ℝ) (c d : ℝ) := (c • X + d • Y) * (d • X - c • Y)

def a₂ (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X Y : Ω → ℝ) := E (X^2 - Y^2)

def a₄ (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X Y : Ω → ℝ) :=
  E (X^4 - (6:ℝ) • (X^2 * Y^2) + Y^4)

def polynomial (N k : ℝ) (r : Ω → ℝ) :=
  r^2 - (2 * center N k) • r + (k*(k+2)/((N+2)*(N+4))) • (1 : Ω → ℝ)

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
