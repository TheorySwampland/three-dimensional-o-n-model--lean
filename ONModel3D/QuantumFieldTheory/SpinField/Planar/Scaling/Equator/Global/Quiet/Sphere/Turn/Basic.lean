module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.ConformalCovariance

/-! Spherical reflection in stereographic coordinates, with its local
length factor and the chordal distance squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open QFTInfra.Foundation (Point radius)

def turn (a x : Point 2) : Point 2 :=
  (4 + radius a ^ 2) • QFTInfra.CFT.inversion (x-a) + a

def factor (a x : Point 2) : ℝ :=
  (4 + radius a ^ 2) / radius (x-a) ^ 2

def chord (x y : Point 2) : ℝ :=
  radius (x-y)^2 / ((1+radius x^2/4)*(1+radius y^2/4))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
