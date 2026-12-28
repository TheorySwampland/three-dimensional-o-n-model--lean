module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Leg

/-! # Conditions common to every gap of the ordered magnetic chain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real

structure Gap (γ η : ℝ) (z t x y : ℂ) : Prop where
  space : |(Cone.space z.re t x).im| ≤ (Cone.time z.re t x).re / 2
  last : |y.im| ≤ (Cone.time z.re t x).re * exp (-|z.im|) / 16
  time : γ*η/4 ≤ (Cone.time z.re t x).re

structure Range (C R γ η : ℝ) (z : ℂ) : Prop where
  hC : 0 ≤ C
  hR : 0 < R
  hγ : 0 < γ
  hγ' : γ ≤ 1
  hη : 0 < η
  hη' : η ≤ 1
  hb : C * R ^ (-(1/2:ℝ)) * exp (2*|z.im|) ≤ 1/16
  hh : 64 ≤ R * γ * η * exp (-|z.im|)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
