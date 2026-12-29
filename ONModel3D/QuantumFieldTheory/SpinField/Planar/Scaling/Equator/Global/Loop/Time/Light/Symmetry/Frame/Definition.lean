module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Input

/-! # A finite interior trial with a retained displacement -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unit vector fixed by an interior motion, with a local vector that
the same motion moves by a specified amount. -/
structure Trial (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (A : H →L[ℂ] H) (δ : ℝ) where
  r : ℝ
  u : Motion H
  ξ : H
  unit : ‖ξ‖ = 1
  mem : u.toLinearIsometry.toContinuousLinearMap ∈ D
  vacuum : u Ω = Ω
  fixed : u ξ = ξ
  forward : Inside M D r u
  backward : Inside M D r u⁻¹
  moved : δ ≤ ‖u (A ξ) - A ξ‖^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
