module

public import UniqueCFT.Geometry.Wedge.Conjugate

/-! # Common eigenvectors of a subgroup of motions -/

@[expose] public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge

/-- The vectors on which each motion acts by a scalar. -/
def eig {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Subgroup (Motion H)) : Set H :=
  {x | ∀ u : D, ∃ z : ℂ, u.val x = z • x}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
