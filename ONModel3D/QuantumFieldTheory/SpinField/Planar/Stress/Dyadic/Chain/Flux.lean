module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Primitive

/-! # The trace as the tetrahedral flux of an affine field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem affineFlux_eq (A : Tensor) (x y z : Point 2) :
    affineFlux A x y z =
      ((A *ᵥ x) + (A *ᵥ y) + (A *ᵥ z)) ⬝ᵥ ((y - x) ⨯₃ (z - x)) / 6 := by
  simp [affineFlux, rigidFlux, velocity, translation, centroid, mulVec_smul, mulVec_add,
    smul_dotProduct]
  ring

private theorem oriented (x y z : Point 2) :
    (x - y) ⨯₃ (z - y) = -((y - x) ⨯₃ (z - x)) := by
  rw [← sub_sub_sub_cancel_right z y x, ← neg_sub y x, map_neg, LinearMap.neg_apply,
    map_sub, cross_self, sub_zero]

theorem affineFlux_flip (A : Tensor) (x y z : Point 2) :
    affineFlux A y x z = -affineFlux A x y z := by
  rw [affineFlux_eq, affineFlux_eq, oriented, dotProduct_neg,
    add_comm (A *ᵥ y) (A *ᵥ x), neg_div]

theorem affineFlux_reverse (A : Tensor) (x y z : Point 2) :
    affineFlux A x z y = -affineFlux A x y z := by
  rw [affineFlux_eq, affineFlux_eq, ← cross_anticomm (y - x) (z - x), dotProduct_neg,
    neg_div, add_right_comm (A *ᵥ x) (A *ᵥ z) (A *ᵥ y)]

private theorem trace_identity (A : Tensor) (u v w : Point 2) :
    (A *ᵥ u) ⬝ᵥ (v ⨯₃ w) - (A *ᵥ v) ⬝ᵥ (u ⨯₃ w) + (A *ᵥ w) ⬝ᵥ (u ⨯₃ v) =
      A.trace * (u ⬝ᵥ (v ⨯₃ w)) := by
  simp [Matrix.trace, mulVec, dotProduct, cross_apply, Fin.sum_univ_three]
  ring

theorem affine_flux_divergence (A : Tensor) (x y z t : Point 2) :
    affineFlux A y z t - affineFlux A x z t + affineFlux A x y t - affineFlux A x y z =
      A.trace * ((y - x) ⬝ᵥ ((z - x) ⨯₃ (t - x))) / 6 := by
  have he : (z-y) ⨯₃ (t-y) =
      (z-x) ⨯₃ (t-x) - (y-x) ⨯₃ (t-x) + (y-x) ⨯₃ (z-x) := by
    rw [← sub_sub_sub_cancel_right z y x, ← sub_sub_sub_cancel_right t y x,
      map_sub crossProduct, LinearMap.sub_apply, map_sub (crossProduct (z - x)) (t - x) (y - x),
      map_sub (crossProduct (y - x)) (t - x) (y - x), cross_self, sub_zero,
      ← cross_anticomm (y-x) (z-x)]
    abel
  rw [← trace_identity]
  simp only [affineFlux_eq, he, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  ring

theorem affine_closed {A : Tensor} (h : A.trace = 0) : ClosedFlux (affineFlux A) where
  swap_first := affineFlux_flip A
  swap_last := affineFlux_reverse A
  closed x y z t := by rw [affine_flux_divergence, h, zero_mul, zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
