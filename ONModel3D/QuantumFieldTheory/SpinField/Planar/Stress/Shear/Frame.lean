module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Gram
import UniqueCFT.Field.TwoPointGeometry

/-! Transport the shear packet to an arbitrary orthonormal pair. The
second Householder reflection fixes the first direction, as in
StressTensor.Primary.Frame. A common perpendicular through a coordinate
axis will suffice for the six face directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial Matrix
open scoped Topology

namespace Shear

theorem diagonal_orthogonal : unitDiagonal true ⬝ᵥ unitDiagonal false = 0 := by
  norm_num [unitDiagonal, direction, dotProduct, Fin.sum_univ_succ]

theorem map_diagonals {e f : Point 2} (he : radius e = 1) (hf : radius f = 1)
    (hd : e ⬝ᵥ f = 0) :
    ∃ Q : Tensor, Q.transpose * Q = 1 ∧ Q.mulVec (unitDiagonal true) = e ∧
      Q.mulVec (unitDiagonal false) = f := by
  obtain ⟨P, hP, hp⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq (unitDiagonal true) e
    (by rw [← radius_sq, ← radius_sq, unit_radius, he])
  let y := P.mulVec (unitDiagonal false)
  have hy : radius y = 1 := (radius_mulVec hP _).trans (unit_radius _)
  have hy' : y ⬝ᵥ e = 0 := by
    rw [← hp, dotProduct_comm]
    unfold y
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hP, one_mulVec,
      diagonal_orthogonal]
  by_cases h : y = f
  · exact ⟨P, hP, hp, h⟩
  let v := y - f
  have hv : v ≠ 0 := sub_ne_zero.mpr h
  have hr := reflection_orthogonal hv
  have hve : v ⬝ᵥ e = 0 := by
    rw [show v = y - f from rfl, sub_dotProduct, hy', dotProduct_comm f e, hd, sub_zero]
  have hw : (2 / radius v ^ 2) * (v ⬝ᵥ y) = 1 := by
    have heq : 2 * (v ⬝ᵥ y) = radius v ^ 2 := by
      simp only [v, radius_sq, sub_dotProduct, dotProduct_sub, dotProduct_comm f y]
      rw [← radius_sq, ← radius_sq, hy, hf]
      ring
    rw [div_mul_eq_mul_div, heq, div_self (pow_ne_zero _ (radius_pos hv).ne')]
  refine ⟨reflection v * P, ?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (reflection v).transpose, hr,
      one_mul, hP]
  · rw [← mulVec_mulVec, hp, reflection_apply, hve, mul_zero, zero_smul, sub_zero]
  · rw [← mulVec_mulVec]
    change (reflection v).mulVec y = f
    rw [reflection_apply, hw, one_smul]
    exact sub_sub_cancel y f

/-- The comparison with the fixed time direction uses another face
diagonal on the transverse face and a coordinate axis on the other faces. -/
theorem face_perpendicular (k : Fin 3) (s : Bool) :
    ∃ v : Point 2, radius v = 1 ∧ faceDirection k s ⬝ᵥ v = 0 ∧ axisTime ⬝ᵥ v = 0 := by
  by_cases hk : k = 0
  · subst k
    refine ⟨faceDirection 0 (!s), faceDirection_unit _ _, ?_, ?_⟩ <;>
      cases s <;> norm_num [axisTime, faceDirection, axis, axes, direction, dotProduct,
        Pi.single_apply, Fin.sum_univ_succ]
  refine ⟨axis k, ?_, ?_, ?_⟩ <;>
    fin_cases k <;> simp at hk <;> cases s <;>
    norm_num [radius, axisTime, faceDirection, axis, axes, direction, dotProduct,
      Pi.single_apply, Fin.sum_univ_succ]

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
