module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction

/-! The six-angle contraction in the split three-point function is the
reflected tensor pairing of the stress two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Geometry

open Matrix Fixed

theorem contraction_eq_trace (A D : Tensor) :
    contraction A D = (A * D.transpose).trace := by
  simp only [contraction, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]

theorem continuous_contraction (D : Tensor) : Continuous (contraction D) := by
  unfold contraction
  fun_prop

theorem contraction_comm (A D : Tensor) : contraction A D = contraction D A := by
  simp only [contraction, mul_comm]

theorem contraction_transform (Q A D : Tensor) :
    contraction D (Q * A * Q.transpose) = contraction A (Q.transpose * D * Q) := by
  rw [contraction_comm D, contraction_eq_trace, contraction_eq_trace]
  simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
  rw [Matrix.trace_mul_comm Q]
  simp only [Matrix.mul_assoc]

theorem contraction_reflection (y v : Point 2) (D : Tensor) :
    contraction D (vecMulVec (reflection y *ᵥ v) (reflection y *ᵥ v)) =
      contraction (vecMulVec v v) (reflection y * D * (reflection y).transpose) := by
  have hd : vecMulVec (reflection y *ᵥ v) (reflection y *ᵥ v) =
      reflection y * vecMulVec v v * (reflection y).transpose := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rw [hd, contraction_transform, reflection_symm]

/-- No property of the mixed kernels enters this identity. -/
theorem face_contraction (A D : Tensor) (hA : A.IsSymm) (ht : A.trace = 0) :
    (∑ k, ∑ s, weight A k s *
      contraction (vecMulVec (faceDirection k s) (faceDirection k s)) D) = contraction A D := by
  conv_rhs => rw [← face_reconstruction_traceless A hA ht]
  simp only [contraction_eq_trace, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

theorem reflected_face_contraction (y : Point 2) (A D : Tensor) (hA : A.IsSymm)
    (ht : A.trace = 0) (hd : D.trace = 0) :
    (∑ k, ∑ s, weight A k s *
      contraction D (vecMulVec (reflection y *ᵥ faceDirection k s)
        (reflection y *ᵥ faceDirection k s) - (1 / 3 : ℝ) • (1 : Tensor))) = reflectedPair y A D := by
  simp only [contraction_trace_adjustment, hd, mul_zero, sub_zero, contraction_reflection]
  exact face_contraction A _ hA ht

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
