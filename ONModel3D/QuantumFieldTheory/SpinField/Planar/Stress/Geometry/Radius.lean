module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
import UniqueCFT.Field.TwoPointGeometry

/-! Euclidean identities for the XY stress tensor. The reflection computations
adapt StressTensor.TwoPoint.Geometry to the three-dimensional XY definitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Geometry

open Matrix

theorem interaction_radius (v : Point 2) : Critical.Interaction.radius v = radius v := rfl

theorem radius_pos {v : Point 2} (hv : v ≠ 0) : 0 < radius v :=
  UniqueCFT.radius_pos_of_ne v hv

theorem radius_smul {t : ℝ} (ht : 0 ≤ t) (v : Point 2) :
    radius (t • v) = t * radius v := by
  simp only [radius, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

theorem radius_neg (v : Point 2) : radius (-v) = radius v := by
  simp [radius]

theorem radius_antipodal (v : Point 2) : radius (v - -v) = 2 * radius v := by
  rw [sub_neg_eq_add, ← two_smul ℝ v, radius_smul (by norm_num : (0 : ℝ) ≤ 2)]

theorem radius_sq (v : Point 2) : radius v ^ 2 = v ⬝ᵥ v :=
  UniqueCFT.radius_sq_eq_dotProduct v

theorem continuous_radius : Continuous (radius : Point 2 → ℝ) := by
  unfold radius
  fun_prop

theorem radius_mulVec {Q : Tensor} (hQ : Q.transpose * Q = 1) (v : Point 2) :
    radius (Q *ᵥ v) = radius v := by
  apply (sq_eq_sq₀ (show 0 ≤ radius (Q *ᵥ v) from Real.sqrt_nonneg _)
    (show 0 ≤ radius v from Real.sqrt_nonneg _)).mp
  rw [radius_sq, radius_sq, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    hQ, one_mulVec]

theorem reflection_symm (y : Point 2) : (reflection y).transpose = reflection y := by
  simp [reflection, transpose_vecMulVec]

theorem reflection_apply (y v : Point 2) :
    reflection y *ᵥ v = v - ((2 / radius y ^ 2) * (y ⬝ᵥ v)) • y := by
  rw [reflection, interaction_radius, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

theorem reflection_orthogonal {y : Point 2} (hy : y ≠ 0) :
    (reflection y).transpose * reflection y = 1 := by
  have hr := (radius_pos hy).ne'
  rw [reflection_symm, Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec, reflection_apply, reflection_apply, one_mulVec,
    dotProduct_sub, dotProduct_smul, ← radius_sq, smul_eq_mul]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem radius_reflected {y : Point 2} (hy : y ≠ 0) (v : Point 2) :
    radius (reflection y *ᵥ v) = radius v :=
  radius_mulVec (reflection_orthogonal hy) v

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
