module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Orthogonal

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open scoped InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Removing the projection onto the distinguished tensor. Only one
pair of shear entries is needed for this operation. -/

open StressTensor.Unitarity
open Stress.Visible.Spin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {T W : Family E} {x : E}

def residual (T W : Family E) (d : ℝ) : Family E :=
  fun i j => T i j - d • W i j

theorem action_residual (T W : Family E) (d : ℝ) (a b i j : Fin 3) :
    action (residual T W d) a b i j =
      action T a b i j - d • action W a b i j := by
  unfold action residual
  split_ifs <;> simp only [smul_add,smul_sub,smul_zero] <;> abel

theorem residual_covariant (hT : Covariant A T) (hW : Covariant A W) (d : ℝ) :
    Covariant A (residual T W d) where
  symmetric i j := by rw [residual,residual,hT.symmetric i j,hW.symmetric i j]
  traceless := by
    simp only [residual,Finset.sum_sub_distrib,← Finset.smul_sum,hT.traceless,
      hW.traceless,smul_zero,sub_zero]
  X i j := by rw [action_residual,residual,map_sub,map_smul,hT.X,hW.X]
  Y i j := by rw [action_residual,residual,map_sub,map_smul,hT.Y,hW.Y]
  Z i j := by rw [action_residual,residual,map_sub,map_smul,hT.Z,hW.Z]

def projection (T W : Family E) : ℝ := ⟪T 0 1,W 0 1⟫_ℝ / ⟪W 0 1,W 0 1⟫_ℝ

theorem residual_orthogonal (hT : Covariant A T) (hW : Covariant A W) :
    Orthogonal (residual T W (projection T W)) W := by
  apply orthogonal_of_shear (residual_covariant hT hW _) hW
  by_cases hw : W 0 1 = 0
  · rw [hw,inner_zero_right]
  have hn : ⟪W 0 1,W 0 1⟫_ℝ ≠ 0 := mt (inner_self_eq_zero (𝕜 := ℝ)).mp hw
  rw [residual,inner_sub_left,real_inner_smul_left,projection,div_mul_cancel₀ _ hn,sub_self]

theorem proportional_of_orthogonal_zero
    (hT : Covariant A T) (hW : Covariant A W)
    (hz : ∀ J, Covariant A J → Orthogonal J W → ∀ i j, J i j = 0) :
    ∃ d : ℝ, ∀ i j, T i j = d • W i j :=
  ⟨projection T W,fun i j => sub_eq_zero.mp
    (hz _ (residual_covariant hT hW _) (residual_orthogonal hT hW) i j)⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
