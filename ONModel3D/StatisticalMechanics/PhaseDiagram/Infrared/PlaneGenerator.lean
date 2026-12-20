module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Generator
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The plane generator in the Ward lower bound. For an orthonormal pair
it sends the direction of magnetization to the transverse direction and
vanishes on their orthogonal complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open scoped InnerProductSpace

variable {N : ℕ+} {b e : SpinSpace N}

def planeGenerator (b e : SpinSpace N) : Generator N where
  op := InnerProductSpace.rankOne ℝ b e - InnerProductSpace.rankOne ℝ e b
  skew x y := by
    simp only [sub_apply, inner_sub_left, inner_sub_right,
      InnerProductSpace.inner_left_rankOne_apply, InnerProductSpace.inner_right_rankOne_apply,
      neg_sub]

theorem planeGenerator_apply (b e x : SpinSpace N) :
    (planeGenerator b e).op x = ⟪e,x⟫_ℝ • b - ⟪b,x⟫_ℝ • e := rfl

theorem planeGenerator_apply_right (he : ‖e‖ = 1) (hbe : ⟪b,e⟫_ℝ = 0) :
    (planeGenerator b e).op e = b := by
  simp [planeGenerator_apply, he, hbe]

theorem planeGenerator_apply_left (hb : ‖b‖ = 1) (hbe : ⟪b,e⟫_ℝ = 0) :
    (planeGenerator b e).op b = -e := by
  simp [planeGenerator_apply, hb, (real_inner_comm b e).trans hbe]

theorem norm_planeGenerator_apply_le (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hbe : ⟪b,e⟫_ℝ = 0)
    (x : SpinSpace N) : ‖(planeGenerator b e).op x‖ ≤ ‖x‖ := by
  have ho : Orthonormal ℝ ![e,b] := by
    simp [he, hb, (real_inner_comm b e).trans hbe]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [planeGenerator_apply, norm_sub_sq_real]
  simpa [real_inner_smul_left, inner_smul_right, hbe, norm_smul, he, hb, Fin.sum_univ_two]
    using ho.sum_inner_products_le (s := Finset.univ) x

theorem norm_planeGenerator_op (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hbe : ⟪b,e⟫_ℝ = 0) :
    ‖(planeGenerator b e).op‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact norm_planeGenerator_apply_le hb he hbe x
  · simpa only [planeGenerator_apply_right he hbe, hb, he, mul_one] using
      (planeGenerator b e).op.le_opNorm e

theorem inner_planeGenerator_smul (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hbe : ⟪b,e⟫_ℝ = 0) (m : ℝ) :
    ⟪b,(planeGenerator b e).op (m • e)⟫_ℝ = m := by
  rw [map_smul, planeGenerator_apply_right he hbe, inner_smul_right,
    real_inner_self_eq_norm_sq, hb, one_pow, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
