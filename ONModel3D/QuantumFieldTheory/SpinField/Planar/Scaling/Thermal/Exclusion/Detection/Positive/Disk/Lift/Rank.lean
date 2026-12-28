module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The cut is oriented so that the operator on its vacuum leg is
the adjoint. It can be identified by testing against the original
product family only on a dense set of square vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint adjoint_inner_right)
open InnerProductSpace (rankOne rankOne_apply)

variable {F G H ι : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : Extension G H) {W : F → G →L[ℝ] H}
    (hW : ∀ f, ProductState B.act (W f))
    (htotal : ∀ z : H, (∀ f x, ⟪z,W f x⟫ = 0) → z = 0)
    {v : ι → G} (hv : DenseRange v) {Ω z : H}
include hW htotal hv

theorem adjoint_of_products {A : G →L[ℝ] G}
    (h : ∀ f i, ⟪W f (v i),z⟫ = ⟪W f (A (v i)),Ω⟫) :
    z = adjoint (B.act A) Ω := by
  refine sub_eq_zero.mp (htotal _ fun f x => ?_)
  refine hv.induction_on (p := fun x => ⟪z - adjoint (B.act A) Ω,W f x⟫ = 0) x
    (isClosed_eq (by fun_prop) continuous_const) fun i => ?_
  rw [real_inner_comm,inner_sub_right,adjoint_inner_right,hW f,h,sub_self]

theorem adjoint_rank_one {x y : G}
    (h : ∀ f i, ⟪W f (v i),z⟫ = ⟪v i,y⟫ * ⟪Ω,W f x⟫) :
    z = adjoint (B.act (rankOne ℝ x y)) Ω := by
  refine B.adjoint_of_products hW htotal hv fun f i => ?_
  rw [h,rankOne_apply,map_smul,real_inner_smul_left,real_inner_comm (v i),real_inner_comm Ω]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension
