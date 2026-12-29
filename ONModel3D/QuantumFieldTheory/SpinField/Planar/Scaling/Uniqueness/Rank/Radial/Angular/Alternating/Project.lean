module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Project.Line

/-! # Projection onto vacuum wedges

The sum with the vacuum on either side acts on a simple
alternating product by contraction against the vacuum followed
by projection. Continuity extends this identity to the closed span. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double

open scoped InnerProductSpace TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {N : Submodule ℝ H}

private theorem adjoint_wedge (Ω a b : H) :
    (bundle Ω).adjoint (wedge a b) = ⟪Ω,a⟫_ℝ • b - ⟪Ω,b⟫_ℝ • a := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,bundle_apply,wedge_inner,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,mul_comm ⟪Ω,b⟫_ℝ]

private theorem contract (Ω : H) (P : H →L[ℝ] H) (a b : H) :
    (both (line Ω) P + both P (line Ω)) (wedge a b) =
      bundle Ω (P ((bundle Ω).adjoint (wedge a b))) := by
  rw [adjoint_wedge,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul]
  simp only [add_apply,bundle_apply,wedge,map_smul,map_sub,both_simple,line_apply]
  simp only [simple,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    UniformSpace.Completion.coe_smul]
  module

theorem project (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (Ω : H)
    {v : Space H} (hv : v ∈ skew N) :
    ∃ y ∈ E, (both (line Ω) E.starProjection + both E.starProjection (line Ω)) v =
      wedge Ω y ∧ ∀ x ∈ E, ⟪wedge Ω x,v⟫_ℝ = ⟪x,y⟫_ℝ := by
  refine ⟨_,E.starProjection_apply_mem ((bundle Ω).adjoint v),?_,?_⟩
  · refine ContinuousLinearMap.eqOn_closure_span
      (f := both (line Ω) E.starProjection + both E.starProjection (line Ω))
      (g := (bundle Ω).comp (E.starProjection.comp (bundle Ω).adjoint)) ?_ hv
    rintro _ ⟨a,_,b,_,rfl⟩
    exact contract Ω _ a b
  intro x hx
  rw [← E.inner_starProjection_left_eq_right,
    (E.starProjection_eq_self_iff.mpr hx),ContinuousLinearMap.adjoint_inner_right,bundle_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double
end
