module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Product

/-! Project the two negative squares only after taking their full
Gram matrices. Forward intertwining suffices even for the adjoint term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Loop.Time.Light.Ultra ContinuousLinearMap

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {U : Ultrafilter ι} {D : Flow E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] D.regular U)

def project : Space U E →L[ℂ] H :=
  (adjoint V.toContinuousLinearMap).comp (D.regular U).orthogonalProjectionOnto

theorem norm_project : ‖project V‖ ≤ 1 := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg (D.regular U).orthogonalProjectionOnto) V.norm_toContinuousLinearMap_le).trans
    (D.regular U).orthogonalProjectionOnto_norm_le

theorem project_inner (x : H) (z : Space U E) :
    inner ℂ (V x).val z = inner ℂ x (project V z) := by
  rw [project, comp_apply, adjoint_inner_right]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (V x) z).symm

variable {X Y : operators E} {a b : H →L[ℂ] H}

theorem project_star (h : ∀ x, D.compress U X (V x) = V (a x)) (Ω : H) :
    project V (star (operator U X) (V Ω).val) = star a Ω := by
  apply ext_inner_left ℂ
  intro x
  rw [← project_inner, star_eq_adjoint, star_eq_adjoint, adjoint_inner_right, adjoint_inner_right]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (V Ω) (operator U X (V x).val)).symm.trans
    ((congrArg (fun z => inner ℂ z (V Ω)) (h x)).trans (V.inner_map_map _ _))

theorem project_product (hl : D.Local U X Y)
    (ha : ∀ x, D.compress U X (V x) = V (a x))
    (hb : ∀ x, D.compress U Y (V x) = V (b x)) (Ω : H) :
    project V (operator U X (operator U Y (V Ω).val)) = a (b Ω) := by
  rw [project, comp_apply, D.multiply U hl, hb, ha]
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right]
  exact V.inner_map_map _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
