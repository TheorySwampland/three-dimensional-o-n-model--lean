module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Project

/-! Only the right factor has to preserve the vacuum space. The other
factor can be read by its single compression even for exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Loop.Time.Light.Ultra ContinuousLinearMap

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {U : Ultrafilter ι} {D : Flow E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] D.regular U)
    {X Y : operators E} {a b : H →L[ℂ] H}

theorem read_star (h : ∀ x, project V (operator U X (V x).val) = a x) (Ω : H) :
    project V (star (operator U X) (V Ω).val) = star a Ω := by
  apply ext_inner_left ℂ
  intro x
  rw [← project_inner, star_eq_adjoint, star_eq_adjoint, adjoint_inner_right,
    adjoint_inner_right, ← h, ← inner_conj_symm, project_inner, inner_conj_symm]

theorem read_product (hl : D.Local U X Y)
    (ha : ∀ x, project V (operator U X (V x).val) = a x)
    (hb : ∀ x, D.compress U Y (V x) = V (b x)) (Ω : H) :
    project V (operator U X (operator U Y (V Ω).val)) = a (b Ω) := by
  rw [project, comp_apply, D.multiply U hl, hb]
  exact ha _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
