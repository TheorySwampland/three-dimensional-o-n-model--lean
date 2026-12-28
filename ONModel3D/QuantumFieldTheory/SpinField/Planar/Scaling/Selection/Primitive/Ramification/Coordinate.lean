module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Branch

/-! An analytic change of parameters on the base may be absorbed
in the finite projection. The rank of the projection is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open MvPowerSeries Selection.Projection Selection.Normalization
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β γ : Type} {P : Ideal (Formal ι)} {u : Formal β →ₐ[ℂ] Formal ι}

theorem degree_change (P : Ideal (Formal ι)) (u : Formal β →ₐ[ℂ] Formal ι)
    (e : Formal γ ≃ₐ[ℂ] Formal β) : degree P (u.comp e.toAlgHom) = degree P u := by
  exact @Algebra.finrank_eq_of_equiv_equiv _ _ _ _ (restriction P (u.comp e.toAlgHom)).toAlgebra
    _ _ _ _ (restriction P u).toAlgebra e.toRingEquiv (RingEquiv.refl _) rfl

theorem base_change [Fintype β] [Fintype ι] (hf : FiniteBase P u)
    (e : Formal γ ≃ₐ[ℂ] Formal β) (he : ∀ i, Conv (e (X i))) :
    FiniteBase P (u.comp e.toAlgHom) := by
  refine ⟨fun i => analytic_map u (local_formal u) hf.1 (he i),hf.2.1.comp e.injective,
    hf.2.2.comp e.toRingEquiv.finite⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
