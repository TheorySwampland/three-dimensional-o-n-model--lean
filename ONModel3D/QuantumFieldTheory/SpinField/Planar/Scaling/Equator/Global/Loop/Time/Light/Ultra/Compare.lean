module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular

/-! # Testing an orthogonal compression on the heat-generated subspace -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

theorem compare {v w : Space U E}
    (h : ∀ t : ℝ, 0 < t → ∀ x : sections E,
      ⟪D.evolution U (t*I) (vector U x),v⟫_ℂ =
        ⟪D.evolution U (t*I) (vector U x),w⟫_ℂ) :
    (D.regular U).orthogonalProjectionOnto v =
      (D.regular U).orthogonalProjectionOnto w := by
  have hs : D.regular U ≤ (innerSL ℂ (v-w)).ker := by
    apply Submodule.topologicalClosure_minimal _ _
      (ContinuousLinearMap.isClosed_ker _)
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,x,rfl⟩
    change ⟪v-w,D.evolution U (t*I) (vector U x)⟫_ℂ = 0
    rw [inner_eq_zero_symm,
      inner_sub_right,h t ht,sub_self]
  rw [← sub_eq_zero,← map_sub,Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact ((D.regular U).mem_orthogonal' _).mpr fun _ hy => hs hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
