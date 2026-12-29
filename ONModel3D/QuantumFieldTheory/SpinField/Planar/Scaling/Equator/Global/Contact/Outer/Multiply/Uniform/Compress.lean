module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region

/-! Compressing a local matrix between uniform high-digit projections
leaves a matrix on the retained region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix UniqueCFT.Entropy Loop.Time.Light
open scoped Kronecker Matrix.Norms.L2Operator

variable {α : Type} [DecidableEq α] {F A D : Finset α}
local notation "Pattern" => UniqueCFT.Entropy.Pattern

def uniformCompressed (hFA : F ⊆ A) (X : Matrix (Pattern A) (Pattern A) ℂ) :
    Matrix (Pattern F) (Pattern F) ℂ :=
  uniformCompression (Matrix.reindex (Mutual.subsetSplit hFA) (Mutual.subsetSplit hFA) X)

theorem norm_uniformCompressed_le (hFA : F ⊆ A) (X : Matrix (Pattern A) (Pattern A) ℂ) :
    ‖uniformCompressed hFA X‖ ≤ ‖X‖ :=
  (norm_uniformCompression_le _).trans_eq (norm_reindex (Mutual.subsetSplit hFA) X)

private theorem reindex_uniform_left (hFA : F ⊆ A) (T : Matrix (Pattern F) (Pattern F) ℂ) :
    Matrix.reindex (Mutual.subsetSplit hFA).symm (Mutual.subsetSplit hFA).symm
        (T ⊗ₖ (1 : Matrix (Pattern (A \ F)) (Pattern (A \ F)) ℂ)) =
      (toEuclideanCLM (𝕜 := ℂ) (n := Pattern A)).symm (Wave.onRegion hFA T) := by
  rw [Wave.onRegion,StarAlgEquiv.symm_apply_apply]
  ext p q
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.of_apply]
  rfl

private theorem reindex_uniform_right (hFA : F ⊆ A) :
    Matrix.reindex (Mutual.subsetSplit hFA).symm (Mutual.subsetSplit hFA).symm
        ((1 : Matrix (Pattern F) (Pattern F) ℂ) ⊗ₖ uniformProject (Pattern (A \ F))) =
      (toEuclideanCLM (𝕜 := ℂ) (n := Pattern A)).symm
        (uniformOnRegion (show A \ F ⊆ A from Finset.sdiff_subset)) := by
  rw [uniformOnRegion,Wave.onRegion,StarAlgEquiv.symm_apply_apply]
  ext x y
  have hrest : Wave.rest A x = Wave.rest A y := by
    funext i
    exact ((Finset.mem_sdiff.mp i.prop).2 (Finset.mem_sdiff.mp i.prop).1).elim
  have hU : (A \ F) ∪ F = A := by rw [Finset.union_comm,Finset.union_sdiff_of_subset hFA]
  have hR : Wave.rest (A \ F) x = Wave.rest (A \ F) y ↔
      Wave.restrictBits hFA x = Wave.restrictBits hFA y :=
    (Wave.rest_iff disjoint_sdiff_self_right.symm hFA hU x y).trans (and_iff_left hrest)
  change (1 : Matrix (Pattern F) (Pattern F) ℂ) (Wave.restrictBits hFA x)
      (Wave.restrictBits hFA y) * uniformProject (Pattern (A \ F)) _ _ =
    uniformProject (Pattern (A \ F)) _ _ *
      (1 : Matrix (Pattern (A \ (A \ F))) (Pattern (A \ (A \ F))) ℂ) _ _
  simp only [Matrix.one_apply,uniformProject_apply,hR,mul_comm]

theorem onRegion_uniform_compress (hFA : F ⊆ A) (hAD : A ⊆ D)
    (X : Matrix (Pattern A) (Pattern A) ℂ) :
    let Q := uniformOnRegion (show A \ F ⊆ D from Finset.sdiff_subset.trans hAD)
    Q * Wave.onRegion hAD X * Q = Q * Wave.onRegion (hFA.trans hAD) (uniformCompressed hFA X) := by
  let e := Mutual.subsetSplit hFA
  let C := Matrix.reindexAlgEquiv ℂ ℂ e
  let act := (Edge.regionHom hAD).toAlgHom.comp C.symm.toAlgHom
  let X' := C X
  let Q' := (1 : Matrix (Pattern F) (Pattern F) ℂ) ⊗ₖ uniformProject (Pattern (A \ F))
  have hX : act X' = Wave.onRegion hAD X := by
    change Edge.regionHom hAD (C.symm (C X)) = _
    rw [AlgEquiv.symm_apply_apply,Edge.regionHom_apply]
  have hQ : act Q' = uniformOnRegion (show A \ F ⊆ D from Finset.sdiff_subset.trans hAD) := by
    change Edge.regionHom hAD (Matrix.reindex e.symm e.symm Q') = _
    rw [Edge.regionHom_apply,reindex_uniform_right hFA]
    simp only [uniformOnRegion,Edge.onRegion_trans]
  have hT : act (uniformCompression X' ⊗ₖ (1 : Matrix (Pattern (A \ F)) (Pattern (A \ F)) ℂ)) =
      Wave.onRegion (hFA.trans hAD) (uniformCompressed hFA X) := by
    change Edge.regionHom hAD (Matrix.reindex e.symm e.symm
      (uniformCompressed hFA X ⊗ₖ (1 : Matrix (Pattern (A \ F)) (Pattern (A \ F)) ℂ))) = _
    rw [Edge.regionHom_apply,reindex_uniform_left hFA,Edge.onRegion_trans]
  have h := congrArg act (uniformCompression_project X')
  change act (Q' * X' * Q') =
    act (Q' * (uniformCompression X' ⊗ₖ (1 : Matrix (Pattern (A \ F)) (Pattern (A \ F)) ℂ))) at h
  simpa only [map_mul,hQ,hX,hT] using h

theorem exists_uniform_compressed (hFA : F ⊆ A) (hAD : A ⊆ D)
    (X : Matrix (Pattern A) (Pattern A) ℂ) :
    let Q := uniformOnRegion (show A \ F ⊆ D from Finset.sdiff_subset.trans hAD)
    ∃ T : Matrix (Pattern F) (Pattern F) ℂ, ‖T‖ ≤ ‖X‖ ∧
      Q * Wave.onRegion hAD X * Q = Q * Wave.onRegion (hFA.trans hAD) T :=
  ⟨uniformCompressed hFA X,norm_uniformCompressed_le hFA X,onRegion_uniform_compress hFA hAD X⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
