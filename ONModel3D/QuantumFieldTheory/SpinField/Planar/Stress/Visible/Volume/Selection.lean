module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Selecting visible words in a low-energy subspace

The test vectors need only have dense linear span. Projecting to an
arbitrary finite-dimensional subspace turns this condition into
ordinary spanning, so the chosen family consists of individual tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Module Submodule
open scoped InnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : X → H} {V : Submodule ℝ H}

/-- Every finite part of the rank is realized by a finite-dimensional
subspace, even when the ambient low-energy space is not known to be closed. -/
theorem finite_piece {k : ℕ} (hk : (k : Cardinal) ≤ Module.rank ℝ V) :
    ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ W ≤ V ∧ finrank ℝ W = k := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank hk
  let W := Submodule.span ℝ (Set.range (V.subtype ∘ v))
  have he := hv.map' V.subtype V.ker_subtype
  refine ⟨W,?_,Submodule.span_le.mpr ?_,(finrank_span_eq_card he).trans (Fintype.card_fin k)⟩
  · exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  · rintro _ ⟨j,rfl⟩
    exact (v j).property

theorem span_project (hF : Dense (Submodule.span ℝ (Set.range F) : Set H))
    (W : Submodule ℝ H) [FiniteDimensional ℝ W] :
    Submodule.span ℝ (Set.range (W.orthogonalProjectionOnto ∘ F)) = ⊤ := by
  let T := Submodule.span ℝ (Set.range (W.orthogonalProjectionOnto ∘ F))
  have hsub : Submodule.span ℝ (Set.range F) ≤ T.comap W.orthogonalProjectionOnto.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨x,rfl⟩
  have hs : (Submodule.span ℝ (Set.range F) : Set H) ⊆
      W.orthogonalProjectionOnto ⁻¹' (T : Set W) := fun _ hx => hsub hx
  apply top_unique
  intro x _
  have hx : W.orthogonalProjectionOnto x ∈ T :=
    closure_minimal hs (T.isClosed_of_finiteDimensional.preimage W.orthogonalProjectionOnto.continuous)
      (hF x)
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hx

theorem independent_project (hF : Dense (Submodule.span ℝ (Set.range F) : Set H))
    (W : Submodule ℝ H) [FiniteDimensional ℝ W] :
    ∃ f : Fin (finrank ℝ W) → X,
      LinearIndependent ℝ (fun i => W.orthogonalProjectionOnto (F (f i))) := by
  let g := W.orthogonalProjectionOnto ∘ F
  obtain ⟨κ,a,_,hspan,hi⟩ := exists_linearIndependent' ℝ g
  have ht : ⊤ ≤ Submodule.span ℝ (Set.range (g ∘ a)) := by
    rw [hspan,show Submodule.span ℝ (Set.range g) = ⊤ from span_project hF W]
  let b := Module.Basis.mk hi ht
  let e := (Module.finBasis ℝ W).indexEquiv b
  exact ⟨a ∘ e,hi.comp e e.injective⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
