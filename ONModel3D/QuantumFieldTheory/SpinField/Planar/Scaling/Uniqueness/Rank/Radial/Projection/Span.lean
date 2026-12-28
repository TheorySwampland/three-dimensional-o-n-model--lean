module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Exact projection of a separating family

A finite-dimensional subspace of the detected sector is generated
by the projected preparations. One can select the generators from
the original family, with a nonzero projected Gram determinant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

def Separates (C : Submodule ℝ E) (u : I → E) : Prop :=
  ∀ v ∈ C, (∀ i, ⟪u i,v⟫_ℝ = 0) → v = 0

theorem Separates.mono (h : Separates C u) (hle : W ≤ C) : Separates W u :=
  fun v hv => h v (hle hv)

variable [FiniteDimensional ℝ W]

def project (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : I → E) (i : I) : W :=
  W.orthogonalProjectionOnto (u i)

theorem project_pair (i : I) (v : W) :
    ⟪project W u i,v⟫_ℝ = ⟪u i,v.val⟫_ℝ :=
  W.inner_orthogonalProjectionOnto_eq_of_mem_right v (u i)

theorem Separates.total (h : Separates C u) (hle : W ≤ C) :
    span ℝ (range (project W u)) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun v hv => ?_
  rw [Submodule.mem_bot]
  apply Subtype.ext
  refine h v.val (hle v.property) fun i => ?_
  rw [← project_pair]
  exact hv _ (subset_span (mem_range_self i))

theorem Separates.basis (h : Separates C u) (hle : W ≤ C) :
    ∃ a : Fin (finrank ℝ W) → I, ∃ b : Basis (Fin (finrank ℝ W)) ℝ W,
      ∀ i, b i = project W u (a i) := by
  have hf := Submodule.exists_fun_fin_finrank_span_eq ℝ (range (project W u))
  rw [h.total hle,finrank_top] at hf
  obtain ⟨f,hu,hs,hi⟩ := hf
  choose a ha using hu
  exact ⟨a,Basis.mk hi hs.ge,fun i => (Basis.mk_apply _ _ _).trans (ha i).symm⟩

theorem Separates.gram (h : Separates C u) (hle : W ≤ C) :
    ∃ a : Fin (finrank ℝ W) → I,
      (Matrix.gram ℝ (project W u ∘ a)).det ≠ 0 ∧ span ℝ (range (project W u ∘ a)) = ⊤ := by
  obtain ⟨a,b,hb⟩ := h.basis hle
  refine ⟨a,?_⟩
  rw [show project W u ∘ a = b from (funext hb).symm]
  exact ⟨Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent,b.span_eq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
