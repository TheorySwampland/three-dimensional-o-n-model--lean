module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family

/-! # Selection in a bounded set of energies -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

open Selection.Threshold Selection.Threshold.Transport Module.End

variable {T : E →L[ℝ] E} {D : Set ℝ}

/-- An independent list of original preparations and a complete
orthonormal table of energies in the same subspace. At every
tolerance there are finite rows which realize the latter exactly
under projection. -/
structure Preparation (T : E →L[ℝ] E) (W : Submodule ℝ E) (u : I → E) (D : Set ℝ) where
  [finite : FiniteDimensional ℝ W]
  label : Fin (finrank ℝ W) → I
  gram : (Matrix.gram ℝ (project W u ∘ label)).det ≠ 0
  span : Submodule.span ℝ (range (project W u ∘ label)) = ⊤
  basis : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W
  energy : Fin (finrank ℝ W) → ℝ
  spectrum : ∀ i, energy i ∈ D ∧ 0 ≤ energy i ∧ (basis i).val ∈ level T (energy i)
  rows : ∀ ε > (0:ℝ), Nonempty (Table u W basis ε)

theorem prepare [CompleteSpace E] {L : ℝ} (ht : Cut.Heat T)
    (hf : FiniteDimensional ℝ (band T L)) (hc : IsClosed (C : Set E))
    (hi : ∀ v ∈ C, T v ∈ C) (hu : ∀ i, u i ∈ C) (hs : Separates C u)
    (hD : D ⊆ Iic L) : Nonempty (Preparation T (layer T C D) u D) := by
  let := layer_finite T C hD
  have hle : layer T C D ≤ C := inf_le_left
  obtain ⟨a,ha,hr⟩ := hs.gram hle
  obtain ⟨b,d,hd⟩ := energy_basis (D := D) ht hi
  exact ⟨{
    label := a
    gram := ha
    span := hr
    basis := b
    energy := d
    spectrum := hd
    rows := fun _ he => hs.table hc hu hle b he }⟩

theorem Preparation.cubic {T : E →L[ℝ] E} (a : Preparation T W u {3}) (i) :
    T (a.basis i).val = Real.exp (-3) • (a.basis i).val := by
  obtain ⟨hd,_,he⟩ := a.spectrum i
  rw [mem_singleton_iff.mp hd] at he
  exact mem_eigenspace_iff.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
