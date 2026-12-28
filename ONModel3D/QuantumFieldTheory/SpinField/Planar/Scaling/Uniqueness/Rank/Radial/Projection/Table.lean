module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Lift
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite tables for a prescribed orthonormal energy basis

Each row is an actual finite linear combination of labels. Its
projection is the requested basis element. Only the small perpendicular
remainders enter the error in a pairing of two such tables.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

variable {κ : Type*} [Fintype κ] [FiniteDimensional ℝ W] {ε η : ℝ}

structure Table (u : I → E) (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (b : OrthonormalBasis κ ℝ W) (ε : ℝ) where
  row : κ → I →₀ ℝ
  projection : ∀ i, W.orthogonalProjectionOnto (combine u (row i)) = b i
  close : ∀ i, ‖combine u (row i) - (b i).val‖ < ε

theorem Separates.table [CompleteSpace E] (h : Separates C u)
    (hc : IsClosed (C : Set E)) (hu : ∀ i, u i ∈ C) (hle : W ≤ C)
    (b : OrthonormalBasis κ ℝ W) (hε : 0 < ε) : Nonempty (Table u W b ε) := by
  choose c hp ha using fun i => h.approximate hc hu hle (b i) hε
  exact ⟨c,hp,ha⟩

namespace Table

variable {b : OrthonormalBasis κ ℝ W} (t : Table u W b ε) (s : Table u W b η)

def vector (i : κ) : E := combine u (t.row i)

theorem mem (hu : ∀ i, u i ∈ C) (i : κ) : t.vector i ∈ C :=
  combine_mem hu _

theorem pair (i : κ) (v : W) : ⟪t.vector i,v.val⟫_ℝ = ⟪b i,v⟫_ℝ := by
  rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_right v,vector,t.projection]

theorem independent : LinearIndependent ℝ t.vector := by
  apply LinearIndependent.of_comp W.orthogonalProjectionOnto.toLinearMap
  rw [show W.orthogonalProjectionOnto.toLinearMap ∘ t.vector = b from funext t.projection]
  exact b.orthonormal.linearIndependent

theorem determinant [DecidableEq κ] : (Matrix.gram ℝ t.vector).det ≠ 0 :=
  Matrix.det_gram_ne_zero_iff_linearIndependent.mpr t.independent

theorem error_pair (i j : κ) :
    ⟪t.vector i,s.vector j⟫_ℝ - ⟪b i,b j⟫_ℝ =
      ⟪t.vector i - (b i).val,s.vector j - (b j).val⟫_ℝ := by
  have hs : ⟪(b i).val,s.vector j⟫_ℝ = ⟪b i,b j⟫_ℝ := by
    rw [real_inner_comm,s.pair,real_inner_comm]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,t.pair,hs,
    ← W.coe_inner (b i) (b j),sub_self,sub_zero]

theorem cross [DecidableEq κ] (i j : κ) :
    |⟪t.vector i,s.vector j⟫_ℝ - (if i = j then 1 else 0)| < ε*η := by
  rw [← b.inner_eq_ite,t.error_pair s]
  exact (abs_real_inner_le_norm _ _).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (t.close i).le (s.close j) (norm_nonneg _)
      ((norm_nonneg _).trans_lt (t.close i)))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
