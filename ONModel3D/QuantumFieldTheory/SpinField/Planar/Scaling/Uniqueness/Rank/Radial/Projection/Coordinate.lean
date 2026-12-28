module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Stability

/-! # Continuous coordinates read directly against finite preparations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

variable {κ : Type*} [Fintype κ] [FiniteDimensional ℝ W] {ε : ℝ}

namespace Table

variable {b : OrthonormalBasis κ ℝ W}

def readout (_ : Table u W b ε) : W ≃L[ℝ] (κ → ℝ) :=
  b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)

theorem readout_apply (t : Table u W b ε) (x : W) (i : κ) :
    t.readout x i = ⟪combine u (t.row i),x.val⟫_ℝ :=
  (b.repr_apply_apply x i).trans (t.pair i x).symm

theorem readout_basis [DecidableEq κ] (t : Table u W b ε) (i j : κ) :
    t.readout (b j) i = if i = j then 1 else 0 :=
  (b.repr_apply_apply (b j) i).trans (b.inner_eq_ite i j)

end Table

def reading (W : Submodule ℝ E) (u : I → E) (r : κ → I →₀ ℝ) : W →L[ℝ] κ → ℝ :=
  ContinuousLinearMap.pi fun i => (innerSL ℝ (combine u (r i))).comp W.subtypeL

namespace Stable

variable [DecidableEq κ] {r : κ → I →₀ ℝ}

theorem injective (h : Stable W u r ε) : Function.Injective (reading W u r) := by
  refine injective_iff_map_eq_zero (reading W u r) |>.mpr fun x hx => ?_
  have hs : Submodule.span ℝ (range (columns W u r)) ≤ (ℝ ∙ x)ᗮ := by
    refine span_le.mpr (range_subset_iff.mpr fun i => ?_)
    apply mem_orthogonal_singleton_iff_inner_left.mpr
    rw [columns,W.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact congrFun hx i
  rw [h.span] at hs
  exact inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_left.mp (hs (show x ∈ (⊤ : Submodule ℝ W) from Submodule.mem_top)))

def readout (h : Stable W u r ε) : W ≃L[ℝ] (κ → ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (reading W u r).toLinearMap h.injective
    (by obtain ⟨b,_⟩ := h.basis; rw [finrank_eq_card_basis b,Module.finrank_pi])).toContinuousLinearEquiv

theorem readout_apply (h : Stable W u r ε) (x : W) (i : κ) :
    h.readout x i = ⟪combine u (r i),x.val⟫_ℝ := rfl

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
