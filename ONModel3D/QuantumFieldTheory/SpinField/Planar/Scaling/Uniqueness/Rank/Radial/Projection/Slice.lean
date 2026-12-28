module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Stability

/-!
# Restricting a fixed table to the equal-rank slice

Only the dimensions at the two endpoints enter the definition of
the slice. Their equality forces the intervening spectral gap.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    {L M : ℝ}

def slice (T : ∀ x, E x →L[ℝ] E x) (C : ∀ x, Submodule ℝ (E x))
    (L M : ℝ) (k : ℕ) : Set X :=
  {x | finrank ℝ (low (T x) (C x) L) = k ∧ finrank ℝ (low (T x) (C x) M) = k}

namespace Family

theorem restrict (h : Family T C u) (s : Set X) :
    Family (E := fun x : s => E x) (fun x => T x) (fun x => C x) (fun x => u x) where
  heat x := h.heat x
  finite x := h.finite x
  closed x := h.closed x
  invariant x := h.invariant x
  mem x := h.mem x
  separates x := h.separates x
  moments n i j := (h.moments n i j).comp continuous_subtypeVal

theorem stable_slice [∀ x, FiniteDimensional ℝ (low (T x) (C x) L)]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : ℝ}
    (h : Family T C u) (hr : L < M) (p : X)
    (hg : low (T p) (C p) L = low (T p) (C p) M)
    (b : OrthonormalBasis κ ℝ (low (T p) (C p) L))
    (t : Table (u p) (low (T p) (C p) L) b ε) :
    ∀ᶠ x in 𝓝[slice T C L M (Fintype.card κ)] p,
      Stable (low (T x) (C x) L) (u x) t.row ε := by
  let s := slice T C L M (Fintype.card κ)
  have h₁ : finrank ℝ (low (T p) (C p) L) = Fintype.card κ := finrank_eq_card_basis b.toBasis
  have hp : p ∈ s := ⟨h₁,by rw [← hg,h₁]⟩
  have h₂ (x : s) : low (T x) (C x) L = low (T x) (C x) M := by
    let := h.finite x M
    exact low_eq hr.le (x.property.1.trans x.property.2.symm)
  rw [nhdsWithin_eq_map_subtypeVal hp,eventually_map]
  exact (h.restrict s).near hr h₂ ⟨p,hp⟩ b t (.of_forall fun x => x.property.1.symm)

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
