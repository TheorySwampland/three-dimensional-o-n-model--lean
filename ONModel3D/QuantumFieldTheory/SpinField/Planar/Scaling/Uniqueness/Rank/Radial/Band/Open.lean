module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Regular

/-! A regular point has a neighborhood on which the same two pairs
of cutoff energies witness regularity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Set Module Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {L : ℝ} {x : X}

theorem Regular.nearby_same (h : Regular T C L x) :
    ∀ᶠ y in 𝓝 x, ∃ k : Regular T C L y, k.q = h.q ∧ k.r = h.r ∧ k.M = h.M := by
  filter_upwards [h.endpoint, h.low_slice, h.high_slice, h.endpoint.eventually_nhds,
    h.low_slice.eventually_nhds, h.high_slice.eventually_nhds, h.left.eventually_nhds,
    h.right.eventually_nhds] with y he hl hu he' hl' hu' hq hr
  refine ⟨⟨h.q,h.r,h.M,h.qr,h.below,h.upper,?_,?_,?_,hq,hr⟩,rfl,rfl,rfl⟩
  · exact he'.mono fun _ hz => hz.trans he.symm
  · rwa [hl.1]
  · rwa [hu.1]

theorem Regular.nearby (h : Regular T C L x) : ∀ᶠ y in 𝓝 x, Nonempty (Regular T C L y) :=
  h.nearby_same.mono fun _ hy => hy.elim fun k _ => ⟨k⟩

theorem isOpen_regular (T : ∀ x, E x →L[ℝ] E x) (C : ∀ x, Submodule ℝ (E x)) (L : ℝ) :
    IsOpen {x | Nonempty (Regular T C L x)} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => hx.elim fun h => h.nearby

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
