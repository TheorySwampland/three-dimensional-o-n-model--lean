module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Slice

/-! A pair of common slices provides two continuous cutoff functions
near a regular point. Their difference isolates the endpoint sector. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Set Module Filter Selection.Threshold
open scoped Topology

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

structure Regular (T : ∀ x, E x →L[ℝ] E x) (C : ∀ x, Submodule ℝ (E x)) (L : ℝ) (x : X) where
  q : ℝ
  r : ℝ
  M : ℝ
  qr : q < r
  below : r < L
  upper : L < M
  endpoint : ∀ᶠ y in 𝓝 x, finrank ℝ ↥(C y ⊓ level (T y) L) =
    finrank ℝ ↥(C x ⊓ level (T x) L)
  low_slice : ∀ᶠ y in 𝓝 x, y ∈ slice T C q r (finrank ℝ (low (T x) (C x) q))
  high_slice : ∀ᶠ y in 𝓝 x, y ∈ slice T C L M (finrank ℝ (low (T x) (C x) L))
  left : ∀ᶠ y in 𝓝 x, low (T y) (C y) q = layer (T y) (C y) (Iio L)
  right : ∀ᶠ y in 𝓝 x, low (T y) (C y) r = layer (T y) (C y) (Iio L)

theorem isOpen_sliced (T : ∀ x, E x →L[ℝ] E x) (C : ∀ x, Submodule ℝ (E x)) (L : ℝ) :
    IsOpen {x | ∃ M : ℝ, L < M ∧ ∀ᶠ y in 𝓝 x,
      y ∈ slice T C L M (finrank ℝ (low (T x) (C x) L))} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨M,hM,hs⟩ := hx
  filter_upwards [hs,hs.eventually_nhds] with y hy hz
  refine ⟨M,hM,?_⟩
  rwa [hy.1]

namespace Family

variable {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    (h : Family T C u)

include h

theorem regular_both [BaireSpace X] [∀ x, CompleteSpace (E x)] (L : ℝ)
    (hg : ∀ x, ∃ M : ℝ, L < M ∧ band (T x) L = band (T x) M)
    (hc : Dense {x | ∀ᶠ y in 𝓝 x, finrank ℝ ↥(C y ⊓ level (T y) L) =
      finrank ℝ ↥(C x ⊓ level (T x) L)}) :
    Dense {x | Nonempty (Regular T C L x)} := by
  have hu := (h.regular_slice L hg).inter_of_isOpen_left h.regular_all (isOpen_sliced T C L)
  have ho := isOpen_rank fun x => finrank ℝ ↥(C x ⊓ level (T x) L)
  refine (hc.inter_of_isOpen_left hu ho).mono fun x hx => ?_
  obtain ⟨M,hM,hs⟩ := hx.2.1
  let := h.finite x L
  obtain ⟨a,ha,he⟩ := gap_below (L := L) (h.heat x) (h.invariant x)
  have hb : ∀ᶠ y in 𝓝 x,
      finrank ℝ (layer (T y) (C y) (Iio L)) = finrank ℝ (layer (T x) (C x) (Iio L)) := by
    filter_upwards [hx.1,hs] with y hy hy'
    let := h.finite y L
    have hl := (low_rank (L := L) (h.heat y) (h.invariant y)).symm.trans
      (hy'.1.trans (low_rank (L := L) (h.heat x) (h.invariant x)))
    rw [hy] at hl
    exact Nat.add_right_cancel hl
  have heq (t : ℚ) (hat : a < (t : ℝ)) (ht : (t : ℝ) < L) :
      ∀ᶠ y in 𝓝 x, low (T y) (C y) t = layer (T y) (C y) (Iio L) := by
    have ht' : low (T x) (C x) t = layer (T x) (C x) (Iio L) :=
      le_antisymm (low_le_below ht) (he.ge.trans (inf_le_inf_left _ (band_mono hat.le)))
    filter_upwards [hx.2.2 t,hb] with y hy hy'
    let := h.finite y L
    apply low_eq_below ht
    rw [hy,hy',ht']
  obtain ⟨q,haq,hq⟩ := exists_rat_btwn ha
  obtain ⟨r,hqr,hr⟩ := exists_rat_btwn hq
  have hl := heq q haq hq
  have hu' := heq r (haq.trans hqr) hr
  refine ⟨⟨q,r,M,hqr,hr,hM,hx.1,?_,hs,hl,hu'⟩⟩
  filter_upwards [hl,hu',hx.2.2 q] with y h₁ h₂ hy
  refine ⟨hy,?_⟩
  rwa [h₂,← h₁]

end Family
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
