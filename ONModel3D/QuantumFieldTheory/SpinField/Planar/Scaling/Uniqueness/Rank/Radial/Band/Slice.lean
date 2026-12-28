module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Slice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Baire.Lemmas

/-! Countably many rational endpoints suffice. Each point may have
its own gap above the chosen energy. Local constancy at a rational
point inside that gap gives a common slice in a neighborhood. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Set Module Filter Selection.Threshold
open scoped Topology

variable {X I : Type*} [TopologicalSpace X]

theorem isOpen_rank (f : X → ℕ) : IsOpen {x | ∀ᶠ y in 𝓝 x, f y = f x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ∀ᶠ y in 𝓝 x, f y = f x at hx
  filter_upwards [hx, hx.eventually_nhds] with y hy hz
  exact hz.mono fun _ he => he.trans hy.symm

namespace Family

variable [BaireSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, CompleteSpace (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    (h : Family T C u)

include h

theorem regular_all :
    Dense {x | ∀ q : ℚ, ∀ᶠ y in 𝓝 x,
      finrank ℝ (low (T y) (C y) q) = finrank ℝ (low (T x) (C x) q)} := by
  let f := fun (q : ℚ) (x : X) => finrank ℝ (low (T x) (C x) q)
  have hd := dense_iInter_of_isOpen (fun q => isOpen_rank (f q)) (fun q => h.regular_low q)
  exact hd.mono fun _ hx => mem_iInter.mp hx

theorem regular_slice (L : ℝ)
    (hg : ∀ x, ∃ M : ℝ, L < M ∧ band (T x) L = band (T x) M) :
    Dense {x | ∃ M : ℝ, L < M ∧ ∀ᶠ y in 𝓝 x,
      y ∈ slice T C L M (finrank ℝ (low (T x) (C x) L))} := by
  have ho := isOpen_rank fun x => finrank ℝ (low (T x) (C x) L)
  refine ((h.regular_low L).inter_of_isOpen_left h.regular_all ho).mono fun x hx => ?_
  obtain ⟨M,hM,he⟩ := hg x
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hM
  have hb : band (T x) L = band (T x) q :=
    le_antisymm (band_mono hq.le) ((band_mono hq'.le).trans he.ge)
  refine ⟨q,hq,?_⟩
  filter_upwards [hx.1,hx.2 q] with y hy hy'
  exact ⟨hy,hy'.trans (congrArg (fun W : Submodule ℝ (E x) => finrank ℝ ↥(C x ⊓ W)) hb.symm)⟩

end Family
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
