module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Mask
public import Mathlib.Topology.MetricSpace.Thickening

/-! Separated enlargements for all reset operators at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set Critical UniqueCFT.Entropy.Sweep
open Contact (squareUnion_window openSquare)

namespace Halo

variable {ι : Type*} {g : ι → Halo} {t : ℝ} {μ : FieldLaw 2}

/-- One geometric arrangement supports all the marginal and reset observations. -/
structure Valid (g : ι → Halo) (μ : FieldLaw 2) (t : ℝ) : Prop where
  parameter : t ∈ Ioo (0:ℝ) 1
  smooth : Smooth g μ t
  inhabited : ∀ i, ((g i).hole t).Nonempty
  apart : Pairwise (fun i j => Disjoint (closure ((g i).outer t)) (closure ((g j).outer t)))

theorem hole_window (b : Halo) (t : ℝ) : Window (b.hole t) :=
  squareUnion_window _ _

theorem outer_window (b : Halo) (t : ℝ) : Window (b.outer t) :=
  squareUnion_window _ _

theorem Valid.contained (h : Valid g μ t) (i : ι) :
    closure ((g i).hole t) ⊆ (g i).outer t :=
  ((g i).bounds h.parameter).2.1

theorem Valid.disjoint (h : Valid g μ t) {i j : ι} (hne : i ≠ j) :
    Disjoint (closure ((g i).hole t)) (closure ((g j).hole t)) :=
  (h.apart hne).mono ((h.contained i).trans subset_closure) ((h.contained j).trans subset_closure)

open Metric Filter
open scoped Topology

theorem Valid.enlarge [Finite ι] (h : Valid g μ t) :
    ∃ U : ι → Set ℂ, (∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧
      closure ((g i).outer t) ⊆ U i) ∧
        Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) := by
  let K (i : ι) := closure ((g i).outer t)
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j : ι, i ≠ j →
      Disjoint (cthickening d (K i)) (cthickening d (K j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hn => (hn hij).elim
    obtain ⟨d,hd,hsep⟩ := (h.apart hij).exists_cthickenings
      (outer_window _ _).bounded.isCompact_closure isClosed_closure
    have hle : ∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ d :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hd)
    exact hle.mono fun _ hl _ => hsep.mono (cthickening_mono hl _) (cthickening_mono hl _)
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hsep⟩ := (hp.and he).exists
  refine ⟨fun i => thickening d (K i),fun i =>
    ⟨isOpen_thickening,(outer_window _ _).bounded.closure.thickening,
      self_subset_thickening hd _⟩,?_⟩
  exact fun i j hij => (hsep i j hij).mono (closure_thickening_subset_cthickening _ _)
    (closure_thickening_subset_cthickening _ _)

end Halo

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
