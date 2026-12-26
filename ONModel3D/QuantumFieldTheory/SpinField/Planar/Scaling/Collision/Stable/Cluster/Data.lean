module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Definition
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Compactness of each word separately suffices to take a common
ultralimit, even when the set of labels is uncountable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Filter
open scoped Topology

variable {I : Type} {ι : Type*}

/-- Separate bounds on the different words suffice. -/
theorem cluster_data (L : Ultrafilter ι) {A : ι → Data I}
    (hb : ∀ p n, ∃ C : ℝ, ∀ᶠ i in (L : Filter ι), ‖A i p n‖ ≤ C) :
    ∃ F : Data I, ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n)) := by
  have h (p n : List I) : ∃ z, Tendsto (fun i => A i p n) L (𝓝 z) := by
    obtain ⟨C,hC⟩ := hb p n
    have hm : Metric.closedBall (0 : ℂ) C ∈ L.map (fun i => A i p n) := by
      apply Ultrafilter.mem_map.mpr
      exact hC.mono fun i hi => Metric.mem_closedBall.mpr (by simpa using hi)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' _ hm
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z,hz⟩
  choose F hF using h
  exact ⟨F,hF⟩

/-- On the finite support of two fixed words the pairwise bounds can be
made simultaneous. The bound and the event both depend on the words. -/
theorem bound_on_words {L : Filter ι} {A : ι → Data I}
    (hb : ∀ x y, ∃ C : ℝ, ∀ᶠ i in L, (A i [x] [y]).re ≤ C) (p n : List I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in L, ∀ x ∈ p, ∀ y ∈ n, (A i [x] [y]).re ≤ C := by
  choose B hB using hb
  have hfin := p.finite_toSet.prod n.finite_toSet
  obtain ⟨D,hD⟩ := (hfin.image (Function.uncurry B)).bddAbove
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  have ht : ∀ᶠ i in L, ∀ z ∈ {x | x ∈ p} ×ˢ {y | y ∈ n},
      (A i [z.1] [z.2]).re ≤ B z.1 z.2 :=
    hfin.eventually_all.mpr fun z _ => hB z.1 z.2
  filter_upwards [ht] with i hi x hx y hy
  have hxy : (x,y) ∈ {x | x ∈ p} ×ˢ {y | y ∈ n} := ⟨hx,hy⟩
  exact (hi (x,y) hxy).trans ((hD (Set.mem_image_of_mem _ hxy)).trans (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
