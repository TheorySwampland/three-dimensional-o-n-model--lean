module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-! # The binary tail for the finite digit states of the XY model

The constant is fixed before choosing the lattice size, the cuts,
or the digit depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail

open Filter MeasureTheory StatisticalMechanics Prior Prior.Volume UniqueCFT.Entropy
open Plane (sample data block block_disjoint layer)

theorem digit {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {A B Z W : Finset Sweep.Site} {T S : Finset Site}
      (hAB : Disjoint A B), Disjoint Z W → Disjoint (A ∪ B) (Z ∪ W) →
      Cut n Z A (layer n \ (Z ∪ A)) T → Cut n W B (layer n \ (W ∪ B)) S →
      (∫ σ, Prior.excess n Z A (layer n \ (Z ∪ A)) T σ ^ p ∂(sample n).toMeasure) ≤ K^p →
      (∫ σ, Prior.excess n W B (layer n \ (W ∪ B)) S σ ^ p ∂(sample n).toMeasure) ≤ K^p →
      (∫ σ, (max 0 (Prior.point (sample n) ∅ (flat Z) (flat W) σ))^p
        ∂(sample n).toMeasure) ≤ K^p →
      ∀ᶠ k : ℕ in atTop,
        let ρ := Mutual.finiteJoint (data (sample n)) (block k (layer n)) (block_disjoint k hAB)
        Soft ρ (Mutual.product ρ) C p := by
  obtain ⟨c,hc,hs⟩ := Spectrum.bound hp hK
  have hp₀ : 0 ≤ p := (zero_lt_one.trans hp).le
  let q := K^p * (2 : ℝ)^p
  refine ⟨(1 + (2 * (c + c) + q)) * (4 : ℝ)^p, by positivity, ?_⟩
  intro n A B Z W T S hAB hZW hcross hcut₁ hcut₂ hm₁ hm₂ hm₃
  obtain ⟨hZ,_,_⟩ := inside_flat hcut₁
  obtain ⟨hW,_,_⟩ := inside_flat hcut₂
  filter_upwards [hs hcut₁ hm₁, hs hcut₂ hm₂, ratio hp₀ hZW hZ hW hm₃] with k h₁ h₂ h₃
  have hZA : Z ∪ A ⊆ layer n := hcut₁.cover ▸ Finset.subset_union_left
  have hWB : W ∪ B ⊆ layer n := hcut₂.cover ▸ Finset.subset_union_left
  have hR : block k A ∪ block k B ⊆
      block k (layer n) \ (block k Z ∪ block k W) := by
    rw [← Plane.block_union, ← Plane.block_union, ← Plane.block_sdiff]
    refine Plane.block_mono le_rfl (Finset.subset_sdiff.mpr ⟨?_, hcross⟩)
    exact Finset.union_subset (Finset.subset_union_right.trans hZA) (Finset.subset_union_right.trans hWB)
  have complement (U V : Finset Sweep.Site) :
      (block k (layer n) \ block k U) \ block k V = block k (layer n \ (U ∪ V)) := by
    rw [← Plane.block_sdiff, ← Plane.block_sdiff]
    congr 1
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine finite (data (sample n)) hp₀ hc hc (by positivity : 0 ≤ q)
    (block_disjoint k hZW) (Plane.block_mono le_rfl (Finset.subset_union_left.trans hZA))
    (Plane.block_mono le_rfl (Finset.subset_union_left.trans hWB)) (block_disjoint k hAB) hR ?_ ?_ h₃
  · intro L hL
    simpa only [Pinned.branch, complement, Spectrum.average] using h₁ L hL
  · intro L hL
    simpa only [Pinned.branch, complement, Spectrum.average] using h₂ L hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail
end
