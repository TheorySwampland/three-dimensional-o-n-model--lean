module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Tail.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-! Separate the two angular records before taking the digit limit.
The spectral constants are fixed before either temperature or volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Tail

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (data block block_disjoint layer)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (inside_flat)
open Equator.Contact.Outer (Soft)
open Equator.Contact.Outer.Tail (finite)

theorem digit {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) {n : ℕ} {A B Z W : Finset Sweep.Site} {T S : Finset Site}
      (hAB : Disjoint A B), Disjoint Z W → Disjoint (A ∪ B) (Z ∪ W) →
      Cut n Z A (layer n \ (Z ∪ A)) T → Cut n W B (layer n \ (W ∪ B)) S →
      (∫ σ, Surface.excess β n Z A (layer n \ (Z ∪ A)) T σ ^ p ∂(sample β n).toMeasure) ≤ K^p →
      (∫ σ, Surface.excess β n W B (layer n \ (W ∪ B)) S σ ^ p ∂(sample β n).toMeasure) ≤ K^p →
      (∫ σ, (max 0 (Equator.Prior.point (sample β n) ∅ (flat Z) (flat W) σ))^p
        ∂(sample β n).toMeasure) ≤ K^p →
      ∀ᶠ k : ℕ in atTop,
        let ρ := Mutual.finiteJoint (data (sample β n)) (block k (layer n)) (block_disjoint k hAB)
        Soft ρ (Mutual.product ρ) C p := by
  obtain ⟨c,hc,hs⟩ := Spectrum.bound hp hK
  have hp₀ : 0 ≤ p := (zero_lt_one.trans hp).le
  let q := K^p * (2 : ℝ)^p
  refine ⟨(1 + (2 * (c + c) + q)) * (4 : ℝ)^p, by positivity, ?_⟩
  intro β n A B Z W T S hAB hZW hcross hcut₁ hcut₂ hm₁ hm₂ hm₃
  obtain ⟨hZ,_,_⟩ := inside_flat hcut₁
  obtain ⟨hW,_,_⟩ := inside_flat hcut₂
  filter_upwards [hs β hcut₁ hm₁, hs β hcut₂ hm₂, ratio β hp₀ hZW hZ hW hm₃] with k h₁ h₂ h₃
  have hZA : Z ∪ A ⊆ layer n := hcut₁.cover ▸ Finset.subset_union_left
  have hWB : W ∪ B ⊆ layer n := hcut₂.cover ▸ Finset.subset_union_left
  have hR : block k A ∪ block k B ⊆
      block k (layer n) \ (block k Z ∪ block k W) := by
    rw [← Equator.Plane.block_union, ← Equator.Plane.block_union, ← Equator.Plane.block_sdiff]
    refine Equator.Plane.block_mono le_rfl (Finset.subset_sdiff.mpr ⟨?_, hcross⟩)
    exact Finset.union_subset (Finset.subset_union_right.trans hZA) (Finset.subset_union_right.trans hWB)
  have complement (U V : Finset Sweep.Site) :
      (block k (layer n) \ block k U) \ block k V = block k (layer n \ (U ∪ V)) := by
    rw [← Equator.Plane.block_sdiff, ← Equator.Plane.block_sdiff]
    congr 1
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine finite (data (sample β n)) hp₀ hc hc (by positivity : 0 ≤ q)
    (block_disjoint k hZW) (Equator.Plane.block_mono le_rfl (Finset.subset_union_left.trans hZA))
    (Equator.Plane.block_mono le_rfl (Finset.subset_union_left.trans hWB)) (block_disjoint k hAB) hR ?_ ?_ h₃
  · intro L hL
    simpa only [Pinned.branch, complement, Spectrum.average] using h₁ L hL
  · intro L hL
    simpa only [Pinned.branch, complement, Spectrum.average] using h₂ L hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Tail
end
