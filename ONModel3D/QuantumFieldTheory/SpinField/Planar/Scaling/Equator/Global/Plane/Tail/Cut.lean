module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncating both the measured sites and the tested region costs at most their two geometric tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open Weight (price factor)

variable {μ : ProbabilityMeasure (Bit → Bool)} {β : ℝ}
    {U Z A : Finset Sweep.Site} {k m : ℕ}

theorem Bound.unpinned (h : Bound μ β) (V : Finset Bit) (A : Finset Sweep.Site) (hk : k ≤ m) :
    Pinned.profile μ V ∅ (block m A \ block k A) ≤ quota β A k := by
  apply price_le (Pinned.profile_submodular μ V ∅) (Pinned.profile_empty μ V ∅) _ A hk
  intro i
  by_cases hi : i ∈ V
  · rw [Pinned.profile_unpinned μ (Finset.singleton_subset_iff.mpr hi)]
    exact h i V
  have he : {i} ∩ (V \ ∅) = (∅ : Finset Bit) := by
    simp only [Finset.sdiff_empty]
    exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hi)
  simp only [Pinned.profile,he,finiteEntropy_empty,mul_zero,Finset.sum_const_zero]
  exact mul_nonneg (by norm_num) (Weight.price_nonneg _ _)

theorem Bound.truncate (h : Bound μ β) (hz : Z ⊆ U) (ha : A ⊆ U \ Z) (hk : k ≤ m) :
    |stage μ U m Z A - Pinned.profile μ (block m U) (block k Z) (block k A)| ≤
      quota β A k + quota β Z k := by
  have hl := Pinned.law μ (block m U)
  have hz' := block_mono (le_refl m) hz
  have ha' := block_mono (le_refl m) ha
  rw [block_sdiff] at ha'
  have hA := block_mono hk (Finset.Subset.refl A)
  have hZ := block_mono hk (Finset.Subset.refl Z)
  have h₁ := local_change hl hz' (hA.trans ha')
    (show block m A \ block k A ⊆ block m U \ (block m Z ∪ block k A) by grind)
  have h₂ := pin hl (hZ.trans hz')
    (show block m Z \ block k Z ⊆ block m U \ block k Z by grind)
    (show block k A ⊆ block m U \ (block k Z ∪ (block m Z \ block k Z)) by
      rw [Finset.union_sdiff_of_subset hZ]
      exact hA.trans ha')
  rw [Finset.union_sdiff_of_subset hA] at h₁
  rw [Finset.union_sdiff_of_subset hZ] at h₂
  exact (abs_sub_le _ _ _).trans
    (add_le_add (h₁.trans (h.unpinned _ A hk)) (h₂.trans (h.unpinned _ Z hk)))

theorem restrict (μ : ProbabilityMeasure (Bit → Bool)) (U Z A : Finset Sweep.Site) (m : ℕ) :
    stage μ U m Z A = stage μ (U ∪ Z) m Z (A ∩ (U \ Z)) := by
  have hu : block m (U ∪ Z) \ block m Z = block m U \ block m Z := by
    rw [block_union]
    ext
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  have ha := block_mono (le_refl m)
    (show A ∩ (U \ Z) ⊆ (U ∪ Z) \ Z by grind)
  rw [block_sdiff] at ha
  rw [stage,stage,Pinned.profile_of_subset μ ha,hu,block_inter,block_sdiff]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail
end
