module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Rare
import Mathlib.Topology.Compactness.Compact

/-! A compact set covered by neighborhoods with uniformly negligible
visit counts also has negligible visits, os/vector/surface.md, lines 66–88. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ} {S T : Set (State N β)}

theorem rare_empty : Rare (∅ : Set (State N β)) := by
  intro ε hε
  refine Eventually.of_forall fun L μ => ?_
  have he : visits L μ ∅ = ∅ := by ext; simp [mem_visits]
  rw [he, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg hε.le (sq_nonneg _)

theorem Rare.mono (ht : Rare T) (h : S ⊆ T) : Rare S := by
  intro ε hε
  filter_upwards [ht ε hε] with L hL μ
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hL μ)
  intro x hx
  exact mem_visits.mpr ((mem_visits.mp hx).imp_right fun hm => h hm)

theorem Rare.union (hs : Rare S) (ht : Rare T) : Rare (S ∪ T) := by
  intro ε hε
  filter_upwards [hs (ε/2) (half_pos hε), ht (ε/2) (half_pos hε)] with L hS hT μ
  have he : visits L μ (S ∪ T) = visits L μ S ∪ visits L μ T := by
    ext
    simp only [mem_visits, Finset.mem_union, Set.mem_union, and_or_left]
  rw [he]
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (hS μ) (hT μ)).trans_eq (by rw [← add_mul, add_halves])

theorem rare_of_compact (hs : IsCompact S) (h : ∀ μ ∈ S, ∃ U ∈ 𝓝 μ, Rare U) : Rare S := by
  refine hs.induction_on (p := Rare) rare_empty (fun _ _ hst ht => ht.mono hst)
    (fun _ _ hs ht => hs.union ht) ?_
  intro μ hμ
  obtain ⟨U, hu, hr⟩ := h μ hμ
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, hr⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
