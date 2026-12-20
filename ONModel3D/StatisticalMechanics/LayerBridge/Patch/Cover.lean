module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Offset
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell

/-! A cover of the retained sites by separated cells, os/vector/patch.md,
lines 37–49. The roots are the distinct cell centers arising from the
retained sites, so there are at most as many roots as original sites. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

structure Cover (l h : ℕ) (B : Finset Site) where
  K : Finset Site
  sub : K ⊆ B
  loss : (2*l+2) * (B \ K).card ≤ 3 * (2*h+1) * B.card
  roots : Finset Site
  small : roots.card ≤ B.card
  separate : ∀ u ∈ roots, ∀ v ∈ roots, u ≠ v →
    Disjoint (neighborhood (cell l u)) (cell l v)
  inner : ∀ x ∈ K, ∃ u ∈ roots, move x (box h) ⊆ cell l u
  outer : ∀ u ∈ roots, ∃ x ∈ B, cell l u ⊆ move x (box (2*l))

variable {l h : ℕ}

theorem exists_cover (B : Finset Site) (hh : h ≤ l) : Nonempty (Cover l h B) := by
  obtain ⟨a, ha⟩ := exists_offset B hh
  let K := keep l h a B
  have hs : K ⊆ B := Finset.filter_subset _ _
  refine ⟨⟨K, hs, ha, K.image (center l a),
    Finset.card_image_le.trans (Finset.card_le_card hs), ?_, ?_, ?_⟩⟩
  · intro u hu v hv hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
    exact cell_separated l a x y hne
  · intro x hx
    exact ⟨center l a x, Finset.mem_image_of_mem _ hx, center_close l a x h (mem_keep.mp hx).2⟩
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨x, hs hx, cell_inside l a x h (mem_keep.mp hx).2⟩

namespace Cover

variable {B : Finset Site} (C : Cover l h B)

def region : Finset Site := C.roots.biUnion (cell l)

theorem cell_subset {u : Site} (hu : u ∈ C.roots) : cell l u ⊆ C.region :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨u, hu, hx⟩

theorem card_region : C.region.card ≤ (2*l+1)^3 * B.card := by
  unfold region
  refine Finset.card_biUnion_le.trans ?_
  simp only [cell, move, Finset.card_map, PhaseDiagram.Pressure.box_card, Finset.sum_const,
    smul_eq_mul]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ C.small

theorem kept : C.K ⊆ C.region := by
  intro x hx
  obtain ⟨u, hu, hi⟩ := C.inner x hx
  apply C.cell_subset hu
  apply hi
  exact mem_cell.mpr fun j => by simp

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
