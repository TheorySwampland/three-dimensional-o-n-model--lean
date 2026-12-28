module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Tile

/-!
# Counting the short pieces needed to complete a surface
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open Pressure (box_mem_iff)

namespace Strip

variable {k g m r : ℕ}

/-- At most 36 oriented lines, each with the same consecutive grid. -/
def indices (k g : ℕ) : Finset (Route × ℕ) :=
  Finset.univ ×ˢ Finset.range (8 * k / (g / 256) + 1)

def group (k g m : ℕ) (b : Route × ℕ) :=
  tile k m (g / 256) b.1 (-(4 * (k : ℤ)) + ↑(b.2 * (g / 256)))

theorem group_patch (hm : 1 ≤ m) (hmg : 256 * m ≤ g)
    (b) (hb : b ∈ indices k g) : Patch k g m (group k g m b) := by
  have h₁ := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hb).2)
  have h₂ : b.2 * (g / 256) ≤ 8 * k :=
    (Nat.mul_le_mul_right _ h₁).trans (Nat.div_mul_le_self _ _)
  exact tile_patch (by omega) (by omega) hm hmg _

theorem group_subset (k g m : ℕ) (b : Route × ℕ) :
    group k g m b ⊆ crossing (box (4 * k)) :=
  fun _ he => (mem_tile.mp he).1

theorem cover (hm : 1 ≤ m) (hmg : 256 * m ≤ g) :
    faces k m ∪ (indices k g).biUnion (group k g m) = crossing (box (4 * k)) := by
  apply Finset.Subset.antisymm
  · refine Finset.union_subset (faces_subset _ _) ?_
    intro e he
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp he
    exact group_subset _ _ _ b hb
  intro e he
  by_cases hf : e ∈ faces k m
  · exact Finset.mem_union_left _ hf
  obtain ⟨p, t, hl, hu, h₁, h₂⟩ := end_on_strip hm he hf
  obtain ⟨b, hb, hb₁, hb₂⟩ := interval_cover (by omega : 1 ≤ g / 256) hl
    (by omega : t ≤ -(4 * (k : ℤ)) + ↑(8 * k : ℕ))
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨(p, b), Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩)
  exact mem_tile.mpr ⟨he, ⟨t, hb₁, hb₂, h₁⟩, ⟨t, hb₁, hb₂, h₂⟩⟩

theorem count (hk : k ≤ r) (hg : 256 ≤ g) (hgr : g ≤ r) :
    (indices k g).card * g ≤ (36 * 4097) * r := by
  have hc : Fintype.card Route = 36 := by simp [Route]
  rw [indices, Finset.card_product, Finset.card_univ, Finset.card_range, hc, mul_assoc]
  let N := 8 * k / (g / 256)
  have h₁ : N * (g / 256) ≤ 8 * k := Nat.div_mul_le_self _ _
  have h₂ : N * g ≤ 512 * (N * (g / 256)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left N (by omega)
  change 36 * ((N + 1) * g) ≤ _
  rw [Nat.succ_mul N g]
  omega

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
