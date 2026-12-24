module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Exterior
import Mathlib.Order.Preorder.Finite

/-! The maximal filled components of an obstacle set whose components are finite.
Different blocks are disjoint and not adjacent, the sites next to a block are
retained, and a path avoiding the retained sites stays in one block,
continuity/road.md sections 2, 3 and 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {D E B C : Set Site} {a b x y : Site}

/-- The filled component of an obstacle. -/
def hull (D : Set Site) (a : Site) : Set Site := fill (cluster D a)

/-- The sites in no filled component. -/
def retained (D : Set Site) : Set Site := {x | ∀ a ∈ D, x ∉ hull D a}

/-- Every component is finite and only finitely many filled components contain a site. -/
structure Tame (D : Set Site) : Prop where
  finite : ∀ a ∈ D, (cluster D a).Finite
  local_finite : ∀ x, {B | x ∈ B ∧ ∃ a ∈ D, B = hull D a}.Finite

/-- A maximal filled component. -/
def Block (D B : Set Site) : Prop :=
  (∃ a ∈ D, B = hull D a) ∧ ∀ b ∈ D, B ⊆ hull D b → hull D b ⊆ B

theorem mem_hull_self (D : Set Site) (a : Site) : a ∈ hull D a :=
  subset_fill _ (mem_cluster_self D a)

theorem retained_subset : retained D ⊆ Dᶜ := fun x hx hd => hx x hd (mem_hull_self D x)

theorem hull_joined (D : Set Site) (a : Site) : Joined (hull D a) :=
  fill_joined (cluster_joined D a)

theorem hull_nested (D : Set Site) (a b : Site) :
    hull D a ⊆ hull D b ∨ hull D b ⊆ hull D a ∨ Disjoint (hull D a) (hull D b) := by
  by_cases h : Disjoint (cluster D a) (cluster D b)
  · exact fill_nested (cluster_joined D a) (cluster_joined D b) h
  · obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp h
    have : hull D a = hull D b := by rw [hull, hull, ← cluster_eq hz, ← cluster_eq hz']
    exact .inl this.subset

/-- Disjoint filled components are not adjacent. -/
theorem hull_apart (ha : a ∈ D) (hb : b ∈ D) (h : Disjoint (hull D a) (hull D b))
    (hx : x ∈ hull D a) (hy : y ∈ hull D b) : ¬ (linked Set.univ).Adj x y := by
  intro hn
  have hx' : x ∈ cluster D a :=
    fill_boundary hx (fun h' => Set.disjoint_left.mp h h' hy) hn
  have hy' : y ∈ cluster D b :=
    fill_boundary hy (fun h' => Set.disjoint_left.mp h hx h') hn.symm
  have hs : (linked D).Adj x y := linked_adj.mpr
    ⟨cluster_subset ha hx', cluster_subset hb hy', (linked_adj.mp hn).2.2⟩
  have hc : y ∈ cluster D a := SimpleGraph.Reachable.trans hx' hs.reachable
  exact Set.disjoint_left.mp h (subset_fill _ hc) hy

/-- Filling is monotone in the obstacle. -/
theorem hull_mono (h : D ⊆ E) (a : Site) : hull D a ⊆ hull E a := fill_mono (cluster_mono h a)

theorem retained_anti (h : D ⊆ E) : retained E ⊆ retained D :=
  fun _ hx a ha hd => hx a (h ha) (hull_mono h a hd)

namespace Block

theorem joined (h : Block D B) : Joined B := by
  obtain ⟨⟨a, _, rfl⟩, _⟩ := h
  exact hull_joined D a

theorem finite (h : Block D B) (hD : Tame D) : B.Finite := by
  obtain ⟨⟨a, ha, rfl⟩, _⟩ := h
  exact fill_finite (hD.finite a ha)

theorem compl_joined (h : Block D B) (hD : Tame D) : Joined Bᶜ := by
  obtain ⟨⟨a, ha, rfl⟩, _⟩ := h
  exact fill_compl_joined (hD.finite a ha)

theorem eq_or_disjoint (hB : Block D B) (hC : Block D C) : B = C ∨ Disjoint B C := by
  obtain ⟨⟨a, ha, rfl⟩, hB⟩ := hB
  obtain ⟨⟨b, hb, rfl⟩, hC⟩ := hC
  rcases hull_nested D a b with h | h | h
  · exact .inl (h.antisymm (hB b hb h))
  · exact .inl ((hC a ha h).antisymm h)
  · exact .inr h

/-- Adjacent sites of two blocks lie in the same block. -/
theorem eq_of_adj (hB : Block D B) (hC : Block D C) (hx : x ∈ B) (hy : y ∈ C)
    (h : (linked Set.univ).Adj x y) : B = C := by
  rcases hB.eq_or_disjoint hC with he | hd
  · exact he
  · obtain ⟨⟨a, ha, rfl⟩, _⟩ := hB
    obtain ⟨⟨b, hb, rfl⟩, _⟩ := hC
    exact (hull_apart ha hb hd hx hy h).elim

theorem not_retained (hB : Block D B) (hx : x ∈ B) : x ∉ retained D := by
  obtain ⟨⟨a, ha, rfl⟩, _⟩ := hB
  exact fun h => h a ha hx

end Block

/-- Every filled component lies in a block. -/
theorem exists_block (hD : Tame D) (ha : a ∈ D) (hx : x ∈ hull D a) :
    ∃ B, Block D B ∧ hull D a ⊆ B := by
  obtain ⟨B, hB, hm⟩ := (hD.local_finite x).exists_le_maximal ⟨hx, a, ha, rfl⟩
  refine ⟨B, ⟨hm.prop.2, fun b hb h => hm.le_of_ge ⟨h hm.prop.1, b, hb, rfl⟩ h⟩, hB⟩

theorem exists_block_mem (hD : Tame D) (hx : x ∉ retained D) : ∃ B, Block D B ∧ x ∈ B := by
  simp only [retained, Set.mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨B, hB, hs⟩ := exists_block hD ha hx
  exact ⟨B, hB, hs hx⟩

/-- The outer neighbours of a block are retained. -/
theorem Block.outer_retained (hB : Block D B) (hD : Tame D) : outer B ⊆ retained D := by
  rintro y ⟨hy, x, hx, h⟩
  by_contra hn
  obtain ⟨C, hC, hy'⟩ := exists_block_mem hD hn
  exact hy (hB.eq_of_adj hC hx hy' h ▸ hy')

/-- A path which avoids the retained sites stays in one block. -/
theorem Block.path (hB : Block D B) (hD : Tame D) (hx : x ∈ B)
    (h : (linked (retained D)ᶜ).Reachable x y) : y ∈ B := by
  refine reachable_inside h hx fun u hu v hv => ?_
  obtain ⟨_, hv', hi⟩ := linked_adj.mp hv
  obtain ⟨C, hC, hvC⟩ := exists_block_mem hD hv'
  exact hB.eq_of_adj hC hu hvC (linked_adj.mpr ⟨Set.mem_univ _, Set.mem_univ _, hi⟩) ▸ hvC

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
