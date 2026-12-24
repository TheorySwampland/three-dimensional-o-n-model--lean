module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
import Mathlib.Tactic.Linarith

/-! The block around a site is the maximal filled component which contains it, and
the representative of a site is retained. A retained site has no low site
within distance two, road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {D L B : Set Site} {x y z : Site} {l : ℕ}

theorem block_eq (hD : Tame D) (hB : Block D B) (hx : x ∈ B) : block D x = B := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨a, ha, hxa, hya⟩
    obtain ⟨B', hB', hs⟩ := exists_block hD ha hxa
    rcases hB'.eq_or_disjoint hB with rfl | hd
    · exact hs hya
    · exact (Set.disjoint_left.mp hd (hs hxa) hx).elim
  · obtain ⟨⟨a, ha, rfl⟩, _⟩ := hB
    exact fun y hy => ⟨a, ha, hx, hy⟩

theorem block_retained (hx : x ∈ retained D) : block D x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, ha, hxa, _⟩ => hx a ha hxa

theorem outer_empty : outer (∅ : Set Site) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h, _⟩ => h

theorem agent_retained (hx : x ∈ retained D) : agent D x = x := by
  rw [agent, block_retained hx, outer_empty]
  exact dite_eq_right fun ⟨_, h, _⟩ => h

theorem first_mem (x : Site) (hf : B.Finite) (hn : B.Nonempty) : first x B ∈ B := by
  have h : ∃ x ∈ B, ∀ y ∈ B, toLex x ≤ toLex y :=
    Set.exists_min_image B toLex hf hn
  rw [first, dite_eq_left h]
  exact h.choose_spec.1

theorem first_eq (x y : Site) (hf : B.Finite) (hn : B.Nonempty) : first x B = first y B := by
  have h : ∃ x ∈ B, ∀ y ∈ B, toLex x ≤ toLex y :=
    Set.exists_min_image B toLex hf hn
  rw [first, first, dite_eq_left h, dite_eq_left h]

theorem outer_finite (hf : B.Finite) : (outer B).Finite := by
  obtain ⟨l, hl⟩ := finite_box hf 0
  exact (Finset.finite_toSet _).subset (outer_subset_rim.trans (rim_subset hl))

theorem outer_nonempty (hf : B.Finite) (hn : B.Nonempty) : (outer B).Nonempty := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hy⟩ : ∃ y, y ∉ B := by
    by_contra h
    push Not at h
    exact site_infinite (hf.subset fun y _ => h y)
  by_contra hn
  exact hy (reachable_inside (joined_univ x (Set.mem_univ x) y (Set.mem_univ y)) hx
    fun u hu v hv => by_contra fun hc => hn ⟨v, hc, u, hu, hv⟩)

/-- The representative of a site of a block is an outer neighbour of the block. -/
theorem agent_outer (hD : Tame D) (hB : Block D B) (hx : x ∈ B) : agent D x ∈ outer B := by
  rw [agent, block_eq hD hB hx]
  exact first_mem x (outer_finite (hB.finite hD)) (outer_nonempty (hB.finite hD) ⟨x, hx⟩)

/-- All sites of a block have the same representative. -/
theorem agent_block (hD : Tame D) (hB : Block D B) (hx : x ∈ B) (hy : y ∈ B) :
    agent D x = agent D y := by
  rw [agent, agent, block_eq hD hB hx, block_eq hD hB hy]
  exact first_eq x y (outer_finite (hB.finite hD)) (outer_nonempty (hB.finite hD) ⟨x, hx⟩)

theorem agent_mem (hD : Tame D) (x : Site) : agent D x ∈ retained D := by
  by_cases hx : x ∈ retained D
  · rwa [agent_retained hx]
  · obtain ⟨B, hB, hxB⟩ := exists_block_mem hD hx
    exact hB.outer_retained hD (agent_outer hD hB hxB)

/-- No low site is within distance two of a retained site. -/
theorem retained_near (hx : x ∈ retained (near L 2)) (hy : dist x y ≤ 2) : y ∉ L := fun h =>
  retained_subset hx ⟨y, h, by simpa using hy⟩

/-- No low site is within distance one of an outer neighbour of a block. -/
theorem rim_high (hD : Tame (near L 2)) (hB : Block (near L 2) B) (hz : z ∈ rim B) : z ∉ L := by
  obtain ⟨u, hu, hd⟩ := hz
  refine retained_near (hB.outer_retained hD hu) ?_
  rw [dist_comm]
  linarith

/-- A representative at distance at least two is at the boundary of a block. -/
theorem agent_far (hD : Tame D) (hl : 1 ≤ l) (h : (l:ℝ) ≤ dist y (agent D y)) :
    ∃ z, dist z (agent D y) ≤ 1 ∧ y ∈ block D y ∧ z ∈ block D y ∧ y ∈ block D z ∧ z ∈ block D z ∧
      (l:ℝ) ≤ dist y z + 1 := by
  by_cases hy : y ∈ retained D
  · rw [agent_retained hy, dist_self] at h
    have : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  · obtain ⟨B, hB, hyB⟩ := exists_block_mem hD hy
    obtain ⟨_, z, hz, ha⟩ := agent_outer hD hB hyB
    have hd := Scalar.graph_step ha
    rw [block_eq hD hB hyB]
    refine ⟨z, hd, hyB, hz, ?_, ?_, ?_⟩
    · rwa [block_eq hD hB hz]
    · rwa [block_eq hD hB hz]
    · linarith [dist_triangle y z (agent D y)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
