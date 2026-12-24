module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Reach
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Block
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Route

/-! The states which are reached before the retained set. The low sites of every
environment on the way are low sites of the pair of the first and the present
environment, so the present site is connected to the start outside the retained
set of this pair, continuity/road.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set
open Color
open Mark (Axes)
open Directional (adjacent mem_adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open Retain (kept obstacle low block)
open scoped ENNReal Classical

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {x : Site} {z w : State N}
  {η η' ζ ζ' : SpinConfiguration N}

/-- The second environment is later than the first one. -/
def Later (β : ℝ) (E : Axes N) (η ζ : SpinConfiguration N) : Prop :=
  (∀ y, height β 0 (amplitude E.p ζ) y ≤ height β 0 (amplitude E.p η) y) ∧
    ∀ y, height β 0 (amplitude E.q η) y ≤ height β 0 (amplitude E.q ζ) y

theorem Later.trans (h : Later β E η ζ) (h' : Later β E ζ ζ') : Later β E η ζ' :=
  ⟨fun y => (h'.1 y).trans (h.1 y), fun y => (h.2 y).trans (h'.2 y)⟩

theorem obstacle_mono (h : Later β E η η') (h' : Later β E ζ ζ') :
    obstacle β E t η' ζ ⊆ obstacle β E t η ζ' := by
  have hl : low β E t η' ζ ⊆ low β E t η ζ' := by
    rintro y (hy | hy)
    · exact .inl ((h'.1 y).trans_lt hy)
    · exact .inr ((h.2 y).trans_lt hy)
  exact fun y ⟨w, hw, hd⟩ => ⟨w, hl hw, hd⟩

theorem later_next (hβ : 0 < β) (hz : z ∈ within β E) (h : Next E z w) : Later β E z.2 w.2 := by
  obtain ⟨θ, hθ, ha, _, he⟩ := h
  have hc := covered_of_inner hz
  rw [cover_of_mem hc] at he
  rw [he]
  exact ⟨height_p_forward hβ.le hc hθ ha, height_q_forward hβ.le hc hθ ha⟩

/-- The states which can be reached from a site and an environment before the
retained set. -/
def trail (β : ℝ) (E : Axes N) (t : ℝ) (x : Site) (η : SpinConfiguration N) : Set (State N) :=
  {z | z ∈ within β E ∧ Later β E η z.2 ∧ x ∉ retained (obstacle β E t η z.2) ∧
    (linked (retained (obstacle β E t η z.2))ᶜ).Reachable x z.1}

theorem trail_start (h : η ∈ inner β E) (hx : x ∉ kept β E t η) :
    (x, η) ∈ trail β E t x η :=
  ⟨h, ⟨fun _ => le_rfl, fun _ => le_rfl⟩, hx, .refl _⟩

theorem trail_next (hβ : 0 < β) (hz : z ∈ trail β E t x η) (h : Next E z w)
    (hw : w.1 ∉ kept β E t w.2) : w ∈ trail β E t x η := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 := later_next hβ h1 h
  have h6 := h2.trans h5
  have hs : (retained (obstacle β E t η z.2))ᶜ ⊆ (retained (obstacle β E t η w.2))ᶜ :=
    compl_subset_compl.mpr (retained_anti (obstacle_mono ⟨fun _ => le_rfl, fun _ => le_rfl⟩ h5))
  have hw' : w.1 ∈ (retained (obstacle β E t η w.2))ᶜ := fun h7 =>
    hw (retained_anti (obstacle_mono h6 ⟨fun _ => le_rfl, fun _ => le_rfl⟩) h7)
  have hz' := hs (reachable_mem h4 h3)
  refine ⟨next_within hβ h1 h, h6, hs h3, (h4.mono (linked_mono hs)).trans ?_⟩
  refine SimpleGraph.Adj.reachable (linked_adj.mpr ⟨hz', hw', ?_⟩)
  obtain ⟨θ, _, _, ha, _⟩ := h
  obtain ⟨i, h7 | h7⟩ := mem_adjacent.mp ha
  · exact ⟨i, .inl h7⟩
  · exact ⟨i, .inr (by rw [h7, sub_add_cancel])⟩

/-- A state on the trail lies in the block of the start. -/
theorem trail_block (hz : z ∈ trail β E t x η) (hT : Tame (obstacle β E t η z.2)) :
    x ∈ block (obstacle β E t η z.2) x ∧ z.1 ∈ block (obstacle β E t η z.2) x := by
  obtain ⟨_, _, h3, h4⟩ := hz
  obtain ⟨B, hB, hx⟩ := exists_block_mem hT h3
  have hy := hB.path hT hx h4
  obtain ⟨a, ha, he⟩ := hB.1
  subst he
  exact ⟨⟨a, ha, hx, hx⟩, a, ha, hx, hy⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
