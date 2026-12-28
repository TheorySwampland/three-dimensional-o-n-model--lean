module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Geometry.Strip

/-!
# The six exterior faces of a rectangular strip
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


namespace Ramp

variable {e : Site × Site} {x : Site} {r : ℕ}

theorem mem_rect : x ∈ rect e ↔ ∀ i, e.1 i ≤ x i ∧ x i ≤ e.2 i := by
  simp only [rect, Fintype.mem_piFinset, Finset.mem_Icc]

def ends (d : Strip r) (n : ℕ) : Site × Site :=
  (fun j => if j = d.axis then
     if d.positive then d.outer - n + 1 else -d.outer
   else d.lo j,
   fun j => if j = d.axis then
     if d.positive then d.outer else -d.outer + n - 1
   else d.hi j)

theorem rect_ends (d : Strip r) (n : ℕ) : rect (ends d n) = d.D n := by
  unfold Strip.D rect
  congr 1
  funext j
  by_cases hj : j = d.axis
  · cases h : d.positive <;> simp [ends, hj, h]
  · simp [ends, hj]

def wallAt (e : Site × Site) (p : Fin 3 × Bool) : Site × Site :=
  let t := if p.2 then e.2 p.1 + 1 else e.1 p.1 - 1
  (fun j => if j = p.1 then t else e.1 j - 1,
   fun j => if j = p.1 then t else e.2 j + 1)

def frame (e : Site × Site) : Finset (Site × Site) :=
  Finset.univ.image (wallAt e)

theorem frame_card (e : Site × Site) : (frame e).card ≤ 6 :=
  (Finset.card_image_le (f := wallAt e) (s := Finset.univ)).trans_eq (by simp)

theorem frame_disjoint (e : Site × Site) :
    Disjoint (rect e) ((frame e).biUnion rect) := by
  refine Finset.disjoint_left.mpr fun x hx hz => ?_
  obtain ⟨a, ha, hx'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp ha
  have h₁ := mem_rect.mp hx i
  have h₂ := mem_rect.mp hx' i
  cases b <;> simp [wallAt] at h₂ <;> omega

private theorem near_frame (h : ∀ i, e.1 i - 1 ≤ x i ∧ x i ≤ e.2 i + 1) :
    x ∈ rect e ∪ (frame e).biUnion rect := by
  by_cases hx : x ∈ rect e
  · exact Finset.mem_union_left _ hx
  rw [mem_rect] at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  let b := decide (e.2 i < x i)
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_, Finset.mem_image_of_mem (wallAt e) (Finset.mem_univ (i,b)), mem_rect.mpr ?_⟩)
  intro j
  by_cases hj : j = i
  · subst j
    have hh := h i
    by_cases h' : e.2 i < x i <;> simp [wallAt, b, h'] <;> omega
  · simpa only [wallAt, ite_eq_right hj] using h j

private theorem touch {a : Site × Fin 3} (ha : a ∈ incidentBonds (rect e)) :
    a.1 ∈ rect e ∪ (frame e).biUnion rect ∧ target a ∈ rect e ∪ (frame e).biUnion rect := by
  have h (i : Fin 3) : a.1 i ≤ target a i ∧ target a i ≤ a.1 i + 1 := by
    by_cases hi : i = a.2 <;> simp [target, hi]
  have hh (i : Fin 3) : e.1 i - 1 ≤ a.1 i ∧ target a i ≤ e.2 i + 1 := by
    have := h i
    rcases mem_incident.mp ha with hl | hr
    · have := mem_rect.mp hl i
      omega
    · have := mem_rect.mp hr i
      omega
  constructor <;> apply near_frame <;> intro i <;>
    have := hh i <;> have := h i <;> omega

theorem frame_contains (e : Site × Site) :
    neighborhood (rect e) ⊆ rect e ∪ (frame e).biUnion rect := by
  refine Finset.union_subset Finset.subset_union_left (Finset.union_subset ?_ ?_)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (touch ha).1
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (touch ha).2

end Ramp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
