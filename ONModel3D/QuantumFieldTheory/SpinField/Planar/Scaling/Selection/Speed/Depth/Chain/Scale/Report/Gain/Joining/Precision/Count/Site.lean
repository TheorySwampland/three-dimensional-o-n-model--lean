module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Count all connected supports of a given size at one lattice
point. The bound depends only on the range of adjacency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count

open Finset
open Shield.Frontier.Letter (Attached)
open scoped Classical

def Connected (H : ℝ) (X : Finset Site) : Prop :=
  X.Nonempty ∧ ∀ U V : Finset Site, U.Nonempty → V.Nonempty → X = U ∪ V →
    ∃ i ∈ U, ∃ j ∈ V, ‖i-j‖ ≤ H

def neighbors (H : ℝ) (j : Site) := (box ⌈H⌉₊).image fun z => z+j

def degree (H : ℝ) := max (1:ℝ) (box ⌈H⌉₊).card

def constant (H : ℝ) := base (degree H)

theorem one_le_constant (H : ℝ) : 1 ≤ constant H := base_one (le_max_left _ _)

variable {H : ℝ} {x : Site} {V : Finset Site} {n : ℕ} {S : Finset (Finset Site)}

theorem Connected.attached (h : Connected H V) (hx : x ∈ V) :
    Attached (neighbors H) {x} V := by
  intro U hu hn
  by_cases he : x ∈ U
  · exact ⟨x,he,Or.inl (mem_singleton_self _)⟩
  obtain ⟨i,hi,j,hj,hd⟩ := h.2 U (V \ U) hn
    ⟨x,mem_sdiff.mpr ⟨hx,he⟩⟩ (union_sdiff_of_subset hu).symm
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  refine ⟨i,hi,Or.inr ⟨j,hj,hj',mem_image.mpr ⟨i-j,?_,sub_add_cancel _ _⟩⟩⟩
  exact Critical.mem_box_norm.mpr (hd.trans (Nat.le_ceil H))

theorem site (h : ∀ V ∈ S, x ∈ V ∧ Connected H V ∧ V.card = n) :
    (S.card:ℝ) ≤ constant H ^ n := by
  refine root (D := degree H) (x := x) (E := neighbors H) (le_max_left _ _) ?_ fun V hV =>
    ⟨(h V hV).1,(h V hV).2.1.attached (h V hV).1,(h V hV).2.2⟩
  intro i
  exact (Nat.cast_le.mpr (card_image_le (s := box ⌈H⌉₊) (f := fun z => z+i))).trans
    (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count
end
