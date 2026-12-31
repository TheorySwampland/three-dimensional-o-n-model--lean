module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Definition

/-! Replace the part of each region near a contact by the same open disk, preserving unions and intersections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set

variable {R X Y : Set ℂ} {p q : ℂ} {a b w : ℝ}

def trim (R : Set ℂ) (p : ℂ) (a b : ℝ) (X : Set ℂ) :=
  (X ∩ R) ∪ (X \ closedBall p a) ∪ (R ∩ ball p b)

def clip (R : Set ℂ) (p q : ℂ) (a b : ℝ) (X : Set ℂ) :=
  trim R q a b (trim R p a b X)

theorem trim_open (hR : IsOpen R) (hX : IsOpen X) : IsOpen (trim R p a b X) :=
  ((hX.inter hR).union (hX.sdiff isClosed_closedBall)).union (hR.inter isOpen_ball)

theorem clip_open (hR : IsOpen R) (hX : IsOpen X) : IsOpen (clip R p q a b X) :=
  trim_open hR (trim_open hR hX)

theorem trim_inter :
    trim R p a b (X ∩ Y) = trim R p a b X ∩ trim R p a b Y := by
  ext x
  simp only [trim,mem_union,mem_inter_iff,mem_sdiff]
  tauto

theorem trim_union :
    trim R p a b (X ∪ Y) = trim R p a b X ∪ trim R p a b Y := by
  ext x
  simp only [trim,mem_union,mem_inter_iff,mem_sdiff]
  tauto

theorem clip_inter :
    clip R p q a b (X ∩ Y) = clip R p q a b X ∩ clip R p q a b Y := by
  rw [clip,trim_inter,trim_inter]
  rfl

theorem clip_union :
    clip R p q a b (X ∪ Y) = clip R p q a b X ∪ clip R p q a b Y := by
  rw [clip,trim_union,trim_union]
  rfl

theorem clip_sdiff : clip R p q a b X \ clip R p q a b Y ⊆ X \ Y := by
  have h {A B : Set ℂ} {p : ℂ} : trim R p a b A \ trim R p a b B ⊆ A \ B := by
    intro x hx
    simp only [trim,mem_union,mem_inter_iff,mem_sdiff] at *
    tauto
  exact h.trans h

theorem clip_inside (ha : w ≤ a) (hb : w ≤ b) {x : ℂ} (hx : min (dist x p) (dist x q) < w) :
    x ∈ clip R p q a b X ↔ x ∈ R := by
  rw [min_lt_iff] at hx
  unfold clip trim
  simp only [mem_union,mem_inter_iff,mem_sdiff,mem_ball,mem_closedBall]
  grind

theorem clip_gap (ha : w ≤ a) (hb : w ≤ b) {x : ℂ} (hx : x ∈ clip R p q a b X \ R ∨ x ∈ R \ clip R p q a b X) :
    w ≤ min (dist x p) (dist x q) ∧ (x ∈ X \ R ∨ x ∈ R \ X) := by
  constructor
  · by_contra h
    have hh := lt_of_not_ge h
    have he := clip_inside (R := R) (X := X) ha hb hh
    simp only [mem_sdiff] at hx
    tauto
  simp only [clip,trim,mem_union,mem_inter_iff,mem_sdiff] at *
  tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
