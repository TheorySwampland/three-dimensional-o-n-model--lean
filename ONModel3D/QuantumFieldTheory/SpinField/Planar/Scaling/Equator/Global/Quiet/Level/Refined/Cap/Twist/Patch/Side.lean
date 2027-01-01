module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Gap
import Mathlib.Tactic.Linarith

/-! In a neighborhood of either comparison point, the angular
part is constant. The true boundary there is one of the two
concentric disks, selected separately on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped ComplexConjugate
variable {e z y a b : ℂ} {s R p q u w r d t σ : ℝ}

variable {α : ℝ}
open scoped Classical

def side (p q α : ℝ) (z : ℂ) := if z ∈ Fan.sweep α then q else p

theorem range (h : p ≤ q) (z : ℂ) (α : ℝ) : side p q α z ∈ Icc p q := by
  unfold side
  split
  · exact ⟨h,le_rfl⟩
  exact ⟨le_rfl,h⟩

theorem layer (h : Selected (Fan.point α) w r) (hw : 0 < w) (hl : w ≤ 1/10000)
    (hz : ‖z‖ = 1) (hr : dist z (Fan.point α) = r) (hy : dist y z < 2*w) :
    y ∈ Fan.sweep α ↔ z ∈ Fan.sweep α := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.faces hw hl (Fan.unit α) hr
  have ha : y ∈ Fan.entry ↔ z ∈ Fan.entry := constant (axial hz h₁ h₂) hy
  have hd := rotated hz (show ‖-Fan.point α‖ = 1 by rw [norm_neg,Fan.unit]) h₃
    (by rwa [neg_neg])
  rw [neg_mul] at hd
  have hb : y ∈ Fan.exit α ↔ z ∈ Fan.exit α := constant hd hy
  unfold Fan.sweep
  split
  · rfl
  split
  · rfl
  split
  · exact and_congr ha hb
  exact or_congr ha hb

theorem region (h : Selected (Fan.point α) w r) (hw : 0 < w) (hl : w ≤ 1/10000)
    (hz : ‖z‖ = 1) (hr : dist z (Fan.point α) = r) (hy : dist y z < 2*w)
    (hp : p ≤ q) :
    y ∈ Fan.region p q α ↔ ‖y‖ < side p q α z := by
  simp only [Fan.region,mem_union,mem_inter_iff,mem_ball_zero_iff,layer h hw hl hz hr hy]
  by_cases hs : z ∈ Fan.sweep α
  · rw [side,ite_eq_left hs]
    exact ⟨fun hg => hg.elim (fun ht => ht.trans_le hp) And.left,fun ht => .inr ⟨ht,hs⟩⟩
  rw [side,ite_eq_right hs]
  exact ⟨fun hg => hg.elim id (fun ht => (hs ht.2).elim),fun ht => .inl ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
