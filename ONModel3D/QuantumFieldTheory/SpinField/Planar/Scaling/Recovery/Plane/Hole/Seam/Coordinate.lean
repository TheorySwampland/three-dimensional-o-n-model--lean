module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A point away from the inner rectangle, outer edge and horizontal
seam lies in one of the four inset rectangles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam

/-- Coordinate test for the four inset rectangles, in the order top,
bottom, left and right. -/
theorem coordinate {u₀ v₀ u₁ v₁ δ M w x y : ℝ}
    (hw : 0 ≤ w) (hδ : w ≤ δ) (hM : w ≤ 1)
    (hx : |x| ≤ M-1) (hy : |y| ≤ M-1)
    (hB : ¬ ((u₀-2*δ ≤ x ∧ x ≤ v₀+2*δ) ∧ (u₁-2*δ ≤ y ∧ y ≤ v₁+2*δ)))
    (hlo : 2*w < |y-(u₁-δ)|) (hhi : 2*w < |y-(v₁+δ)|) :
    ((-M+w ≤ x ∧ x ≤ M-w) ∧ (v₁+δ+w ≤ y ∧ y ≤ M-w)) ∨
    ((-M+w ≤ x ∧ x ≤ M-w) ∧ (-M+w ≤ y ∧ y ≤ u₁-δ-w)) ∨
    ((-M+w ≤ x ∧ x ≤ u₀-δ-w) ∧ (u₁-δ+w ≤ y ∧ y ≤ v₁+δ-w)) ∨
    ((v₀+δ+w ≤ x ∧ x ≤ M-w) ∧ (u₁-δ+w ≤ y ∧ y ≤ v₁+δ-w)) := by
  have hx' : -M+w ≤ x ∧ x ≤ M-w := by
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    exact ⟨by linarith only [hl,hM], by linarith only [hr,hM]⟩
  obtain ⟨hb, ht⟩ := abs_le.mp hy
  by_cases hbot : y ≤ u₁-δ-w
  · exact Or.inr (Or.inl ⟨hx', by linarith only [hb,hM], hbot⟩)
  by_cases htop : v₁+δ+w ≤ y
  · exact Or.inl ⟨hx', htop, by linarith only [ht,hM]⟩
  have hym : u₁-δ+w ≤ y ∧ y ≤ v₁+δ-w := by
    constructor
    · rcases lt_abs.mp hlo with h | h
      · linarith only [h,hw]
      · linarith only [h,hw,lt_of_not_ge hbot]
    · rcases lt_abs.mp hhi with h | h
      · linarith only [h,hw,lt_of_not_ge htop]
      · linarith only [h,hw]
  have hyB : u₁-2*δ ≤ y ∧ y ≤ v₁+2*δ :=
    ⟨by linarith only [hym.1,hδ,hw], by linarith only [hym.2,hδ,hw]⟩
  by_cases hleft : u₀-2*δ ≤ x
  · have hright : v₀+2*δ < x := lt_of_not_ge fun h => hB ⟨⟨hleft,h⟩,hyB⟩
    exact Or.inr (Or.inr (Or.inr ⟨⟨by linarith only [hright,hδ],hx'.2⟩,hym⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hx'.1,by linarith only [lt_of_not_ge hleft,hδ]⟩,hym⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam
