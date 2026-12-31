module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost

/-! Independent grids remain admissible when the two families of coordinate circles avoid one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

def Safe (a b : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k*b ≤ (12:ℝ) → ∀ j : ℕ, 0 < j →
    a^4 ≤ |(k:ℝ)*b - j*a|

structure Grid (K : Finset (ℂ × ℝ)) (a b : ℝ) : Prop where
  pos : 0 < a
  pos' : 0 < b
  unit : a ≤ 1
  unit' : b ≤ 1
  left : Spaced K a
  right : Spaced K b
  across : Safe a b

private theorem split (h : Allowed a b i) : Allowed (2*a) a i ∨ Allowed (2*b) b i := by
  obtain ⟨hc,hp,k,hk|hk⟩ := h
  · exact .inl ⟨hc,hp,k,.inr hk⟩
  exact .inr ⟨hc,hp,k,.inr hk⟩

theorem Grid.inner (g : Grid K a b) (hi : i ∈ K ∨ Allowed a b i) : (min a b)^4 ≤ i.2 := by
  have hl := pow_le_pow_left₀ (le_min g.pos.le g.pos'.le) (min_le_left a b) 4
  have hr := pow_le_pow_left₀ (le_min g.pos.le g.pos'.le) (min_le_right a b) 4
  rcases hi with hi|hi
  · exact hl.trans (g.left.1 i hi)
  rcases split hi with h|h
  · exact hl.trans ((Dyadic.fourth_le g.pos g.unit).trans (Dyadic.radius g.pos h))
  exact hr.trans ((Dyadic.fourth_le g.pos' g.unit').trans (Dyadic.radius g.pos' h))

theorem Grid.cross (g : Grid K a b) (hi : Allowed (2*a) a i)
    (hj : Allowed (2*b) b j) (h : j.2 ≤ 12) : a^4 ≤ dist i j := by
  obtain ⟨k,hk,he⟩ := Dyadic.multiple hi
  obtain ⟨l,hl,hf⟩ := Dyadic.multiple hj
  rw [Prod.dist_eq,Real.dist_eq,he,hf,abs_sub_comm]
  exact le_max_of_le_right (g.across l hl (hf.symm.trans_le h) k hk)

theorem Grid.gap (g : Grid K a b)
    (hi : i ∈ K ∨ (Allowed a b i ∧ i.2 ≤ 12))
    (hj : j ∈ K ∨ (Allowed a b j ∧ j.2 ≤ 12))
    (h : i ≠ j) : (min a b)^4 ≤ dist i j := by
  have hl := pow_le_pow_left₀ (le_min g.pos.le g.pos'.le) (min_le_left a b) 4
  have hr := pow_le_pow_left₀ (le_min g.pos.le g.pos'.le) (min_le_right a b) 4
  have one {i j : ℂ × ℝ} (h₁ : i ∈ K) (h₂ : Allowed a b j) : (min a b)^4 ≤ dist i j := by
    rcases split h₂ with k|k
    · exact hl.trans (g.left.cross h₁ k)
    exact hr.trans (g.right.cross h₁ k)
  rcases hi with hi|⟨hi,hi'⟩ <;> rcases hj with hj|⟨hj,hj'⟩
  · exact hl.trans (g.left.2.1 _ hi _ hj h)
  · exact one hi hj
  · exact (one hj hi).trans_eq (dist_comm ..)
  rcases split hi with p|p <;> rcases split hj with q|q
  · exact hl.trans (g.left.union g.pos g.unit (.inr p) (.inr q) h)
  · exact hl.trans (g.cross p q hj')
  · exact (hl.trans (g.cross q p hi')).trans_eq (dist_comm ..)
  exact hr.trans (g.right.union g.pos' g.unit' (.inr p) (.inr q) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
