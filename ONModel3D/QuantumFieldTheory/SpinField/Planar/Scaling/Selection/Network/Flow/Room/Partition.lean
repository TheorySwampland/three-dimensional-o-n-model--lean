module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split a diagram into two groups at a scale with a vacant annulus. Only an additive absolute constant is lost in the joint price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

theorem join_sum (v w : Family) :
    (join v w).2 ∘ finSumFinEquiv = Sum.elim v.2 w.2 := by
  funext i
  cases i with
  | inl i => simp only [join,Function.comp_apply,finSumFinEquiv_apply_left,
    Fin.append_left,Sum.elim_inl]
  | inr i => simp only [join,Function.comp_apply,finSumFinEquiv_apply_right,
    Fin.append_right,Sum.elim_inr]

theorem transfer_sum (B : ℝ) (v w : Family) :
    expense B (Sum.elim v.2 w.2) = expense B (join v w).2 := by
  rw [← join_sum]; exact expense_equiv (B := B) (x := (join v w).2) finSumFinEquiv

def splitCost := 1 + 8*unitVolume*log 32

theorem partition (hR : 0 < R) (hr : 0 < r) (hr₁ : r ≤ 8*R) (hr₂ : R/4 ≤ r)
    (hs : r ≤ breadth B v.2) (hd : breadth B v.2 ≤ 8*R)
    {x : Point 2} (hi : ∀ i, radius ((v.2 i).center - x) ≤ r/4)
    (ho : ∀ i, (w.2 i).first ≤ r → 4*r ≤ radius ((w.2 i).center - x)) :
    Bill.Loss 0 0 splitCost (bill B v + bill B w) (bill B (join v w)) := by
  have h₀ : breadth B v.2 ≤ breadth B (Sum.elim v.2 w.2) :=
    breadth_comp (x := Sum.elim v.2 w.2) Sum.inl
  have h₁ := expense_split hr hi ho (hs.trans h₀) hr₁ hd
  rw [transfer_sum] at h₁
  have h₂ : log (8*R/r) ≤ log 32 :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hr).mpr (by linarith only [hr₂]))
  have hv := unitVolume_pos
  refine ⟨le_rfl,le_rfl,?_,?_⟩
  · change count (join v w).2 + 0 ≤ count v.2 + count w.2 + 0
    rw [count_join]
  exact h₁.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity))))

def wide (q : Sphere) : Sphere := (q.1,⟨8*q.2.val,mul_pos (by norm_num) q.2.property⟩)

theorem wide_breadth (B : ℝ) (s : Sphere)
    (hi : ∀ i, radius ((w.2 i).center - s.1) ≤ s.2.val)
    (hl : ∀ i, (w.2 i).last B ≤ s.2.val) :
    breadth B (pad w (wide s)).2 ≤ 8*s.2.val := by
  have hr : 0 < s.2.val := s.2.property
  have hc (i : Fin (pad w (wide s)).1) :
      radius (((pad w (wide s)).2 i).center-s.1) ≤ s.2.val := by
    cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using hi i
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact (radial_zero s.1).le.trans hr.le
  refine breadth_le (by positivity) (fun i => ?_) (fun i j => ?_)
  · cases i using Fin.addCases with
    | left i =>
      simp only [pad,join,Fin.append_left]
      linarith only [hl i,hr]
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact le_rfl
  have ht := triangle ((pad w (wide s)).2 i).center s.1 ((pad w (wide s)).2 j).center
  rw [radius_flip s.1 _] at ht
  linarith only [ht,hc i,hc j,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
