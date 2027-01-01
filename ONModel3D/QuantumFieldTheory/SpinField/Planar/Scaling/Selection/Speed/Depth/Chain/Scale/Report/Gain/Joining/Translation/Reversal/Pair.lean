module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two absolute bounds and their difference, with the same error scale throughout a transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {k i d e l n : ℕ} {E A B C R : ℝ} {x y z w : ℂ}
    {f g f' g' : ℂ → ℂ}

structure Pair (E A : ℝ) (x y : ℂ) : Prop where
  left : ‖x‖ ≤ A
  right : ‖y‖ ≤ A
  diff : ‖x-y‖ ≤ A*E

theorem Pair.nonneg (h : Pair E A x y) : 0 ≤ A := (norm_nonneg _).trans h.left

theorem Pair.mono (h : Pair E A x y) (he : 0 ≤ E) (hab : A ≤ B) : Pair E B x y :=
  ⟨h.left.trans hab,h.right.trans hab,h.diff.trans (mul_le_mul_of_nonneg_right hab he)⟩

theorem Pair.zero (he : 0 ≤ E) (ha : 0 ≤ A) : Pair E A 0 0 := by
  exact ⟨by simpa using ha, by simpa using ha, by simpa using mul_nonneg ha he⟩

theorem Pair.sub (h : Pair E A x y) (h' : Pair E B z w) : Pair E (A+B) (x-z) (y-w) := by
  refine ⟨(norm_sub_le ..).trans (add_le_add h.left h'.left),
    (norm_sub_le ..).trans (add_le_add h.right h'.right),?_⟩
  rw [show x-z-(y-w) = x-y-(z-w) by ring,add_mul]
  exact (norm_sub_le ..).trans (add_le_add h.diff h'.diff)

theorem Pair.mul (h : Pair E A x y) (h' : Pair E B z w) (he : 0 ≤ E) :
    Pair E (2*A*B) (x*z) (y*w) := by
  have ha := h.nonneg
  have hb := h'.nonneg
  have hab : A*B ≤ 2*A*B := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  constructor
  · rw [norm_mul]
    exact (mul_le_mul h.left h'.left (norm_nonneg _) ha).trans hab
  · rw [norm_mul]
    exact (mul_le_mul h.right h'.right (norm_nonneg _) ha).trans hab
  rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h.left h'.diff (norm_nonneg _) ha)
    (mul_le_mul h.diff h'.right (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem Pair.sum {ι : Type*} {s : Finset ι} {F G : ι → ℂ} (h : ∀ j ∈ s, Pair E A (F j) (G j)) :
    Pair E (s.card*A) (∑ j ∈ s, F j) (∑ j ∈ s, G j) := by
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using
      (norm_sum_le s F).trans (sum_le_sum fun j hj => (h j hj).left)
  · simpa only [sum_const,nsmul_eq_mul] using
      (norm_sum_le s G).trans (sum_le_sum fun j hj => (h j hj).right)
  rw [← sum_sub_distrib,mul_assoc]
  simpa only [sum_const,nsmul_eq_mul] using
    (norm_sum_le s (fun j => F j-G j)).trans (sum_le_sum fun j hj => (h j hj).diff)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
