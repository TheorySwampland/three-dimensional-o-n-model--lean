module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Refine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Refine only the magnetic points whose original reserved ball meets the insertion. Their number is bounded by the same grid as for active marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}
variable {κ : Type} {F : Frame κ} {l : Fin w.1} {b : Fin F.ends.count}
variable {a : Fin w.1} {b₀ : Spacing} {r : ℕ} {p : Frame.Place r}

structure Entry (A B : ℝ) (q : Sphere) (t : Spacing) (w : Family) : Prop where
  legal : Legal A B w.2
  thick : ∀ i, Room.thick A q (w.2 i)
  small : t.val ≤ 1
  avoid : ∀ i, (w.2 i).marks = 0 →
    q.2.val + A*(t.val*(w.2 i).first) < radius ((w.2 i).center-q.1)

theorem yield_chain (h : 0 < i.marks) : Flow.yield A t q i = i := by
  have he : (q,i) ∉ Touches A := fun ht => h.ne' ht.1
  exact ite_eq_right he

theorem yield_marks (A : ℝ) (t : Spacing) (q : Sphere) (i : Item) :
    (Flow.yield A t q i).marks = i.marks := by
  rw [Flow.yield]
  split
  · cases i <;> rfl
  rfl

theorem yield_center (A : ℝ) (t : Spacing) (q : Sphere) (i : Item) :
    (Flow.yield A t q i).center = i.center := by
  rw [Flow.yield]
  split
  · cases i <;> rfl
  rfl

theorem yield_hole (A : ℝ) (t : Spacing) (q : Sphere) (i : Item) :
    (Flow.yield A t q i).hole A = i.hole A := by
  rw [Flow.yield]
  split
  · cases i <;> rfl
  rfl

theorem yield_last (ht : t.val ≤ 1) (A B : ℝ) (q : Sphere) (i : Item) :
    (Flow.yield A t q i).last B ≤ i.last B := by
  rw [Flow.yield]
  split
  · rcases i with ⟨x,r,c⟩ | i
    · exact mul_le_of_le_one_left r.property.le ht
    exact le_rfl
  exact le_rfl

theorem yield_free (hA : 0 ≤ A) (ht : t.val ≤ 1) (q : Sphere) (hi : Free A B i j) :
    Free A B (Flow.yield A t q i) (Flow.yield A t q j) := by
  have h₁ := mul_le_mul_of_nonneg_left (yield_last ht A B q i) hA
  have h₂ := mul_le_mul_of_nonneg_left (yield_last ht A B q j) hA
  simp only [Free,Apart,Within,yield_center,yield_hole]
  rcases hi with hi|hi|hi
  · exact Or.inl ((add_le_add h₁ h₂).trans_lt hi)
  · exact Or.inr (Or.inl ((add_le_add le_rfl h₁).trans_lt hi))
  exact Or.inr (Or.inr ((add_le_add le_rfl h₂).trans_lt hi))

namespace Entry

variable (h : Entry A B q t w)

theorem spare (i : Fin w.1) (hi : (w.2 i).marks = 0) (hn : (q,w.2 i) ∉ Touches A) :
    Spared A B q (w.2 i) := by
  have hl : (w.2 i).last B = (w.2 i).first := by
    generalize w.2 i = x at hi ⊢
    rcases x with u|⟨x,r,m⟩
    · rfl
    exact False.elim (Nat.succ_ne_zero m hi)
  left
  rw [hl,radius_flip,add_comm]
  exact lt_of_not_ge fun he => hn ⟨hi,he⟩

include h

theorem count (hg : Covers S) (hr : Ratio A B) : touching A (w,q) ≤ S.card := by
  let T := Touches A
  have hp (i : Fin (sift T q w).1) :
      ((sift T q w).2 i).marks = 0 ∧
      radius (q.1-((sift T q w).2 i).center) ≤ A*((sift T q w).2 i).first + q.2.val :=
    back_mem T q w i
  exact point_count (q := q) (w := sift T q w) hr hg
    (h.legal.comp (back T q w).injective) (fun i => (hp i).1) (fun i => h.thick (back T q w i))
      (fun i => (hp i).2)

theorem before (hz : touching A (w,q) = 0) : Buffered A B q w := by
  refine ⟨h.legal,fun i hi => spare (w := w) i hi ?_,fun i _ => h.thick i⟩
  intro hm
  obtain ⟨j,_⟩ := back_surj hm
  exact Nat.not_lt_zero j.val (j.isLt.trans_eq hz)

theorem after (hA : 0 ≤ A) : Buffered A B q (each (Flow.yield A t) q w) := by
  refine ⟨fun i j hij => yield_free hA h.small q (h.legal hij),?_,?_⟩
  · intro i hi
    change Spared A B q (Flow.yield A t q (w.2 i))
    change (Flow.yield A t q (w.2 i)).marks = 0 at hi
    rw [yield_marks] at hi
    rw [Flow.yield]
    split
    · left
      have he := h.avoid i hi
      generalize w.2 i = x at he hi ⊢
      rcases x with u|⟨x,r,m⟩
      · exact he
      exact False.elim (Nat.succ_ne_zero m hi)
    · exact spare (w := w) i hi (by assumption)
  intro i hi
  change 0 < (Flow.yield A t q (w.2 i)).marks at hi
  rw [yield_marks] at hi
  change Room.thick A q (Flow.yield A t q (w.2 i))
  rw [yield_chain hi]
  exact h.thick i

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
