module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absence of all marked hits makes the whole chain avoid the insertion, even in a gap between two consecutive rings. -/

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

def Spared (A B : ℝ) (q : Sphere) (i : Item) : Prop :=
  q.2.val + A*i.last B < radius (i.center - q.1) ∨
    radius (i.center - q.1) + q.2.val < i.hole A

def ClearBand (A B : ℝ) (q : Sphere) (i : Item) : Prop :=
  ∀ k s, MarkAt B s k i → ¬MeetsBand A B k s q

theorem ClearBand.spared (hi : ClearBand A B q i) (h : Ratio A B) (hc : 0 < i.marks) :
    Spared A B q i := by
  rcases i with u | ⟨x,t,n⟩
  · exact False.elim (lt_irrefl 0 hc)
  change q.2.val + A*(t.val*B^n) < radius (x-q.1) ∨ radius (x-q.1)+q.2.val < t.val/A
  rw [radius_flip]
  by_cases h₀ : radius (q.1-x)+q.2.val < t.val/A
  · exact Or.inr h₀
  have hg (k : ℕ) (hk : k ≤ n) : q.2.val + A*(t.val*B^k) < radius (q.1-x) := by
    induction k with
    | zero =>
      have hm : MarkAt B (x,t) 0 (.inr (x,t,n)) := ⟨t,n,rfl,Nat.zero_le _,by rw [pow_zero,mul_one]⟩
      rw [pow_zero,mul_one]
      by_contra! hh
      exact hi 0 (x,t) hm ⟨by simpa only [edge,ite_true] using le_of_not_gt h₀,
        by change radius (q.1-x)-q.2.val ≤ A*t.val; linarith only [hh]⟩
    | succ k ih =>
      have hv := ih (by omega)
      let s : Sphere := (x,⟨t.val*B^(k+1),mul_pos t.property (pow_pos h.base _)⟩)
      have hm : MarkAt B s (k+1) (.inr (x,t,n)) := ⟨t,n,rfl,hk,rfl⟩
      by_contra! hh
      have hq : 0 < q.2.val := q.2.property
      refine hi _ _ hm ⟨?_,?_⟩
      · change edge A B (k+1) (t.val*B^(k+1)) ≤ radius (q.1-x)+q.2.val
        rw [edge,ite_eq_right (Nat.succ_ne_zero _),pow_succ,← mul_assoc,
          mul_div_cancel_right₀ _ h.base.ne']
        linarith only [hv,hq]
      change radius (q.1-x)-q.2.val ≤ A*(t.val*B^(k+1))
      linarith only [hh]
  exact Or.inl (hg n le_rfl)

theorem point_hit (h : Ratio A B) (hg : Covers S) (hp : i.marks = 0) (ht : thick A q i)
    (hc : radius (q.1-i.center) ≤ A*i.first + q.2.val) :
    ∃ v ∈ S, holds A B i (sample q v) := by
  rcases i with ⟨x,t,c⟩ | ⟨x,t,n⟩
  · let s : Sphere := (x,t)
    change radius (q.1-x) ≤ A*t.val + q.2.val at hc
    have hr := meet_large (s := s) (q := q) h.protect t.property ht (by
      change radius (q.1-x)-q.2.val ≤ A*t.val
      linarith only [hc])
    refine hg.hit (y := center q.1) (z := center x) q.2.property le_rfl ?_ ?_ ?_
    · change 0+4*q.2.val ≤ A*t.val
      change 8*q.2.val ≤ t.val at hr
      linarith only [hr,mul_le_mul_of_nonneg_right h.protect t.property.le,t.property.le]
    · exact add_nonneg dist_nonneg q.2.property.le
    rw [dist_center]
    change radius (q.1-x)-q.2.val ≤ A*t.val
    linarith only [hc]
  exact False.elim (Nat.succ_ne_zero n hp)

theorem point_count (h : Ratio A B) (hg : Covers S) (hl : Legal A B w.2)
    (hp : ∀ j, (w.2 j).marks = 0) (ht : ∀ j, thick A q (w.2 j))
    (hc : ∀ j, radius (q.1-(w.2 j).center) ≤ A*(w.2 j).first + q.2.val) :
    w.1 ≤ S.card := by
  choose v hv hvm using fun j => point_hit h hg (hp j) (ht j) (hc j)
  have hi : Function.Injective (fun j => (⟨v j,hv j⟩ : ↥S)) := by
    intro i j he
    have hv' : v i = v j := congrArg Subtype.val he
    by_contra hij
    exact holds_separate (hl hij) (hvm i) (hv'.symm ▸ hvm j)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
