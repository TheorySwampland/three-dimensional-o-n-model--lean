module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Touch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the cost of simultaneous unit refinement by replacing one selected leg at a time. -/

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

open Finset

def edit (w : Family) (t : Spacing) (T : Finset (Fin w.1)) : Family :=
  ⟨w.1,fun i => if i ∈ T then (w.2 i).refine t else w.2 i⟩

theorem edit_count (w : Family) (t : Spacing) (T : Finset (Fin w.1)) :
    count (edit w t T).2 = count w.2 := by
  apply sum_congr rfl
  intro (i : Fin w.1) _
  simp only [edit]
  split
  · cases w.2 i <;> rfl
  rfl

def site (x : Item) (t : Spacing) : Sphere :=
  (x.center,⟨t.val*x.first,mul_pos t.property x.first_pos⟩)

theorem edit_below (B : ℝ) (q : Sphere) (h : (w.2 a).marks = 0) (t : Spacing)
    (T : Finset (Fin w.1)) :
    Below B (pad (edit w t (insert a T)) q)
      (pad (pad (edit w t T) q) (site (w.2 a) t)) := by
  refine Below.join ?_ ((Below.right _ _ _).trans (old_pad _ _ _))
  have h₀ : Below B (edit w t T) (pad (pad (edit w t T) q) (site (w.2 a) t)) :=
    (old_pad _ _ _).trans (old_pad _ _ _)
  intro (i : Fin w.1)
  by_cases hi : i = a
  · subst i
    refine ⟨tip _,?_⟩
    rw [tip_eq]
    simp only [edit,mem_insert_self,ite_true]
    generalize w.2 a = x at h ⊢
    rcases x with y|⟨z,u,m⟩
    · exact ⟨rfl,le_rfl,le_rfl⟩
    exact False.elim (Nat.succ_ne_zero m h)
  obtain ⟨j,hj⟩ := h₀ i
  exact ⟨j,by simpa only [edit,mem_insert,hi,false_or] using hj⟩

theorem attach_point (hB : 1 ≤ B) (ht : t.val ≤ 1)
    (v : Family) (i : Fin v.1) (x : Item) (he : v.2 i = x) :
    Bill.Loss 1 0 (fee B 1 1 t.val⁻¹) (bill B (pad v (site x t))) (bill B v) := by
  have hp := x.first_pos
  have hu := mul_le_of_le_one_left hp.le ht
  have hv : x.first ≤ breadth B v.2 := by rw [← he]; exact ((v.2 i).first_le hB).trans (last_le_breadth B v.2 i)
  refine grow_local (v := seed (site x t)) (d := x.first) (r := t.val*x.first) hB i ?_
    (by rw [he]) (mul_pos t.property hp) (fun _ => le_rfl)
    (fun _ => hu) hu (hv.trans_eq (one_mul _).symm) le_rfl ?_ (count_seed _)
  · intro j
    rw [he]
    exact (radial_zero x.center).le.trans hp.le
  have ht₀ : 0 < t.val := t.property
  exact le_of_eq (by field_simp)

theorem edit_step (hB : 1 ≤ B) (ht : t.val ≤ 1)
    (q : Sphere) (T : Finset (Fin w.1)) (ha : a ∉ T) (h : (w.2 a).marks = 0) :
    Bill.Loss 0 0 (1 + fee B 1 1 t.val⁻¹) (bill B (pad (edit w t (insert a T)) q))
      (bill B (pad (edit w t T) q)) := by
  have he : (pad (edit w t T) q).2 (Fin.castAdd 1 a) = w.2 a := by
    simp only [edit,pad,join,Fin.append_left,ite_eq_right ha]
  have hh := attach_point hB ht _ _ _ he
  have hb := edit_below B q h t T
  have hc := hb.loss (k := 1) (by simp only [pad_size,edit]; omega) le_rfl
    (by rw [count_pad,count_pad,count_pad,edit_count,edit_count])
    (by rw [count_pad,count_pad,count_pad,edit_count,edit_count]; exact Nat.le_succ _)
  rw [Nat.cast_one] at hc
  refine ⟨le_rfl,le_rfl,?_,(hc.trans hh).size⟩
  change count (pad (edit w t T) q).2 + 0 ≤ count (pad (edit w t (insert a T)) q).2 + 0
  rw [count_pad,count_pad,edit_count,edit_count]

theorem edit_loss (hB : 1 ≤ B) (ht : t.val ≤ 1) (q : Sphere) (T : Finset (Fin w.1))
    (h : ∀ i ∈ T, (w.2 i).marks = 0) :
    Bill.Loss 0 0 (T.card * (1 + fee B 1 1 t.val⁻¹)) (bill B (pad (edit w t T) q))
      (bill B (pad w q)) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : edit w t ∅ = w := by cases w; simp [edit]
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact Bill.Loss.refl _
  | @insert a T ha ih =>
    have h₁ := edit_step hB ht q T ha (h a (mem_insert_self _ _))
    have h₂ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact h₁.trans h₂

theorem edit_all (A : ℝ) (q : Sphere) (w : Family) (t : Spacing) :
    each (Flow.yield A t) q w = edit w t (selected (Touches A) q w) := by
  apply congrArg (Sigma.mk w.1)
  funext i
  simp only [Flow.yield,selected,mem_filter,mem_univ,true_and]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
