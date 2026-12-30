module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Protected
import Mathlib.Tactic.Ring

/-! Juxtapose a finite list of mutually legal families. The cost
of the empty family appears once, independently of the list length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement

open MeasureTheory Network Network.Flow
open Network.Flow.Slot (price size shrinkBy ValidLocal Local)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)

variable {κ : Type} {F : Frame κ} {u v η : ℝ}
    {n : ℕ}

def empty : Family := ⟨0,Fin.elim0⟩

theorem valid_empty (F : Frame κ) (u : ℝ) : ValidLocal F u empty :=
  ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem price_empty (F : Frame κ) (η : ℝ) : price F η empty = Real.exp η := by
  have h : count empty.2 = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
  rw [price,size,h,show F.cost ^ empty.1 = 1 from pow_zero _,
    show (empty.1:ℝ) = 0 from Nat.cast_zero]
  simp [empty,gaps,Volume.omega_empty]

def stack : ∀ {n : ℕ}, (Fin n → Family) → Family
  | 0, _ => empty
  | n+1, w => join (w 0) (stack (n := n) (fun j => w j.succ))

theorem measurable_stack (n : ℕ) : Measurable (stack (n := n)) := by
  induction n with
  | zero => exact (measurable_const (a := empty))
  | succ n ih =>
    have hm : Measurable (fun w : Fin (n+1) → Family => fun j : Fin n => w j.succ) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    exact measurable_join.comp ((measurable_pi_apply 0).prodMk (ih.comp hm))

theorem free_stack {A B : ℝ} {w : Fin n → Family} {z : Family}
    (h : ∀ i, FreePair A B (w i) z) : FreePair A B (stack w) z := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih => exact (h 0).left (ih (w := fun i => w i.succ) (fun i => h i.succ))

theorem valid_stack {w : Fin n → Family} (hw : ∀ i, ValidLocal F u (w i))
    (h : Pairwise fun i j => FreePair F.protect F.ratio.val (w i) (w j)) :
    ValidLocal F u (stack w) := by
  induction n with
  | zero => exact valid_empty F u
  | succ n ih =>
    rw [stack]
    refine local_join (hw 0) (ih (w := fun i => w i.succ) (fun i => hw i.succ)
      (fun {_ _} hij => h ((Fin.succ_injective _).ne hij))) ?_
    exact (free_stack (w := fun i : Fin n => w i.succ) (fun i => h i.succ_ne_zero)).swap

theorem price_stack (F : Frame κ) (hη : 0 ≤ η) (w : Fin n → Family) :
    price F η (stack w) ≤ Real.exp η * ∏ i, price F η (w i) := by
  induction n with
  | zero => simp [stack,price_empty]
  | succ n ih =>
    rw [stack,Fin.prod_univ_succ]
    refine (Flow.Slot.price_join F hη _ _).trans ?_
    rw [mul_left_comm (Real.exp η)]
    exact mul_le_mul_of_nonneg_left (ih _) (Flow.Slot.price_pos _ _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement
end
