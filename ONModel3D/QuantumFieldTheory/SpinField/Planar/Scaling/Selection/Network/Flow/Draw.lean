module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A family of items as the data of a marked diagram. The legal families give
valid data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Diagram (Node Shape Data Drawing Valid region gap lower upper)
open Mobius (radius_comm radius_triangle radius_sub_le)

namespace Item

/-- The data of a point. -/
def pin : Item → Point 2 × Spacing × Fin 2 := Sum.elim id fun x => (x.1,x.2.1,0)

/-- The data of a chain. -/
def seat : Item → Point 2 × Spacing := Sum.elim (fun x => (x.1,x.2.1)) fun x => (x.1,x.2.1)

theorem measurable_pin : Measurable pin := measurable_id.sumElim (by fun_prop)

theorem measurable_seat : Measurable seat := Measurable.sumElim (by fun_prop) (by fun_prop)

theorem last_eq (B : ℝ) (x : Item) : x.last B = x.first * B^(x.marks - 1) := by
  cases x with
  | inl x => exact (mul_one _).symm
  | inr x => rfl

/-- The part of space which an item occupies. -/
def shell (A B : ℝ) (y : Item) : Set (Point 2) :=
  {z | y.hole A ≤ radius (z - y.center) ∧ radius (z - y.center) ≤ A * y.last B}

theorem shell_disjoint {A B : ℝ} {x y : Item} (h : Free A B x y) :
    Disjoint (x.shell A B) (y.shell A B) := by
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  have h₁ := radius_sub_le x.center z y.center
  have h₂ := radius_sub_le y.center z x.center
  have h₃ := radius_sub_le z x.center y.center
  have h₄ := radius_sub_le z y.center x.center
  have h₅ := radius_comm x.center z
  have h₆ := radius_comm y.center z
  have hx₁ := hx.1
  have hx₂ := hx.2
  have hy₁ := hy.1
  have hy₂ := hy.2
  rcases h with h | h | h
  · unfold Apart at h
    linarith only [h,h₁,h₅,hx₂,hy₂]
  · unfold Within at h
    linarith only [h,h₃,hx₂,hy₁]
  · unfold Within at h
    linarith only [h,h₄,hy₂,hx₁]

end Item

variable {n : ℕ}

/-- The points of a family. The entry of a chain is its number of spheres. -/
def single (P : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter fun i => P i = 0

/-- The chains of a family. -/
def chained (P : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter fun i => P i ≠ 0

def pick (s : Finset (Fin n)) : Fin s.card ↪o Fin n := s.orderEmbOfFin rfl

theorem pick_mem (s : Finset (Fin n)) (i : Fin s.card) : pick s i ∈ s := s.orderEmbOfFin_mem rfl i

theorem pick_single (P : Fin n → ℕ) (i : Fin (single P).card) : P (pick (single P) i) = 0 :=
  (Finset.mem_filter.mp (pick_mem _ i)).2

theorem pick_chained (P : Fin n → ℕ) (i : Fin (chained P).card) : P (pick (chained P) i) ≠ 0 :=
  (Finset.mem_filter.mp (pick_mem _ i)).2

/-- The shape of a family. -/
def form (P : Fin n → ℕ) : Shape :=
  ((single P).card,⟨(chained P).card,fun i => P (pick (chained P) i) - 1⟩)

/-- The data of a family. -/
def draw (P : Fin n → ℕ) (x : Fin n → Item) : Data (form P) :=
  (fun i => (x (pick (single P) i)).pin,fun i => (x (pick (chained P) i)).seat)

/-- The item of a node. -/
def owner (P : Fin n → ℕ) : Node (form P) → Fin n
  | .inl i => pick (single P) i
  | .inr m => pick (chained P) m.1

/-- The place of a node in its item. -/
def rank (P : Fin n → ℕ) : Node (form P) → ℕ
  | .inl _ => 0
  | .inr m => m.2.val

variable {P : Fin n → ℕ} {x : Fin n → Item} {A B : ℝ}

theorem owner_injective {i j : Node (form P)} (h : owner P i = owner P j) (hr : rank P i = rank P j) :
    i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl ((pick _).injective h)
    | inr j => exact absurd ((congrArg P h).symm.trans (pick_single P i)) (pick_chained P j.1)
  | inr i =>
    cases j with
    | inl j => exact absurd ((congrArg P h).trans (pick_single P j)) (pick_chained P i.1)
    | inr j =>
      obtain ⟨i,k⟩ := i
      obtain ⟨j,l⟩ := j
      obtain rfl : i = j := (pick _).injective h
      obtain rfl : k = l := Fin.ext hr
      rfl

theorem rank_le (i : Node (form P)) : rank P i ≤ P (owner P i) - 1 := by
  cases i with
  | inl i => exact Nat.zero_le _
  | inr i => exact Nat.le_of_lt_succ i.2.isLt

theorem center_draw (i : Node (form P)) :
    Diagram.center (draw P x) i = (x (owner P i)).center := by
  cases i with
  | inl i => change (x (pick (single P) i)).pin.1 = (x (pick (single P) i)).center
             cases x (pick (single P) i) <;> rfl
  | inr i => change (x (pick (chained P) i.1)).seat.1 = (x (pick (chained P) i.1)).center
             cases x (pick (chained P) i.1) <;> rfl

theorem size_draw (i : Node (form P)) :
    Diagram.size B (draw P x) i = (x (owner P i)).first * B^rank P i := by
  cases i with
  | inl i => change (x (pick (single P) i)).pin.2.1.val = (x (pick (single P) i)).first * B^0
             rw [pow_zero,mul_one]
             cases x (pick (single P) i) <;> rfl
  | inr i => change (x (pick (chained P) i.1)).seat.2.val * B^i.2.val = _
             refine congrArg (fun t => t * B^i.2.val) ?_
             change _ = (x (pick (chained P) i.1)).first
             cases x (pick (chained P) i.1) <;> rfl

theorem size_le (hB : 1 ≤ B) (hP : ∀ i, (x i).marks = P i) (i : Node (form P)) :
    Diagram.size B (draw P x) i ≤ (x (owner P i)).last B := by
  rw [size_draw,Item.last_eq,hP]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (rank_le i)) (Item.first_pos _).le

theorem hole_lower (hA : 0 < A) (hB : 1 ≤ B) (hP : ∀ i, (x i).marks = P i) (i : Node (form P)) :
    (x (owner P i)).hole A ≤ lower A B (draw P x) i := by
  cases i with
  | inl i =>
    have h : (x (pick (single P) i)).marks = 0 := (hP _).trans (pick_single P i)
    change (x (pick (single P) i)).hole A ≤ 0
    cases hx : x (pick (single P) i) with
    | inl y => exact le_rfl
    | inr y => rw [hx] at h; exact absurd h (Nat.succ_ne_zero _)
  | inr i =>
    change _ ≤ Diagram.size B (draw P x) (.inr i) / A
    rw [size_draw]
    have h₁ := (x (owner P (.inr i))).first_pos
    have h₂ : (x (owner P (.inr i))).hole A ≤ (x (owner P (.inr i))).first / A := by
      cases x (owner P (.inr i)) with
      | inl y => exact (div_pos (Item.first_pos (.inl y)) hA).le
      | inr y => exact le_rfl
    exact h₂.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right h₁.le (one_le_pow₀ hB)) hA.le)

theorem region_shell (hA : 0 < A) (hB : 1 ≤ B) (hP : ∀ i, (x i).marks = P i) (i : Node (form P)) :
    region A B (draw P x) i ⊆ (x (owner P i)).shell A B := fun z hz => by
  have h₁ := hz.1
  have h₂ := hz.2
  rw [center_draw] at h₁ h₂
  exact ⟨(hole_lower hA hB hP i).trans h₁,h₂.trans (mul_le_mul_of_nonneg_left (size_le hB hP i) hA.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
