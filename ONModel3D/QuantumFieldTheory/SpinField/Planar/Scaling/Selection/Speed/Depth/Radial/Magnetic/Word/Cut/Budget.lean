module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Program
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! Count the free legs, the legs of every completed word, and one unit
per completed factor. The signed total variation multiplies independently
of these lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset
open scoped Classical

variable {α β ι : Type} [Fintype ι] {P Q : Program α β} {m n : ℕ} {C D : ℝ}

def length : Slot α β → ℕ
  | .inl s => s.card + 1
  | .inr _ => 1

namespace Program

def size (P : Program α β) (i : P.I) :=
  (P.free i).card + ((P.done i).map length).sum

def variation (P : Program α β) := ∑ i, |P.weight i|

theorem variation_nonneg (P : Program α β) : 0 ≤ P.variation :=
  sum_nonneg fun _ _ => abs_nonneg _

structure Budget (P : Program α β) (n : ℕ) (C : ℝ) : Prop where
  count : ∀ i, P.size i ≤ n
  signed : P.variation ≤ C

namespace Budget

theorem mono (h : P.Budget n C) (hn : n ≤ m) (hC : C ≤ D) : P.Budget m D :=
  ⟨fun i => (h.count i).trans hn,h.signed.trans hC⟩

theorem word (w : Multiset α) : (Program.word (β := β) w).Budget w.card 1 := by
  constructor
  · intro i
    simp +instances [size,Program.word]
  simp +instances [variation,Program.word]

theorem gate (b : β) : (Program.gate (α := α) b).Budget 1 1 := by
  constructor
  · intro i
    simp +instances [size,Program.gate,length]
  simp +instances [variation,Program.gate]

theorem close (h : P.Budget n C) : P.close.Budget (n+1) C := by
  refine ⟨fun i => ?_,h.signed⟩
  have hi := h.count i
  simp +instances only [size,Program.close,Multiset.card_zero,Multiset.map_cons,Multiset.sum_cons,
    length] at hi ⊢
  omega

theorem sub (h : P.Budget n C) (g : Q.Budget m D) : (P.sub Q).Budget (max n m) (C+D) := by
  constructor
  · intro i
    cases i with
    | inl i => exact (h.count i).trans (le_max_left _ _)
    | inr i => exact (g.count i).trans (le_max_right _ _)
  simp +instances only [variation,Program.sub,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,abs_neg]
  exact add_le_add h.signed g.signed

theorem mul (h : P.Budget n C) (g : Q.Budget m D) : (P.mul Q).Budget (n+m) (C*D) := by
  constructor
  · intro i
    have hh := add_le_add (h.count i.1) (g.count i.2)
    simp +instances only [size,Program.mul,Multiset.card_add,Multiset.map_add,Multiset.sum_add] at hh ⊢
    omega
  have he : (P.mul Q).variation = P.variation * Q.variation := by
    simp +instances only [variation,Program.mul,Fintype.sum_prod_type,abs_mul]
    rw [sum_mul]
    simp only [mul_sum]
  exact he.trans_le (mul_le_mul h.signed g.signed Q.variation_nonneg (P.variation_nonneg.trans h.signed))

theorem combine {U : ι → Program α β} (h : ∀ i, (U i).Budget n C) (w : ι → ℝ) :
    (Program.combine w U).Budget n ((∑ i, |w i|)*C) := by
  refine ⟨fun i => (h i.1).count i.2,?_⟩
  simp +instances only [variation,Program.combine,Fintype.sum_sigma,abs_mul,← mul_sum]
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).signed (abs_nonneg _)

theorem join {U : ι → Program α β} {d : ι → ℕ} {V : ι → ℝ}
    (h : ∀ i, (U i).Budget (d i) (V i)) :
    (Program.join U).Budget (∑ i, d i) (∏ i, V i) := by
  constructor
  · intro x
    simp +instances only [size,Program.join,Multiset.card_sum,map_sum_multiset,Multiset.sum_sum,
      ← sum_add_distrib]
    exact sum_le_sum fun i _ => (h i).count (x i)
  have he : (Program.join U).variation = ∏ i, (U i).variation := by
    simp +instances only [variation,Program.join,Fintype.prod_sum,abs_prod]
  exact he.trans_le (prod_le_prod₀ (fun i _ => (U i).variation_nonneg) fun i _ => (h i).signed)

end Budget
end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
