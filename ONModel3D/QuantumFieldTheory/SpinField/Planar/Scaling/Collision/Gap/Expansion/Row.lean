module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition
import Mathlib.Logic.Equiv.Bool

/-! First sum the two negative labels at fixed positive assignments.
Exchanging the copies complements both assignments and leaves their
relative sign unchanged. This reduces the mark to a single orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion

open Replica.Free (Legs swap)
open Collision.Ring (Stack scaled_swap)

def row (F : Legs → Legs → ℝ) (p q v y : Site) (a b : Bool) :=
  ∑ c : Bool, ∑ d : Bool, F [(a,p),(b,q)] [(c,v),(d,y)]

def pin (F : Legs → Legs → ℝ) (w : Site) (P N : Legs) :=
  F ((false,w) :: P) ((true,w) :: N)

variable (F : Legs → Legs → ℝ) (p q v y : Site)

theorem terms_eq :
    terms F p q v y = row F p q v y true false + row F p q v y false true -
      row F p q v y true true - row F p q v y false false := by
  unfold terms
  simp only [← Finset.mul_sum]
  change (∑ a : Bool, ∑ b : Bool, sign a b * row F p q v y a b) = _
  simp only [Fintype.sum_bool, sign, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  ring

theorem row_swap (a b : Bool) :
    row (fun P N => F (swap P) (swap N)) p q v y a b = row F p q v y (!a) (!b) := by
  unfold row
  refine Fintype.sum_equiv Equiv.boolNot _ _ fun c => ?_
  exact Fintype.sum_equiv Equiv.boolNot _ _ fun d => rfl

theorem terms_swap :
    terms (fun P N => F (swap P) (swap N)) p q v y = terms F p q v y := by
  rw [terms_eq, terms_eq]
  simp only [row_swap, Bool.not_true, Bool.not_false]
  ring

private theorem terms_add (G : Legs → Legs → ℝ) :
    terms (fun P N => F P N + G P N) p q v y = terms F p q v y + terms G p q v y := by
  simp only [terms, mul_add, Finset.sum_add_distrib]

theorem terms_read (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) :
    terms (S.read ν z n) p q v y = 2 *
      (row (S.read ν z n) p q v y true false - row (S.read ν z n) p q v y true true) := by
  have hs (a b : Bool) :
      row (S.read ν z n) p q v y a b = row (S.read ν z n) p q v y (!a) (!b) := by
    have h := row_swap (S.read ν z n) p q v y a b
    simp only [Stack.read, scaled_swap] at h
    exact h
  rw [terms_eq, hs false true, hs false false, Bool.not_false, Bool.not_true]
  ring

theorem terms_marked (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (w : Site) :
    terms (fun P N => S.mark ν z n P N w) p q v y = 2 * terms (pin (S.read ν z n) w) p q v y := by
  have he : (fun P N => S.mark ν z n P N w) =
      (fun P N => pin (S.read ν z n) w (swap P) (swap N) + pin (S.read ν z n) w P N) := by
    funext P N
    rw [Stack.mark, Ring.marked, Fintype.sum_bool]
    rw [← scaled_swap ν z n (S.field z n) Finset.univ ((true,w) :: P) _]
    rfl
  rw [he, terms_add, terms_swap, two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion
end
