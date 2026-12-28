module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Nested annuli can be followed down to each actual marker, with a
separate stopping depth for each ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Finset

variable {I : Type*} [DecidableEq I] {L m : I → ℕ}
    {Q : Finset I → (I → ℕ) → ℝ} {A C ρ : ℝ}

/-- Keep all mismatch factors acquired so far and add one at slot i. -/
def advance (m : I → ℕ) (i : I) (j : I) := m j + if i = j then 1 else 0

@[simp] theorem advance_self (m : I → ℕ) (i : I) : advance m i i = m i + 1 := by
  simp [advance]

theorem advance_other {i j : I} (h : i ≠ j) (m : I → ℕ) : advance m i j = m j := by
  simp [advance, h]

theorem advance_le (hm : m ≤ L) {i : I} (hi : m i < L i) : advance m i ≤ L := by
  intro j
  by_cases he : i = j
  · subst j
    rw [advance_self]
    exact hi
  rw [advance_other he]
  exact hm j

variable [Fintype I]

theorem sum_advance (m : I → ℕ) (i : I) : ∑ j, advance m i j = (∑ j, m j) + 1 := by
  simp [advance, sum_add_distrib]

/-- For an active set S, Q S m still contains all mismatch factors from
the first m i annuli at every slot, including slots no longer active. -/
structure Iteration (L : I → ℕ) (Q : Finset I → (I → ℕ) → ℝ) (A C ρ : ℝ) : Prop where
  cost : 0 ≤ A
  stop_bound : 0 ≤ C
  rate : 0 ≤ ρ
  small : A * ρ < 1
  joint : ∀ m ≤ L, Q ∅ m ≤ ρ ^ (∑ j, m j)
  stop : ∀ S i, i ∉ S → ∀ m ≤ L, m i = L i → Q (insert i S) m ≤ C * Q S m
  step : ∀ S i, i ∉ S → ∀ m ≤ L, m i < L i →
    Q (insert i S) m ≤ C * Q S m + A * Q (insert i S) (advance m i)

/-- The geometric series bound has one constant per slot. No moment of
an individual marker above order two enters this iteration. -/
theorem Iteration.bound (h : Iteration L Q A C ρ) (S : Finset I) :
    ∀ m ≤ L, Q S m ≤ (C / (1 - A * ρ)) ^ S.card * ρ ^ (∑ j, m j) := by
  let B := C / (1 - A * ρ)
  have hd := sub_pos.mpr h.small
  have hb : 0 ≤ B := div_nonneg h.stop_bound hd.le
  have he : C + A * B * ρ = B := by
    have hmul : B * (1 - A * ρ) = C := div_mul_cancel₀ C hd.ne'
    linarith only [hmul]
  have hcb : C ≤ B := by
    calc
      _ ≤ C + A * B * ρ := le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg h.cost hb) h.rate)
      _ = B := he
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    simpa only [card_empty, pow_zero, one_mul] using h.joint m hm
  | @insert i S hi ih =>
    have next (n : ℕ) : ∀ m ≤ L, L i ≤ m i + n →
        Q (insert i S) m ≤ B ^ (S.card+1) * ρ ^ (∑ j, m j) := by
      have terminal (m : I → ℕ) (hm : m ≤ L) (ht : m i = L i) :
          Q (insert i S) m ≤ B ^ (S.card+1) * ρ ^ (∑ j, m j) := by
        refine (h.stop S i hi m hm ht).trans ((mul_le_mul_of_nonneg_left
          (ih m hm) h.stop_bound).trans ?_)
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_right hcb
          (mul_nonneg (pow_nonneg hb _) (pow_nonneg h.rate _))
      induction n with
      | zero =>
        intro m hm hn
        exact terminal m hm (le_antisymm (hm i) (by simpa using hn))
      | succ n hn =>
        intro m hm hl
        rcases (hm i).eq_or_lt with hi' | hi'
        · exact terminal m hm hi'
        have hnext := hn (advance m i) (advance_le hm hi') (by rw [advance_self]; omega)
        rw [sum_advance] at hnext
        refine (h.step S i hi m hm hi').trans ((add_le_add
          (mul_le_mul_of_nonneg_left (ih m hm) h.stop_bound)
          (mul_le_mul_of_nonneg_left hnext h.cost)).trans_eq ?_)
        change C * (B ^ S.card * _) + _ = _
        rw [pow_succ' B, pow_succ ρ]
        linear_combination (B ^ S.card * ρ ^ (∑ j, m j)) * he
    intro m hm
    rw [card_insert_of_notMem hi]
    exact next (L i) m hm (Nat.le_add_left _ _)

theorem Iteration.initial (h : Iteration L Q A C ρ) (S : Finset I) :
    Q S 0 ≤ (C / (1 - A * ρ)) ^ S.card := by
  have he := h.bound S 0 (fun _ => Nat.zero_le _)
  simpa only [Pi.zero_apply, sum_const_zero, pow_zero, mul_one] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
