module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.MatrixUnit
import Mathlib.Tactic

/-! Expansion of two matrix units. Traces and slot interchanges are the two possible contractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

theorem sum_outer {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ i, ∑ a, ∑ b, f i a b = ∑ a, ∑ b, ∑ i, f i a b := by
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

theorem sum_pairs {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simp only [sum_outer (f _)]
  exact sum_outer (fun i a b => ∑ j, f i j a b)

theorem contract_slot {x : Tensor N (Fin n)} (hx : Degree.Traceless x)
    (p : Fin n → Fin N) (a b : Fin n) :
    (∑ i, ∑ j, if p a = i then
        if Function.update p a j b = i then x (Function.update (Function.update p a j) b j)
        else 0
      else 0) = if a = b then x p else 0 := by
  rw [sum_eq_single_of_mem (p a) (mem_univ _)]
  · simp only [ite_true]
    by_cases h : a = b
    · subst b
      simp
    simp only [ite_eq_right h, Function.update_of_ne (Ne.symm h)]
    by_cases hp : p b = p a
    · simp only [ite_eq_left hp]
      exact hx a b h p
    simp [hp]
  intro i _ hi
  simp [hi.symm]

theorem contract_sum {x : Tensor N (Fin n)} (hx : Degree.Traceless x)
    (p : Fin n → Fin N) : ∑ i, ∑ j, E i j (E i j x) p = (n : ℂ) * x p := by
  simp only [E_E]
  rw [sum_pairs]
  simp only [contract_slot hx]
  simp

/-- The repeated slot contributes the dimension, while distinct slots give a transposition. -/
def exchange (x : Tensor N (Fin n)) (p : Fin n → Fin N) (a b : Fin n) : ℂ :=
  if a = b then (N.val:ℂ) * x p else x (Function.update (Function.update p a (p b)) b (p a))

theorem exchange_slot (x : Tensor N (Fin n)) (p : Fin n → Fin N) (a b : Fin n) :
    (∑ i, ∑ j, if p a = i then
        if Function.update p a j b = j then x (Function.update (Function.update p a j) b i)
        else 0
      else 0) = exchange x p a b := by
  rw [sum_eq_single_of_mem (p a) (mem_univ _)]
  · by_cases h : a = b
    · subst b
      simp [exchange]
    simp [exchange, h, Function.update_of_ne (Ne.symm h)]
  intro i _ hi
  simp [hi.symm]

theorem exchange_sum (x : Tensor N (Fin n)) (p : Fin n → Fin N) :
    ∑ i, ∑ j, E i j (E j i x) p = ∑ a, ∑ b, exchange x p a b := by
  simp only [E_E]
  rw [sum_pairs]
  simp only [exchange_slot]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
