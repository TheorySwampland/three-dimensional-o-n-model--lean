module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Equation
import Mathlib.Tactic

/-! Coefficient pairing on tensor powers and adjointness of the matrix units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

def pairing (x y : Tensor N (Fin n)) : ℂ := ∑ p, conj (x p) * y p

def size (x : Tensor N (Fin n)) : ℝ := ∑ p, ‖x p‖ ^ 2

theorem pairing_self (x : Tensor N (Fin n)) : pairing x x = (size x : ℂ) := by
  simp only [pairing, size, Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']

theorem size_nonneg (x : Tensor N (Fin n)) : 0 ≤ size x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem size_pos {x : Tensor N (Fin n)} (hx : x ≠ 0) : 0 < size x := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨p, mem_univ _, pow_pos (norm_pos_iff.mpr hp) _⟩

theorem adjoint_slot (x y : Tensor N (Fin n)) (i j : Fin N) (a : Fin n) :
    (∑ p, if p a = i then conj (x p) * y (Function.update p a j) else 0) =
      ∑ p, if p a = j then conj (x (Function.update p a i)) * y p else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun p _ => Function.update p a j) (fun p _ => Function.update p a i)
    (fun _ _ => by simp) (fun _ _ => by simp) ?_ ?_ ?_
  · intro p hp
    simp [← (mem_filter.mp hp).2]
  · intro p hp
    simp [← (mem_filter.mp hp).2]
  intro p hp
  simp [← (mem_filter.mp hp).2]

theorem adjoint (x y : Tensor N (Fin n)) (i j : Fin N) :
    pairing x (E i j y) = pairing (E j i x) y := by
  simp only [pairing, E, mul_sum, map_sum, sum_mul, mul_ite, mul_zero,
    apply_ite (conj : ℂ → ℂ), map_zero, ite_mul, zero_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n → Fin N)))]
  exact sum_congr rfl fun a _ => adjoint_slot x y i j a

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
