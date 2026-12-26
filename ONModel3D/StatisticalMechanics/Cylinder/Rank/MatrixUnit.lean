module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Result
import Mathlib.Tactic

/-! Action of the elementary matrices by insertion in each tensor slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

/-- Sum of the actions of a single matrix unit over all tensor slots. -/
def E (i j : Fin N) (x : Tensor N (Fin n)) : Tensor N (Fin n) :=
  fun p => ∑ a, if p a = i then x (Function.update p a j) else 0

theorem E_sub (i j : Fin N) (x y : Tensor N (Fin n)) :
    E i j (x - y) = E i j x - E i j y := by
  funext p
  simp only [E, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by split <;> simp

theorem diagonal_sum (x : Tensor N (Fin n)) (p : Fin n → Fin N) :
    ∑ i, E i i x p = (n : ℂ) * x p := by
  unfold E
  rw [sum_comm]
  simp [Function.update_eq_self]

theorem E_E (i j k l : Fin N) (x : Tensor N (Fin n)) (p : Fin n → Fin N) :
    E i j (E k l x) p =
      ∑ a, ∑ b, if p a = i then
        if Function.update p a j b = k then x (Function.update (Function.update p a j) b l)
        else 0
      else 0 := by
  unfold E
  refine sum_congr rfl fun a _ => ?_
  by_cases h : p a = i <;> simp [h]

theorem E_generator (hR : IsType R) {F : Carrier d →ₗ[ℂ] Tensor N (Fin n)}
    (hF : ∀ g v, F (R g v) = rotate g (F v)) (i j : Fin N) (v : Carrier d) :
    F (Casimir.D hR i j v) = E j i (F v) - E i j (F v) := by
  by_cases h : i = j
  · subst j
    simp [Casimir.D_self]
  funext p
  rw [Casimir.intertwine_deriv hR h F hF]
  simp only [E, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [Casimir.gen, Matrix.sub_apply, Matrix.single_apply, Complex.ofReal_sub,
    sub_mul, sum_sub_distrib]
  by_cases hi : i = p a <;> by_cases hj : j = p a <;>
    simp [hi, hj, eq_comm, apply_ite ((↑) : ℝ → ℂ), ite_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
