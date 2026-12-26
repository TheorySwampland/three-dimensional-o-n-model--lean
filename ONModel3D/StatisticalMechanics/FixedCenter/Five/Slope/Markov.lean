module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.Linarith

/-! An interval version of Markov's polynomial derivative bound. The endpoint
extremal property of the Chebyshev polynomial suffices by working on a
half-interval whose endpoint is the point of evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Polynomial Set

variable {n : ℕ} {P : ℝ[X]} {B : ℝ}

theorem derivative_one_unit (hn : P.natDegree ≤ n)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    |P.derivative.eval 1| ≤ (n : ℝ) ^ 2 := by
  have hb (Q : ℝ[X]) (hd : Q.natDegree ≤ n) (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) :
      Q.derivative.eval 1 ≤ (n : ℝ) ^ 2 := by
    have ht := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 1) (x := 1) le_rfl (degree_le_of_natDegree_le hd) hb
    simpa only [Function.iterate_one, Chebyshev.derivative_T_eval_one, Int.cast_natCast] using ht
  refine abs_le.mpr ⟨?_, hb P hn h⟩
  have hh := hb (-P) (by simpa using hn) (by simpa using h)
  simpa [neg_le] using hh

theorem derivative_one (hn : P.natDegree ≤ n) (hB : 0 < B)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ B) :
    |P.derivative.eval 1| ≤ B * (n : ℝ) ^ 2 := by
  have hs : ∀ x ∈ Icc (-1 : ℝ) 1, |(C B⁻¹ * P).eval x| ≤ 1 := by
    intro x hx
    rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hB, inv_mul_le_iff₀ hB, mul_one]
    exact h x hx
  have hi := derivative_one_unit ((natDegree_C_mul_le _ _).trans hn) hs
  rwa [derivative_C_mul, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hB, inv_mul_le_iff₀ hB] at hi

theorem degree_affine (P : ℝ[X]) (a b : ℝ) :
    (P.comp (C a * X + C b)).natDegree ≤ P.natDegree := by
  have ha : (C a * X + C b).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ ha).trans_eq (mul_one _))

theorem markov (hn : P.natDegree ≤ n) (hB : 0 < B)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |P.eval x| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |P.derivative.eval x| ≤ 4 * (n : ℝ) ^ 2 * B := by
  obtain ⟨a,ha,hx'⟩ : ∃ a : ℝ, 4 * |a| = 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a * t + (x-a) ∈ Icc (0 : ℝ) 1 := by
    rcases le_total x (1/2) with h1 | h1
    · refine ⟨-(1/4), by norm_num, fun t ht => ?_⟩
      constructor <;> linarith [hx.1, ht.1, ht.2]
    · refine ⟨1/4, by norm_num, fun t ht => ?_⟩
      constructor <;> linarith [hx.2, ht.1, ht.2]
  have hq : ∀ t ∈ Icc (-1 : ℝ) 1, |(P.comp (C a * X + C (x-a))).eval t| ≤ B := by
    intro t ht
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
    exact h _ (hx' t ht)
  have hi := derivative_one ((degree_affine P _ _).trans hn) hB hq
  rw [derivative_comp, derivative_add, derivative_C_mul, derivative_X, derivative_C,
    mul_one, add_zero, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    eval_C, mul_one, add_sub_cancel, abs_mul] at hi
  linarith only [hi, congrArg (· * |P.derivative.eval x|) ha]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
