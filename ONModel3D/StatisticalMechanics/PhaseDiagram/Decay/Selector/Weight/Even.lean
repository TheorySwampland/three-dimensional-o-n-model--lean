module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Closure
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A real polynomial in `t` close to `cos (ξ √t)` on the half line and of prescribed large size
at a negative point, for lemma five of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight

open Finset Complex Polynomial

variable {c : ℝ}

/-- The even part of a polynomial as a polynomial in the square. -/
theorem eval_contract (p : ℂ[X]) (z : ℂ) :
    (p.contract 2).eval (z ^ 2) = (p.eval z + p.eval (-z)) / 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [contract_add two_ne_zero, eval_add, hp, hq, eval_add, eval_add]; ring
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h : (monomial (2 * m) a).contract 2 = monomial m a := by
        ext k
        rw [coeff_contract two_ne_zero, coeff_monomial, coeff_monomial, Finsupp.single_apply,
          Finsupp.single_apply]
        have : 2 * m = k * 2 ↔ m = k := by omega
        simp only [this]
      rw [h, eval_monomial, eval_monomial, eval_monomial, (even_two_mul m).neg_pow, ← pow_mul]
      ring
    · have h : (monomial (2 * m + 1) a).contract 2 = 0 := by
        ext k
        rw [coeff_contract two_ne_zero, coeff_monomial, coeff_zero, Finsupp.single_apply]
        rw [ite_eq_right (by omega : ¬2 * m + 1 = k * 2)]
      rw [h, eval_zero, eval_monomial, eval_monomial, (odd_two_mul_add_one m).neg_pow]
      ring

/-- The real parts of the coefficients. -/
def realPart (p : ℂ[X]) : ℝ[X] := ∑ n ∈ p.support, monomial n (p.coeff n).re

theorem eval_realPart (p : ℂ[X]) (t : ℝ) : (realPart p).eval t = (p.eval (t : ℂ)).re := by
  rw [realPart, eval_finsetSum, eval_eq_sum, sum, re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_monomial, ← ofReal_pow, re_mul_ofReal]

/-- A polynomial close to the wave on the half line and to the hyperbolic cosine at `-κ`. -/
theorem exists_cos (hc : 0 < c) (ξ : ℝ) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ (q : ℝ[X]) (J : ℕ), (∀ t : ℝ, 0 ≤ t → |q.eval t - Real.cos (ξ * √t)| ≤ ε * series c J √t) ∧
      |q.eval (-κ) - Real.cosh (ξ * √κ)| ≤ ε := by
  obtain ⟨p, J, h1, h2⟩ := close_wave (E := {(√κ : ℂ) * I, -((√κ : ℂ) * I)}) hc ξ 0 ε hε
  refine ⟨realPart (p.contract 2), J, fun t ht => ?_, ?_⟩
  · have h3 := h1 √t
    have h4 := h1 (-√t)
    have h5 : series c J (-√t) = series c J √t := by
      rw [series, series]
      exact sum_congr rfl fun p _ => by rw [mul_neg, (even_two_mul p).neg_pow]
    rw [h5] at h4
    have h6 : (t : ℂ) = (√t : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt ht]
    have h7 : (Real.cos (ξ * √t) : ℂ) = (wave ξ 0 √t + wave ξ 0 ((-√t : ℝ) : ℂ)) / 2 := by
      rw [ofReal_cos, Complex.cos, wave, wave]
      push_cast
      ring_nf
    have h8 : (p.contract 2).eval (t : ℂ) - Real.cos (ξ * √t) =
        -((wave ξ 0 √t - p.eval (√t : ℂ)) + (wave ξ 0 ((-√t : ℝ) : ℂ) - p.eval ((-√t : ℝ) : ℂ))) / 2 := by
      rw [h6, eval_contract, h7]
      push_cast
      ring
    rw [eval_realPart]
    have h9 : ((p.contract 2).eval (t : ℂ)).re - Real.cos (ξ * √t) =
        ((p.contract 2).eval (t : ℂ) - Real.cos (ξ * √t)).re := by rw [sub_re, ofReal_re]
    rw [h9]
    refine (abs_re_le_norm _).trans ?_
    rw [h8, norm_div, norm_neg, norm_ofNat]
    have h10 := norm_add_le (wave ξ 0 √t - p.eval (√t : ℂ))
      (wave ξ 0 ((-√t : ℝ) : ℂ) - p.eval ((-√t : ℝ) : ℂ))
    linarith
  · have h3 := h2 ((√κ : ℂ) * I) (by simp)
    have h4 := h2 (-((√κ : ℂ) * I)) (by simp)
    have h6 : ((-κ : ℝ) : ℂ) = ((√κ : ℂ) * I) ^ 2 := by
      rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hκ]
      push_cast
      ring
    have h7 : (Real.cosh (ξ * √κ) : ℂ) =
        (wave ξ 0 ((√κ : ℂ) * I) + wave ξ 0 (-((√κ : ℂ) * I))) / 2 := by
      have e1 : (ξ : ℂ) * ((√κ : ℂ) * I) * I = -(ξ * √κ) := by linear_combination (ξ : ℂ) * √κ * I_sq
      have e2 : (ξ : ℂ) * (-((√κ : ℂ) * I)) * I = ξ * √κ := by linear_combination -(ξ : ℂ) * √κ * I_sq
      rw [ofReal_cosh, Complex.cosh, wave, wave, e1, e2]
      push_cast
      ring
    rw [eval_realPart]
    have h9 : ((p.contract 2).eval ((-κ : ℝ) : ℂ)).re - Real.cosh (ξ * √κ) =
        ((p.contract 2).eval ((-κ : ℝ) : ℂ) - Real.cosh (ξ * √κ)).re := by rw [sub_re, ofReal_re]
    have h8 : (p.contract 2).eval ((-κ : ℝ) : ℂ) - Real.cosh (ξ * √κ) =
        -((wave ξ 0 ((√κ : ℂ) * I) - p.eval ((√κ : ℂ) * I)) +
          (wave ξ 0 (-((√κ : ℂ) * I)) - p.eval (-((√κ : ℂ) * I)))) / 2 := by
      rw [h6, eval_contract, h7]
      ring
    rw [h9]
    refine (abs_re_le_norm _).trans ?_
    rw [h8, norm_div, norm_neg, norm_ofNat]
    have h10 := norm_add_le (wave ξ 0 ((√κ : ℂ) * I) - p.eval ((√κ : ℂ) * I))
      (wave ξ 0 (-((√κ : ℂ) * I)) - p.eval (-((√κ : ℂ) * I)))
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight
end
