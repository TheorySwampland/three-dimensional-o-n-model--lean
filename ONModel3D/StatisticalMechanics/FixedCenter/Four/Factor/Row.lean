module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Pole

/-! A homogeneous formulation of the second-coefficient inequality. The base
row can be a directional derivative and is allowed to change sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open Filter
open scoped Topology

/-- Rows (P, Pₓ, Pₓₓ) and (Pᵧ, Pₓᵧ, Pₓₓᵧ) at a common evaluation point. -/
def Row (p a b q c d : ℝ) : Prop :=
  |p*(p*d-b*q)| ≤ 2*(|a|+√(a^2-b*p))*|a*q-p*c|

variable {p a b q c d : ℝ}

theorem Row.scale (h : Row p a b q c d) (s : ℝ) :
    Row (s*p) (s*a) (s*b) (s*q) (s*c) (s*d) := by
  unfold Row
  rw [show s*p*(s*p*(s*d)-s*b*(s*q)) = s^3 * (p*(p*d-b*q)) by ring,
    show (s*a)^2 - s*b*(s*p) = s^2 * (a^2-b*p) by ring,
    show s*a*(s*q)-s*p*(s*c) = s^2 * (a*q-p*c) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_mul (s^3), abs_mul s a, abs_mul (s^2), abs_pow, abs_pow]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |s|^3)).trans_eq (by ring)

theorem Row.limit {ι : Type*} {l : Filter ι} [NeBot l] {P A B Q C D : ι → ℝ}
    (hp : Tendsto P l (𝓝 p)) (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hq : Tendsto Q l (𝓝 q)) (hc : Tendsto C l (𝓝 c)) (hd : Tendsto D l (𝓝 d))
    (h : ∀ᶠ i in l, Row (P i) (A i) (B i) (Q i) (C i) (D i)) : Row p a b q c d :=
  le_of_tendsto_of_tendsto (hp.mul ((hp.mul hd).sub (hb.mul hq))).abs
    ((tendsto_const_nhds.mul (ha.abs.add ((ha.pow 2).sub (hb.mul hp)).sqrt)).mul
      ((ha.mul hq).sub (hp.mul hc)).abs) h

open Polynomial
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole (Resolves first)

theorem unit_row {P Q : ℝ[X]} (h : Resolves P Q) (hs : P.Splits) (h₀ : P.eval 0 = 1) :
    Row 1 (P.coeff 1) (2*P.coeff 2) (Q.coeff 0) (Q.coeff 1) (2*Q.coeff 2) := by
  have he := second_le h hs h₀
  let z := P.coeff 1 * Q.coeff 0 - Q.coeff 1
  have ht : 2 * Q.coeff 2 - 2 * P.coeff 2 * Q.coeff 0 =
      -(2 * P.coeff 1 * z) - 2 * second P.coeff Q.coeff := by
    unfold second z
    ring
  simp only [Row, one_mul, mul_one]
  rw [ht]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
  have hz : first P.coeff Q.coeff ≤ |z| := le_abs_self _
  linarith only [he.trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))]

theorem row_of_resolves {P Q : ℝ[X]} (h : Resolves P Q) (hs : P.Splits) :
    Row (P.coeff 0) (P.coeff 1) (2*P.coeff 2) (Q.coeff 0) (Q.coeff 1) (2*Q.coeff 2) := by
  by_cases hp : P.coeff 0 = 0
  · rw [hp, Row, zero_mul, abs_zero]
    positivity
  have hn : (C (P.coeff 0)⁻¹ * P).eval 0 = 1 := by
    rw [eval_mul, eval_C, ← coeff_zero_eq_eval_zero, inv_mul_cancel₀ hp]
  have he := (unit_row (h.scale (inv_ne_zero hp)) (hs.C_mul _) hn).scale (P.coeff 0)
  simp only [mul_one, coeff_C_mul, mul_inv_cancel_left₀ hp] at he
  simpa only [mul_left_comm (P.coeff 0) 2, mul_inv_cancel_left₀ hp] using he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
