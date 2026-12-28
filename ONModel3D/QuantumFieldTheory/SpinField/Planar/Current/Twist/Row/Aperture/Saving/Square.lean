module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common residual clock allows the two-copy Fourier inequality
before restoring any continuation. The radial factors are kept even
when an endpoint agrees with an oppositely signed endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open NonGaussian Bridge Sector
open StatisticalMechanics.PhaseDiagram XY
open XY.Current (ratePower monomial monomial_mul)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E)

/-- Both Fourier factors see exactly the same weakened graph. -/
theorem residual_square (q : I → ℝ) (a b c d : I → ℕ) :
    (residual g q a c * residual g q b d)^2 ≤
      residual g q (a+b) (c+d) * residual g q (a+d) (b+c) := by
  let χ := monomial evaluation (I := I)
  have h := fourier_pair_le g.charge (g.weaken_nonneg q) (χ b / χ d) (χ a / χ c)
  rw [mul_comm (χ b / χ d),div_mul_div_comm,div_div_div_eq,mul_comm (χ c) (χ b)] at h
  let r := ratePower (Real.sqrt ∘ q)
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg (r a * r b * r c * r d))
  simp only [residual_eq,ratePower_add,monomial_mul]
  unfold χ r at he
  convert he using 1 <;> ring

private theorem weighted {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (h : c^2 ≤ a*b) :
    2*t*c ≤ t^2*a + b := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),sq_nonneg (t^2*a-b)]

theorem read_weighted (q : I → ℝ) (a b c d : I → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (2*t) * (read g q a c * read g q b d) ≤
      ENNReal.ofReal (t^2) * read g q (a+b) (c+d) + read g q (a+d) (b+c) := by
  have hn := residual_nonneg g q
  have h := weighted (hn _ _) (hn _ _) (mul_nonneg (hn _ _) (hn _ _)) ht
    (residual_square g q a b c d)
  unfold read
  rw [← ENNReal.ofReal_mul (hn _ _),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hn _ _)) (hn _ _)]
  exact ENNReal.ofReal_le_ofReal h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
