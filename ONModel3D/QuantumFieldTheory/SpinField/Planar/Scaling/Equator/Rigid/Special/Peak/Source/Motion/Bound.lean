module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The approaching pole has at most a first-order singularity in
the infinitesimal length change. The same estimate holds for every
positive regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Cap (oppositeCost opposite_nonneg)

private theorem small_rate (q : Point 2) (u : ℝ) :
    |2 * u * quadratic q| ≤ √(quadratic q) * (1 + u ^ 2 * quadratic q) := by
  have h := quadratic_nonneg q
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow (√(quadratic q)), Real.sq_sqrt h]
  linarith only [mul_nonneg h (sq_nonneg (1 - u ^ 2 * quadratic q))]

variable {q z : Point 2} {ρ u : ℝ}

private theorem rate_bound (hz : chord (u • q) z < 4) :
    |rate q z u| ≤ 2 * √(quadratic q) * √(oppositeCost (chord (u • q) z)) *
      denominator q z u := by
  have hh := denominator_pos hz
  have h₁ := quadratic_nonneg q
  have h₂ := quadratic_nonneg z
  have ha := opposite_nonneg (u • q) z
  have he : oppositeCost (chord (u • q) z) * denominator q z u =
      (1 + u ^ 2 * quadratic q) * (1 + quadratic z) := by
    have h₀ : 0 < 1 - chord (u • q) z / 4 := by linarith only [hz]
    rw [denominator_eq, quadratic_smul, oppositeCost]
    field_simp
  have hm : quadratic z ≤ oppositeCost (chord (u • q) z) * denominator q z u := by
    rw [he]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt h₁]
  refine (rate_sq q z u).trans ?_
  convert mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * quadratic q * denominator q z u by positivity)
    using 1 <;> ring

theorem velocity_bound (hρ : 0 ≤ ρ) (hz : chord (u • q) z < 4) :
    |velocity ρ q z u| ≤ 4 * √(quadratic q) * (1 + oppositeCost (chord (u • q) z)) := by
  have h₁ := quadratic_nonneg q
  have h₂ := quadratic_nonneg z
  have hp := denominator_pos hz
  have ha := opposite_nonneg (u • q) z
  have hc : 0 ≤ ρ * (1 + u ^ 2 * quadratic q) * (1 + quadratic z) := by positivity
  have hm : 0 < mixedTerm ρ q z u := add_pos_of_pos_of_nonneg hp hc
  have hl : |ρ * (2 * u * quadratic q) / localTerm ρ q u| ≤ √(quadratic q) := by
    rw [abs_div, abs_of_pos (localTerm_pos hρ q u), div_le_iff₀ (localTerm_pos hρ q u),
      abs_mul, abs_of_nonneg hρ, localTerm]
    linarith only [mul_le_mul_of_nonneg_left (small_rate q u) hρ, Real.sqrt_nonneg (quadratic q)]
  have hs : |rate q z u| / mixedTerm ρ q z u ≤
      2 * √(quadratic q) * √(oppositeCost (chord (u • q) z)) := by
    rw [div_le_iff₀ hm]
    exact (rate_bound hz).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) (by positivity))
  have hd : |ρ * (2 * u * quadratic q) * (1 + quadratic z)| / mixedTerm ρ q z u ≤
      √(quadratic q) := by
    rw [div_le_iff₀ hm, abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg
      (add_nonneg zero_le_one h₂), mixedTerm]
    have h₃ := mul_le_mul_of_nonneg_left (small_rate q u)
      (show 0 ≤ ρ * (1 + quadratic z) by positivity)
    linarith only [h₃, mul_nonneg (Real.sqrt_nonneg (quadratic q)) hp.le]
  refine (abs_sub _ _).trans ((add_le_add hl (le_trans ?_ (add_le_add hs hd))).trans ?_)
  · rw [abs_div, abs_of_pos hm, ← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) hm.le
  · linarith only [mul_le_mul_of_nonneg_left (Cap.sqrt_bound ha)
      (Real.sqrt_nonneg (quadratic q)), mul_nonneg (Real.sqrt_nonneg (quadratic q)) ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
