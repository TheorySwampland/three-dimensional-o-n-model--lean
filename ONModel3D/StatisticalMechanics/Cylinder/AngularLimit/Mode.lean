module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Mode
import Mathlib.Tactic

/-! The lowest nonconstant frequency gives exponential decay of the logarithmic oscillator mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

open Real

theorem omega_lower (k : Mode) : 2 * π ≤ Shape.omega k :=
  le_mul_of_one_le_right (by positivity) (Energy.length_ge k)

theorem mode_decay (hR : 0 < R) (k : Mode) :
    Real.exp (-(R : ℝ) * Shape.omega k) ≤
      Real.exp (-(Shape.omega k)) * Real.exp (2 * π) * Real.exp (-(2 * π) * R) := by
  have hh : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (omega_lower k))]

def weight (k : Mode) : ℝ :=
  (1 - Real.exp (-(2 * π)))⁻¹ * (Real.exp (-Shape.omega k) * Real.exp (2 * π))

theorem log_decay (hR : 0 < R) (k : Mode) :
    -Real.log (1 - Real.exp (-(R : ℝ) * Shape.omega k)) ≤
      weight k * Real.exp (-(2 * π) * R) := by
  have he : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [pi_pos])
  have hm := (Shape.exp_le hR k).trans (Real.exp_le_exp.mpr (neg_le_neg (omega_lower k)))
  rw [weight, mul_assoc (1 - Real.exp (-(2 * π)))⁻¹]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (Shape.log_bound (Real.exp_pos _).le hm he).trans
    (mul_le_mul_of_nonneg_left (mode_decay hR k) (inv_nonneg.mpr (sub_nonneg.mpr he.le)))

theorem summable_weight : Summable weight :=
  ((Energy.summable_modes (by positivity : 0 < 2 * π)).mul_right (Real.exp (2 * π))).mul_left
    (1 - Real.exp (-(2 * π)))⁻¹

theorem B_decay : ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 0 < R →
    Shape.B R ≤ A * Real.exp (-(2 * π) * R) := by
  let S := ∑' k, weight k
  refine ⟨2 * |S| + 1, by positivity, fun R hR => ?_⟩
  have h := (Shape.summable_log hR).neg.tsum_le_tsum (log_decay hR)
    (summable_weight.mul_right (Real.exp (-(2 * π) * R)))
  rw [tsum_neg, tsum_mul_right] at h
  unfold Shape.B
  have hu : S * Real.exp (-(2 * π) * R) ≤ |S| * Real.exp (-(2 * π) * R) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  change _ ≤ S * _ at h
  linarith [Real.exp_pos (-(2 * π) * R)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
