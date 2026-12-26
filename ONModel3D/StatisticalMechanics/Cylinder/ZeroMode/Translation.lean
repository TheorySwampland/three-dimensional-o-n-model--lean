module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Density
import Mathlib.Tactic

/-! Completing the square identifies the translated angular overlap with a Gaussian at the midpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

theorem centered_sq (x z : Field N) :
    (∑ i, z i ^ 2) + (∑ i, (z - x) i ^ 2) =
      (∑ i, x i ^ 2) / 2 + 2 * ∑ i, (z - (1/2:ℝ) • x) i ^ 2 := by
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem centered_exp (ρ : ℝ) (r : ℕ) (x z : Field N) :
    Real.exp (-(2 * ρ) * (∑ i, z i ^ 2) / r) *
      Real.exp (-(2 * ρ) * (∑ i, (z - x) i ^ 2) / r) =
    Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) ^ 2 *
      Real.exp (-(2 * ρ) * (∑ i, (z - (1/2:ℝ) • x) i ^ 2) / r) ^ 2 := by
  rw [← Real.exp_add, sq, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [← add_div, ← mul_add, centered_sq]
  ring

theorem centered (hρ : 0 < ρ) (hr : 0 < r) (x z : Field N) :
    amplitude ρ r z * amplitude ρ r (z - x) =
      Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) * amplitude ρ r (z - (1/2:ℝ) • x) ^ 2 := by
  refine (sq_eq_sq₀ (mul_pos (amplitude_pos hρ hr z) (amplitude_pos hρ hr (z - x))).le
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).mp ?_
  rw [mul_pow, mul_pow, amplitude_sq hρ hr, amplitude_sq hρ hr, amplitude_sq hρ hr,
    mul_mul_mul_comm, centered_exp, mul_pow]
  ring

theorem translated (hρ : 0 < ρ) (hr : 0 < r) (x : Field N) :
    (∫ z, amplitude ρ r z * amplitude ρ r (z - x)) =
      Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) := by
  simp only [centered hρ hr]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => amplitude ρ r z ^ 2),
    integral_square N hρ hr, mul_one]

theorem integrable_translated (hρ : 0 < ρ) (hr : 0 < r) (x : Field N) :
    Integrable (fun z => amplitude ρ r z * amplitude ρ r (z - x)) := by
  by_contra h
  exact (Real.exp_pos _).ne ((integral_undef h).symm.trans (translated hρ hr x))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
