module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Density
import Mathlib.Tactic

/-! The geometric mean of the two zero-mode densities has the harmonic-mean variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

open Real

theorem mixed_constant (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) :
    (2 * ρ / (π * r)) ^ Shape.d N * (2 * ρ / (π * R)) ^ Shape.d N =
    mass N r R ^ 2 * ((ρ * (r + (R:ℝ)) / (π * r * R)) ^ Shape.d N) ^ 2 := by
  let q := ρ * (r + (R:ℝ)) / (π * r * R)
  let m := 2 * Real.sqrt ((r:ℝ) * R) / (r + (R:ℝ))
  have hq : 0 ≤ q := by unfold q; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have he : 2 * ρ / (π * r) * (2 * ρ / (π * R)) = (m * q) ^ 2 := by
    rw [mul_pow]
    unfold m q
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  change _ = (m ^ Shape.d N) ^ 2 * (q ^ Shape.d N) ^ 2
  rw [← Real.mul_rpow (by positivity) (by positivity), he, ← mul_pow,
    ← Real.mul_rpow hm hq, ← Real.rpow_natCast_mul (mul_nonneg hm hq),
    ← Real.rpow_mul_natCast (mul_nonneg hm hq), mul_comm (↑(2:ℕ) : ℝ)]

theorem mixed_exponent (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (s : ℝ) :
    Real.exp (-(2 * ρ) * s / r) * Real.exp (-(2 * ρ) * s / R) =
      Real.exp (-(ρ * (r + (R:ℝ))) * s / (r * (R:ℝ))) ^ 2 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem geometric (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (z : Field N) :
    amplitude ρ r z * amplitude ρ R z =
      mass N r R * Mehler.pdf (joint ρ r R) 0 z := by
  refine (sq_eq_sq₀ (mul_pos (amplitude_pos hρ hr z) (amplitude_pos hρ hR z)).le
    (mul_pos (mass_pos N hr hR) (Mehler.pdf_pos (joint_pos hρ hr hR) 0 z)).le).mp ?_
  rw [mul_pow, amplitude_sq hρ hr, amplitude_sq hρ hR, joint_pdf hρ hr hR,
    mul_mul_mul_comm, mixed_constant N hρ hr hR, mixed_exponent hρ hr hR, mul_pow,
    mul_pow, mul_assoc]

theorem mixed (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) :
    (∫ z : Field N, amplitude ρ r z * amplitude ρ R z) = mass N r R := by
  simp only [geometric hρ hr hR, integral_const_mul, Mehler.pdf_integral (joint_pos hρ hr hR), mul_one]

theorem integrable_mixed (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) :
    Integrable (fun z : Field N => amplitude ρ r z * amplitude ρ R z) := by
  by_contra h
  exact (mass_pos N hr hR).ne ((integral_undef h).symm.trans (mixed N hρ hr hR))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
