module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Law
import Mathlib.Tactic.Ring

/-! Change from a relative aperture with the full power law
to an absolute aperture with a moving upper endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {p : ℝ}

/-- Read an arbitrary aperture profile at a logarithmic scale. -/
def read (p : ℝ) (J : ℝ → ℝ) (s : ℝ) :=
  ∫ z, J (Real.exp s * z) ∂law p

def weighted (p : ℝ) (J : ℝ → ℝ) (u : ℝ) :=
  p * u ^ (p - 1) * J u

theorem exp_power (p s : ℝ) :
    Real.exp s * Real.exp s ^ (p - 1) = Real.exp (p * s) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  congr 1
  ring

private theorem scale (p : ℝ) (J : ℝ → ℝ) (s : ℝ) {z : ℝ} (hz : 0 < z) :
    weighted p J (Real.exp s * z) =
      Real.exp s ^ (p - 1) * (p * z ^ (p - 1) * J (Real.exp s * z)) := by
  rw [weighted, Real.mul_rpow (Real.exp_pos _).le hz.le]
  ring

theorem primitive (hp : 0 < p) (J : ℝ → ℝ) (s : ℝ) :
    (∫ u in (0 : ℝ)..Real.exp s, weighted p J u) =
      Real.exp (p * s) * read p J s := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (weighted p J) (Real.exp s)
  rw [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h, ← exp_power, mul_assoc, read, integral hp, UniqueCFT.Selection.FiniteArm.slopeMoment,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul (Real.exp s ^ (p - 1))]
  congr 1
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  exact fun z hz => scale p J s hz.1

theorem weighted_integrable (hp : 0 < p) (J : ℝ → ℝ) (s : ℝ)
    (hi : Integrable (fun z => J (Real.exp s * z)) (law p)) :
    IntervalIntegrable (weighted p J) volume 0 (Real.exp s) := by
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (p * z ^ (p-1))) :=
    ((measurable_id.pow_const (p-1)).const_mul p).ennreal_ofReal
  rw [law, integrable_withDensity_iff_integrable_smul' hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  apply (IntervalIntegrable.comp_mul_left_iff (Real.exp_pos s).ne').mp
  rw [zero_div, div_self (Real.exp_pos _).ne', intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one]
  refine (hi.const_mul (Real.exp s ^ (p - 1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [scale p J s hz.1, ENNReal.toReal_ofReal (mul_nonneg hp.le (Real.rpow_nonneg hz.1.le _)),
    smul_eq_mul]

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
