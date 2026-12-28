module

public import UniqueCFT.Selection.Inner.Polygon.Moment
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! The relative aperture law has the full interval as its range,
including arbitrarily small positive angles. Its logarithmic moment
is finite at every positive exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

open UniqueCFT.Selection.FiniteArm

/-- The normalized angular density on the unit interval. -/
def law (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun z => ENNReal.ofReal (p * z ^ (p - 1)))

variable {p q : ℝ}

theorem support (p : ℝ) : ∀ᵐ z ∂law p, z ∈ Ioc 0 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem measurable_density (p : ℝ) :
    Measurable (fun z : ℝ => ENNReal.ofReal (p * z ^ (p - 1))) :=
  ((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal

private theorem nonnegative (hp : 0 < p) :
    ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ p * z ^ (p - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact mul_nonneg hp.le (Real.rpow_nonneg hz.1.le _)

theorem probability (hp : 0 < p) : IsProbabilityMeasure (law p) := by
  have hi := (integrable_power (show -1 < p-1 by linarith only [hp]) zero_le_one).const_mul p
  constructor
  rw [law, withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (nonnegative hp),
    integral_power_density hp zero_le_one, Real.one_rpow, ENNReal.ofReal_one]

/-- Integration against the aperture law agrees with the weighted integral
used for finite-arm moments. This equality also covers signed data. -/
theorem integral (hp : 0 < p) (j : ℝ → ℝ) :
    (∫ z, j z ∂law p) = slopeMoment p j := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (measurable_density _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [nonnegative hp] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]

theorem moment (hp : 0 < p) (hq : 0 < p + q) :
    Integrable (fun z => z ^ q) (law p) := by
  rw [law, integrable_withDensity_iff_integrable_smul' (measurable_density _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrable_power (show -1 < p+q-1 by linarith only [hq])
    zero_le_one).const_mul p).congr ?_
  filter_upwards [nonnegative hp, ae_restrict_mem measurableSet_Ioc] with z hz hz'
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_assoc, ← Real.rpow_add hz'.1]
  rw [show p - 1 + q = p + q - 1 by linarith]

theorem log_moment (hp : 0 < p) : Integrable (fun z => |Real.log z|) (law p) := by
  have hi := moment hp (q := -(p/2)) (by linarith only [hp])
  refine (hi.div_const (p/2)).mono' (continuous_abs.measurable.comp Real.measurable_log).aestronglyMeasurable ?_
  filter_upwards [support p] with z hz
  rw [Real.norm_eq_abs, abs_abs, abs_of_nonpos (Real.log_nonpos hz.1.le hz.2),
    le_div_iff₀ (half_pos hp)]
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz.1 (-(p/2)))
  rw [Real.log_rpow hz.1] at hh
  linarith only [hh]

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
