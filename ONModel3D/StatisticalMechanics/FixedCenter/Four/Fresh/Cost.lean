module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Sphere
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Mesh
import Mathlib.Tactic

/-! A common logarithmic moment bound for Haar spins and the Gaussian
center coordinates. Truncating both layers in one ball costs at
most the reciprocal probability of a fixed smaller product set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

variable {β : ℝ}

def scale (β : ℝ) := Real.exp (2 * |Real.log (Fill.mass β (1/2))|)

theorem one_le_scale (β : ℝ) : 1 ≤ scale β :=
  Real.one_le_exp (by positivity)

theorem scale_pos (β : ℝ) : 0 < scale β := Real.exp_pos _

def cost (N : ℕ+) (β : ℝ) := sphereCost N + scale β * Buffer.logMoment β 4

theorem cost_pos (N : ℕ+) (hβ : 0 < β) : 0 < cost N β :=
  add_pos_of_nonneg_of_pos (sphereCost_nonneg N) (mul_pos (scale_pos _) (Buffer.logMoment_pos hβ _))

theorem gaussian_pos (hβ : 0 < β) :
    ∀ᵐ z ∂Normal.gauss β 0, 0 < ‖z‖ := by
  rw [Normal.gauss_eq hβ]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ z ∂(volume : Measure ℂ), 0 < ‖z‖
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_singleton (0 : ℂ))
  exact fun z hz => Set.mem_singleton_iff.mpr (by_contra fun h => hz (norm_pos_iff.mpr h))

theorem gaussian_log (hβ : 0 < β) :
    Integrable (fun z : ℂ => Real.log ‖z‖ ^ 4) (Normal.gauss β 0) ∧
    (∫ z, Real.log ‖z‖ ^ 4 ∂Normal.gauss β 0) ≤ Buffer.logMoment β 4 := by
  have hp := Buffer.center_preserving β 1 1 true
  have h := Buffer.center_log 1 1 hβ true 4
  simp only [Even.pow_abs (by decide : Even 4)] at h
  have hm : Measurable fun z : ℂ => Real.log ‖z‖ ^ 4 := by fun_prop
  rw [← hp.map_eq, integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable,
    integral_map hp.aemeasurable hm.aestronglyMeasurable]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
