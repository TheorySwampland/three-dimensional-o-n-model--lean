module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Grid

/-! Round the reflected half-space from its positive image. The
physical point still converges, including at time zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open NonGaussian.Harmonic.Spatial Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reflectTime
open scoped Topology

theorem site_limit (x : Point 2) :
    Tendsto (fun j => point j (sample j x)) atTop (𝓝 x) := by
  by_cases hx : 0 ≤ x 0
  · simp only [sample, ite_eq_left hx]
    exact grid_limit tendsto_id tendsto_const_nhds
  have h : Tendsto (fun j => point j (index j (theta x))) atTop (𝓝 (theta x)) :=
    grid_limit tendsto_id tendsto_const_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  have hi := tendsto_pi_nhds.mp h i
  by_cases he : i = 0
  · subst i
    simpa [sample, hx, point_apply, axisReflection, theta, reflectTime, neg_div] using hi.neg
  simpa [sample, hx, point_apply, axisReflection, theta, reflectTime, he] using hi

theorem site_side {x : Point 2} (hx : 0 < x 0) :
    ∀ᶠ j in atTop, 0 ≤ 2 * sample j x 0 := by
  filter_upwards [(tendsto_pi_nhds.mp (site_limit x) 0).eventually_const_lt hx] with j hj
  rw [point_apply, lt_div_iff₀ (by positivity), zero_mul] at hj
  have hp : 0 < sample j x 0 := by exact_mod_cast hj
  exact mul_nonneg zero_le_two hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
