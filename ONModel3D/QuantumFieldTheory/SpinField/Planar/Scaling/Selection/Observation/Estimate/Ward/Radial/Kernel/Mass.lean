module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Cube

/-! # Total mass of the finite magnetic window

The signed kernel averages a smooth density over disjoint lattice cells.
The window contains every cell that meets the support of the density, so
the kernel values add up to its exact integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction MeasureTheory
open QFTInfra.Foundation
open Discrete.Common.Stokes (windowBox kernel)
open Response (mesh mesh_val)
open Mesh.Root (nearest)
open Mesh.Root.Pulse.Cell (region mem_region region_integral)

variable {n : ℕ} {h : ℝ}

private def density (n : ℕ) (h : ℝ) (y : Point 2) : ℝ :=
  (mesh n).val^3 * Response.Probe.bump h ((mesh n).val • y)

private theorem integrable_density : Integrable (density n h) :=
  (((Response.Probe.smooth_bump h).continuous.integrable_of_hasCompactSupport
    (Response.Probe.compact_bump h)).comp_smul (mesh n).property.ne').const_mul _

private theorem kernel_cell (v : Site) :
    kernel n h v = ∫ t in Response.Cell.cube, density n h (Mesh.Grid.embed v + t) := by
  unfold density
  rw [integral_const_mul]
  change _ * (∫ t in Response.Cell.cube,
    Response.Probe.bump h (Stress.position (mesh n) v + (mesh n).val • t)) = _
  simp only [smul_add]
  rfl

private theorem density_mass (hh : 0 < h) : (∫ y, density n h y) = 1 := by
  have hb := (mesh n).property
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hi := Response.Probe.integrate_bump hh (fun _ => 1)
  simp only [mul_one, Response.Smoothing.kernel_mass] at hi
  unfold density
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hb.le), hd, hi,
    smul_eq_mul, mul_one, mul_inv_cancel₀ (pow_ne_zero 3 hb.ne')]

private theorem nearest_norm (y : Point 2) : ‖nearest y‖ ≤ ‖y‖ + 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hy := norm_le_pi_norm y i
  rw [Real.norm_eq_abs, abs_le] at hy
  have hl := Int.lt_floor_add_one (y i + 1/2)
  have hu := Int.floor_le (y i + 1/2)
  change ‖⌊y i + 1/2⌋‖ ≤ _
  rw [Int.norm_eq_abs, abs_le]
  constructor <;> linarith [hy.1, hy.2]

private theorem density_support (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) {y : Point 2}
    (hy : density n h y ≠ 0) : nearest y ∈ windowBox n h := by
  have hu := Response.Probe.support_bump h (subset_tsupport _ (right_ne_zero_of_mul hy))
  rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hh, norm_smul,
    Real.norm_of_nonneg (mesh n).property.le, mesh_val hn,
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)] at hu
  refine mem_box_norm.mpr (le_trans ?_ (Nat.le_ceil _))
  linarith [nearest_norm y]

/-- The finite signed kernel has total mass one. -/
theorem kernel_sum {n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) :
    ∑ v ∈ windowBox n h, kernel n h v = 1 := by
  rw [Finset.sum_congr rfl fun v _ => kernel_cell v, ← region_integral integrable_density,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_, density_mass hh]
  by_contra he
  exact hy (mem_region.mpr (density_support hn hh hℓ he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
