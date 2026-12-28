module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
import Mathlib.Tactic.Linarith

/-! Scale and translate the tensor product to the physical mesh.
On the physical cube its finite sum is exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

def shape (p : Point 2) := ∏ i : Fin 3, axis (p i)

def weight (a : Spacing) (z : Site) (p : Point 2) :=
  shape (a.val⁻¹ • (p - point a z))

variable {a : Spacing} {p : Point 2} {M : ℕ} {z : Site}

theorem smooth_shape : ContDiff ℝ ∞ shape :=
  contDiff_prod fun i _ => smooth_axis.comp (contDiff_apply ℝ (fun _ => ℝ) i)

theorem shape_one (hp : ‖p‖ ≤ 1/4) : shape p = 1 :=
  prod_eq_one fun i _ => axis_one ((norm_le_pi_norm p i).trans hp)

theorem shape_zero (hp : 3/4 ≤ ‖p‖) : shape p = 0 := by
  by_contra h
  apply hp.not_gt
  refine (pi_norm_lt_iff (by norm_num : (0:ℝ) < 3/4)).mpr fun i => ?_
  exact lt_of_not_ge fun hi => h (prod_eq_zero (mem_univ i) (axis_zero hi))

theorem compact_shape : HasCompactSupport shape := by
  refine (isCompact_closedBall (0 : Point 2) (3/4)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hp (shape_zero h.le)

theorem smooth_weight (a : Spacing) (z : Site) : ContDiff ℝ ∞ (weight a z) :=
  smooth_shape.comp (show ContDiff ℝ ∞ (fun p : Point 2 => a.val⁻¹ • (p - point a z)) by fun_prop)

theorem normalized_distance (a : Spacing) (p : Point 2) (z : Site) :
    ‖a.val⁻¹ • (p - point a z)‖ = ‖p - point a z‖ / a.val := by
  have ha : 0 < a.val := a.property
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]

theorem weight_one (hp : ‖p - point a z‖ ≤ a.val/4) : weight a z p = 1 := by
  apply shape_one
  rw [normalized_distance,div_le_iff₀ a.property]
  linarith only [hp]

theorem weight_zero (hp : 3*a.val/4 ≤ ‖p - point a z‖) : weight a z p = 0 := by
  apply shape_zero
  rw [normalized_distance,le_div_iff₀ a.property]
  linarith only [hp]

theorem weight_radius (hp : weight a z p ≠ 0) : ‖p - point a z‖ < 3*a.val/4 :=
  lt_of_not_ge fun he => hp (weight_zero he)

theorem weight_formula (a : Spacing) (z : Site) (p : Point 2) :
    weight a z p = ∏ i : Fin 3, axis (p i/a.val - z i) := by
  unfold weight shape
  refine prod_congr rfl fun i _ => ?_
  apply congrArg axis
  change a.val⁻¹ * (p i - a.val * (z i:ℝ)) = _
  rw [mul_sub,inv_mul_eq_div,inv_mul_cancel_left₀ a.property.ne']

theorem partition (hp : ‖p‖ ≤ a.val * M) : ∑ z ∈ box M, weight a z p = 1 := by
  simp only [weight_formula,box]
  rw [sum_prod_piFinset _ (fun i (z : ℤ) => axis (p i/a.val-z))]
  refine prod_eq_one fun i _ => axis_sum _ ?_
  rw [abs_div,abs_of_pos a.property,div_le_iff₀' a.property]
  exact (norm_le_pi_norm p i).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
