module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The point sensor is smooth in physical coordinates, commutes
with lattice translations and reads a neighborhood of its center
enlarged by at most one mesh step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open scoped ContDiff Convolution

variable {ρ : ℝ} {x y : Point 2}

theorem kernel_smooth (ρ : ℝ) : ContDiff ℝ ∞ (kernel ρ) :=
  contDiff_const.mul ((Sphere.smooth_flatWeight 0 le_rfl).comp
    (contDiff_const_smul ρ⁻¹))

theorem kernel_zero (hρ : 0 < ρ) (hx : ρ ≤ ‖x‖) : kernel ρ x = 0 := by
  have h : 1 ≤ radius (ρ⁻¹ • x) := by
    refine le_trans ?_ (Collision.norm_le_radius _)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),inv_mul_eq_div,le_div_iff₀ hρ,
      one_mul]
    exact hx
  have h₁ := one_le_pow₀ h (n := 2)
  simp only [kernel,Sphere.flatWeight,zero_mul,zero_div,add_zero,div_one,
    smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₁),mul_zero]

theorem kernel_compact (hρ : 0 < ρ) : HasCompactSupport (kernel ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (kernel_zero hρ h.le)

namespace Frame

variable {F : Frame}

theorem point_smooth (hρ : 0 < F.ρ) (σ : SpinConfiguration 2) :
    ContDiff ℝ ∞ (fun x => F.point x σ) := by
  let g := fun x => (σ (Collision.cell (spacing F.t) x)).val 0 / amp F.ν F.t
  have hm : Measurable g :=
    ((measurable_of_countable (fun z => (σ z).val 0)).comp
      (Collision.measurable_cell (spacing F.t))).div_const _
  have hi : LocallyIntegrable g volume := by
    have hc : Continuous (fun _ : Point 2 => (amp F.ν F.t)⁻¹) := continuous_const
    refine hc.locallyIntegrable.mono hm.aestronglyMeasurable (.of_forall fun x => ?_)
    have h : ‖(σ (Collision.cell (spacing F.t) x)).val 0‖ ≤ 1 :=
      (PiLp.norm_apply_le _ 0).trans_eq (norm_eq_of_mem_sphere _)
    unfold g
    rw [norm_div,← one_div,Real.norm_of_nonneg (amp_pos _ _).le,
      Real.norm_of_nonneg (div_nonneg zero_le_one (amp_pos _ _).le)]
    exact div_le_div_of_nonneg_right h (amp_pos _ _).le
  exact (kernel_compact hρ).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (kernel_smooth _) hi

theorem point_shift (F : Frame) (x : Point 2) (z : Site) :
    F.point (x + F.position z) = shift z (F.point x) := by
  funext σ
  change (∫ y, kernel F.ρ y *
      ((σ (Collision.cell (spacing F.t) (x + F.position z - y))).val 0 / amp F.ν F.t)) =
    ∫ y, kernel F.ρ y * ((σ (z + Collision.cell (spacing F.t) (x-y))).val 0 / amp F.ν F.t)
  apply integral_congr_ae
  filter_upwards with y
  have he : Collision.cell (spacing F.t) (x + F.position z - y) =
      z + Collision.cell (spacing F.t) (x-y) := by
    rw [add_sub_right_comm,position_eq,add_comm z]
    exact Stress.Fixed.Construction.ContactGrid.translationSite_add_position _ _ _
  rw [he]

theorem position_dist (F : Frame) (x : Point 2) :
    dist (F.position (Collision.cell (spacing F.t) x)) x ≤ exp (-F.t) := by
  rw [position_eq]
  exact Collision.rounded_dist (spacing F.t) x

theorem cell_near (hρ : 0 < F.ρ) (hy : kernel F.ρ y ≠ 0) (x : Point 2) :
    dist (F.position (Collision.cell (spacing F.t) (x-y))) x ≤ F.ρ + exp (-F.t) := by
  refine (dist_triangle _ (x-y) _).trans ?_
  rw [dist_comm (x-y),dist_eq_norm x,sub_sub_cancel,add_comm F.ρ]
  exact add_le_add (F.position_dist _) (le_of_not_gt fun h => hy (kernel_zero hρ h.le))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
