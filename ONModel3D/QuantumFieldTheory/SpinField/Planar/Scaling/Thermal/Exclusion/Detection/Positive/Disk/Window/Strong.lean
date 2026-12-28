module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Weak

/-! The uniform norm bound extends weak convergence to the
physical reference itself. Equality of the vacuum overlaps then
gives strong convergence on the original magnetic plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

variable (hh : 1 ≤ h)

theorem reference_bound : ‖(column S).reference hh‖ ≤ 1 :=
  ((actual hh (column S).project).le_of_opNorm_le
    (Split.norm_actual ..) origin).trans_eq (by rw [origin_norm,one_mul])

theorem test_limit (x : State) :
    Tendsto (fun k => ⟪x,stage S k - (column S).reference hh⟫_ℝ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨G,hG⟩ := (Split.dense_trials h).exists_dist_lt x
    (show 0 < ε/4 by positivity)
  let y := trial h G.val
  let H := weight h * G.val
  let d := fun k => stage S k - (column S).reference hh
  change dist x y < _ at hG
  rw [dist_eq_norm] at hG
  have hv : ∀ k, ‖d k‖ ≤ 2 := fun k =>
    (norm_sub_le ..).trans ((add_le_add (stage_bound S k)
      (reference_bound S hh)).trans_eq (by norm_num))
  have ht : Tendsto (fun k => ⟪y,d k⟫_ℝ) atTop (𝓝 0) := continuous_test S hh H
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos he)] with k hk
  rw [Real.dist_eq,sub_zero] at hk ⊢
  change |⟪x,d k⟫_ℝ| < ε
  have hb := (abs_real_inner_le_norm (x-y) (d k)).trans
    (mul_le_mul_of_nonneg_left (hv k) (norm_nonneg _))
  rw [inner_sub_left] at hb
  have ha := abs_sub_abs_le_abs_sub ⟪x,d k⟫_ℝ ⟪y,d k⟫_ℝ
  linarith only [hG,hk,hb,ha]

theorem strong :
    Tendsto (stage S) atTop (𝓝 ((column S).reference hh)) := by
  let r := (column S).reference hh
  have he (k : ℕ) : ‖stage S k - r‖^2 =
      ⟪origin,stage S k - r⟫_ℝ - 2*⟪r,stage S k - r⟫_ℝ := by
    have hr : ⟪r,origin⟫_ℝ = ‖r‖^2 := Gibbs.overlap S hh
    rw [norm_sub_sq_real,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,stage_norm,real_inner_comm (stage S k) origin,
      real_inner_comm r origin,real_inner_comm (stage S k) r,hr]
    ring
  have ht := ((test_limit S hh origin).sub ((test_limit S hh r).const_mul 2)).sqrt
  rw [mul_zero,sub_zero,Real.sqrt_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  exact ht.congr fun k => by rw [← he,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
