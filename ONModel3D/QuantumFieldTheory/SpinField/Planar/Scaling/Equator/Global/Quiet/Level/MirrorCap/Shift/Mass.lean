module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! First variation of the overlap of two hemispherical weights.
The normal moment in the half space fixes its coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)

variable {Δ : ℝ}

theorem open_future : IsOpen future := isOpen_lt continuous_const (continuous_apply 0)

private theorem source_meas (Δ : ℝ) :
    Measurable (future.indicator (Sphere.weight (3-Δ))) :=
  (smooth_weight _).continuous.measurable.indicator open_future.measurableSet

private theorem source_bound (Δ : ℝ) (x : Point 2) :
    ‖future.indicator (Sphere.weight (3-Δ)) x‖ ≤ Sphere.weight (3-Δ) x := by
  by_cases hx : x ∈ future
  · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos (weight_pos _ _)]
  rw [indicator_of_notMem hx,norm_zero]
  exact (weight_pos _ _).le

private theorem normal (Δ : ℝ) (x : Point 2) :
    future.indicator (Sphere.weight (3-Δ)) x * rate Δ (x + tick 0) =
      -(Δ/2) * future.indicator (fun y => y 0 * Sphere.weight 4 y) x := by
  by_cases hx : x ∈ future
  · rw [indicator_of_mem hx,indicator_of_mem hx,tick_zero,add_zero,rate]
    have h : Sphere.weight (3-Δ) x * Sphere.weight (Δ+1) x = Sphere.weight 4 x := by
      rw [Sphere.weight,Sphere.weight,Sphere.weight,← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [← h]
    ring
  rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul,mul_zero]

theorem mass_deriv (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    HasDerivAt (fun s => Mean.mass Δ (tick s)) (-(2 * π * Δ / 3)) 0 := by
  let F (s : ℝ) (x : Point 2) :=
    future.indicator (Sphere.weight (3-Δ)) x * Sphere.weight Δ (x + tick s)
  let D (s : ℝ) (x : Point 2) := future.indicator (Sphere.weight (3-Δ)) x * rate Δ (x + tick s)
  have hF (s : ℝ) : AEStronglyMeasurable (F s) :=
    (source_meas Δ).aestronglyMeasurable.mul
      ((smooth_weight Δ).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hD : AEStronglyMeasurable (D 0) := by
    refine (source_meas Δ).aestronglyMeasurable.mul ?_
    have hc : Continuous (rate Δ) :=
      (continuous_const.mul (continuous_apply 0)).mul (smooth_weight _).continuous
    exact (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hw : Integrable (Sphere.weight (3-Δ)) := weight_integrable (by linarith only [hΔ.2])
  have hi : Integrable (F 0) := by
    refine hw.mono' (hF _) (.of_forall fun x => ?_)
    dsimp only [F]
    rw [norm_mul,Real.norm_eq_abs (Sphere.weight _ _),abs_of_pos (weight_pos _ _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (weight_le hΔ.1.le _)).trans (source_bound _ _)
  have hb (x : Point 2) (s : ℝ) : ‖D s x‖ ≤ Sphere.weight (3-Δ) x * (Δ/2) := by
    dsimp only [D]
    rw [norm_mul]
    exact mul_le_mul (source_bound _ _) ((rate_le hΔ.1.le _).trans
      (mul_le_of_le_one_right (half_pos hΔ.1).le (weight_le hΔ.1.le _))) (norm_nonneg _)
      (weight_pos _ _).le
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := univ) univ_mem (.of_forall hF) hi hD
    (.of_forall fun x s _ => hb x s) (hw.mul_const _) (.of_forall fun x s _ =>
      (derivative Δ x s).const_mul _)).2
  refine hh.congr_deriv ?_
  simp only [D,normal,integral_const_mul,moment]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
