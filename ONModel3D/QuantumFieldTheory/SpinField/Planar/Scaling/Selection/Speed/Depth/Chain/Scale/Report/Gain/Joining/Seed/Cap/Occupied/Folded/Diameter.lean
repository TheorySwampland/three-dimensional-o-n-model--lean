module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! In a chart projecting away from an occupied cap, the loss
only depends on the ratio of outer and inner distances. No power
of the inverse cap radius enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology
open Spherical.Atlas Spherical.Atlas.Gap
open Network.Volume (dist_center unitVolume unitVolume_pos)

variable {ι : Type} [Fintype ι] {a : ι → ℝ}
    {x : ι → Point 2} {t : ι → ℝ} {z : Spherical.Atlas.Space} {D R : ℝ}

def supplement (v : ℝ) :=
  8^3*(8^3*outerCost) + 4^3*(3*(unitVolume*Real.log (4*v+2))+unitVolume)

theorem supplement_mono {v V : ℝ} (hv : 0 ≤ v) (h : v ≤ V) :
    supplement v ≤ supplement V := by
  have he := Real.log_le_log (by positivity : 0 < 4*v+2)
    (by linarith only [h] : 4*v+2 ≤ 4*V+2)
  unfold supplement
  linarith only [mul_le_mul_of_nonneg_left he unitVolume_pos.le]

set_option maxHeartbeats 1000000 in
theorem narrow (hz : ‖z‖ = 1) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, a i ≤ unit (x i) * t i) (hR : 0 < R) (hR' : R ≤ 1/2)
    (hx : ∀ i, dist (chart z (x i)) (-z) ≤ R) (hD : 0 ≤ D) :
    Network.Volume.omega x t D ≤ 8^3*total (chart z ∘ x) a R + supplement (D*R) := by
  have hs := nonneg (chart z ∘ x) a R
  have hv := unitVolume_pos
  have hp := outerCost_pos
  have hl := Real.log_nonneg (show 1 ≤ 4*(D*R)+2 by
    linarith only [mul_nonneg hD hR.le])
  unfold supplement
  rcases isEmpty_or_nonempty ι with h|h
  · rw [Network.Volume.omega_empty]
    positivity
  let f := (ball (-z) (8*R)).indicator (potential (chart z ∘ x) a R)
  have hf : Measurable f := (potential_measurable ..).indicator measurableSet_ball
  have hm : Measurable fun y => jac y * f (chart z y) :=
    jac_measurable.mul (hf.comp (chart_continuous z).measurable)
  have he : ∀ i, 0 < t i := fun i =>
    pos_of_mul_pos_right ((ha i).trans_le (ht i)) (unit_pos _).le
  have hi := (plane_bound he x D).trans
    (lintegral_mono (local_point hz ha ht hR hR' hx hD))
  rw [lintegral_add_left (hm.const_mul _) _,lintegral_const_mul _ hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,surface_integral hz hf] at hi
  have hu := inv_pos.mpr hR
  have hL := localized (p := chart z ∘ x) hz ha hR
  have hT := radial_bound hu (show R⁻¹ ≤ 4*D+2*R⁻¹ by linarith only [hD,hu])
  rw [show (4*D+2*R⁻¹)/R⁻¹ = 4*(D*R)+2 by field_simp] at hT
  have ho := hi.trans (add_le_add (mul_le_mul_right hL _) (mul_le_mul_right hT _))
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ho
  linarith only [ho,hp,hv,mul_nonneg hv.le hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
