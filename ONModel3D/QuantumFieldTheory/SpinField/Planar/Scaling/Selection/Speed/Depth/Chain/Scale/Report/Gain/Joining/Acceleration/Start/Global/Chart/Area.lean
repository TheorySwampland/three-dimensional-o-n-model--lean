module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the area selected by arbitrary cell assignments with a uniform distance margin. Large caps are included for a fixed coarse calibration mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Network.Volume (unitVolume unitVolume_pos)
open Set
variable {n : ℕ} {A : Finset (Cell n)} {E : Set Space}

def areaCost (r : ℝ) := (8*unitVolume + area.real univ)*r^3

theorem areaCost_pos (hr : 0 < r) : 0 < areaCost r := by
  have := unitVolume_pos
  have := measureReal_nonneg (μ := area) (s := univ)
  unfold areaCost
  positivity

theorem ball_bound (hd : 0 < d) (hr : 0 < r) (hz : ‖z‖ = 1) :
    area.real (ball z (r*d)) ≤ areaCost r*d^3 := by
  have ht := mul_pos hr hd
  have hv := unitVolume_pos
  rw [areaCost,mul_assoc _ (r^3),← mul_pow]
  rcases le_total (r*d) 1 with h | h
  · exact (Atlas.ball_area hz ht h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right measureReal_nonneg) (by positivity))
  refine (measureReal_mono (μ := area) (subset_univ _)).trans ?_
  exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) hv.le)).trans
    (le_mul_of_one_le_right (add_nonneg (by positivity) measureReal_nonneg) (one_le_pow₀ h))

theorem area_bound (hd : 0 < d) (hr : 0 < r)
    (he : ∀ y ∈ E, ‖y‖ = 1 → ∃ i ∈ A, dist y (Cell.center i) < r*d) :
    area.real E ≤ A.card * (areaCost r*d^3) := by
  let V := fun i : Cell n => ball (Cell.center i) (r*d)
  have hi : E ≤ᵐ[area] ⋃ i ∈ A, V i := by
    filter_upwards [Atlas.area_ae] with y hy hyE
    obtain ⟨i,hi,h⟩ := he y hyE hy
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h⟩⟩
  have hm : area.real E ≤ area.real (⋃ i ∈ A, V i) :=
    ENNReal.toReal_mono (measure_ne_top area _) (measure_mono_ae hi)
  refine (hm.trans (measureReal_biUnion_finset_le A V)).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
    (s := A) (fun i _ => ball_bound hd hr (Cell.center_norm i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
