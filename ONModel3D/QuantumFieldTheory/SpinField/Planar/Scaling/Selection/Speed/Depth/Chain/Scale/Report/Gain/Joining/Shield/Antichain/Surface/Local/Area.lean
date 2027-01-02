module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A numerical bound for the geometric coefficient, independent of the template, is needed before purchasing the auxiliary experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Network.Volume (unitVolume unitVolume_pos unitVolume_eq)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (tax tax_nonneg)
open Real (log exp)
open scoped Classical
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set Metric
open scoped ENNReal

def unitCharge := 16 * unitVolume + outerCost

theorem unitCharge_pos : 0 < unitCharge :=
  add_pos (mul_pos (by norm_num) unitVolume_pos) outerCost_pos

theorem small_cap {z : Space} (hz : ‖z‖ = 1) :
    area.real (ball z (3/2)) ≤ 135 := by
  have hs : projected (3/2) ≤ 3 := by
    have h₁ : 1 ≤ Real.sqrt (4-(3/2)^2) := Real.one_le_sqrt.mpr (by norm_num)
    rw [projected,div_le_iff₀ (zero_lt_one.trans_le h₁)]
    linarith only [h₁]
  have h₀ := (ball_area_le hz (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)).trans
    (measure_mono (ball_subset_ball hs))
  refine (ENNReal.toReal_mono measure_ball_lt_top.ne h₀).trans ?_
  rw [← measureReal_def,Network.Volume.ball_volume _ (by norm_num),unitVolume_eq]
  linarith only [Real.pi_lt_d2]

theorem surface_bound : area.real univ ≤ 270 := by
  have hp : ‖-north‖ = 1 := by rw [norm_neg,north_norm]
  have h : area univ ≤ area (ball north (3/2) ∪ ball (-north) (3/2)) := by
    apply measure_mono_ae
    filter_upwards [area_ae] with p h _
    simp only [mem_union,mem_ball,dist_eq_norm,sub_neg_eq_add]
    have he := parallelogram_law_with_norm ℝ p north
    rw [h,north_norm] at he
    by_contra! hn
    nlinarith only [he,hn.1,hn.2]
  refine (ENNReal.toReal_mono (measure_ne_top area _) h).trans ?_
  exact (measureReal_union_le _ _).trans
    ((add_le_add (small_cap north_norm) (small_cap hp)).trans (by norm_num))

theorem unitCharge_le : unitCharge ≤ 3000 := by
  rw [unitCharge,outerCost,unitVolume_eq]
  linarith only [surface_bound,Real.pi_lt_d2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
