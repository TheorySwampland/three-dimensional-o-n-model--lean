module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball

/-! Estimate the extra volume of a displaced spherical ball by the area of its outer shell. This is the large-radius part of the cost of adding a nearby graph label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

open Network.Volume (center unitVolume unitVolume_pos)

theorem projected_cube (hs : 0 ≤ s) (h : s ≤ r) (hr : r ≤ 1) :
    projected r^3 - projected s^3 ≤ 48*r^2*(r-s) := by
  have ha := projected_nonneg hs
  have hb := projected_mono hs h hr
  have hc := projected_le (hs.trans h) hr
  let a := projected s
  let b := projected r
  have hp : a^2 + a*b + b^2 ≤ 12*r^2 := by
    have hh : 0 ≤ b := ha.trans hb
    have he : b^2 ≤ (2*r)^2 := pow_le_pow_left₀ hh hc 2
    linarith only [he,pow_le_pow_left₀ ha hb 2,
      mul_le_mul_of_nonneg_right hb hh]
  calc
    _ = (a^2 + a*b + b^2)*(b-a) := by unfold a b; ring
    _ ≤ (12*r^2)*(4*(r-s)) :=
      mul_le_mul hp (projected_sub hs h hr) (sub_nonneg.mpr hb) (by positivity)
    _ = _ := by ring

theorem shell_area (hz : ‖z‖ = 1) (hs : 0 < s) (h : s ≤ r) (hr : r ≤ 1) :
    area.real (ball z r \ ball z s) ≤ 48*unitVolume*(r-s)*r^2 := by
  have ha := hs.trans_le h
  have hj := hr.trans_lt one_lt_two
  have he := area_le hz (measurableSet_ball.diff measurableSet_ball)
    (E := ball z r \ ball z s)
  rw [preimage_sdiff,ball_project hz ha.le hj,ball_project hz hs.le (h.trans_lt hj),
    ← preimage_sdiff] at he
  let E := ball (0 : Network.Volume.Space) (projected r) \ ball 0 (projected s)
  have hm : MeasurableSet E := measurableSet_ball.diff measurableSet_ball
  have ht : area (ball z r \ ball z s) ≤ volume E :=
    he.trans_eq ((PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet)
  have hf : volume E ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  refine (ENNReal.toReal_mono hf ht).trans ?_
  have hr' : 0 < projected r := by
    have hp : 0 < 4-r^2 := by nlinarith
    unfold projected
    positivity
  have hs' : 0 < projected s := by
    have hp : 0 < 4-s^2 := by nlinarith
    unfold projected
    positivity
  unfold E
  rw [← measureReal_def,measureReal_sdiff (ball_subset_ball (projected_mono hs.le h hr))
    measurableSet_ball measure_ball_lt_top.ne,Network.Volume.ball_volume _ hr',
    Network.Volume.ball_volume _ hs',← sub_mul]
  exact (mul_le_mul_of_nonneg_right (projected_cube hs.le h hr) unitVolume_pos.le).trans_eq (by ring)

theorem displaced_area (hz : ‖z‖ = 1) (h : dist z w ≤ d)
    (hr : 0 < r) (hr' : r ≤ 1) :
    area.real (ball z r \ ball w r) ≤ 48*unitVolume*d*r^2 := by
  by_cases hd : d < r
  · have ha : ball z (r-d) ⊆ ball w r := ball_subset_ball' (by linarith only [h])
    refine (measureReal_mono (sdiff_subset_sdiff_right ha) (measure_ne_top _ _)).trans ?_
    simpa only [sub_sub_cancel] using shell_area hz (sub_pos.mpr hd)
      (sub_le_self _ (dist_nonneg.trans h)) hr'
  have hv := unitVolume_pos
  refine (measureReal_mono sdiff_subset (measure_ne_top _ _)).trans ((ball_area hz hr hr').trans ?_)
  have he := mul_le_mul_of_nonneg_left (not_lt.mp hd)
    (by positivity : 0 ≤ 48*unitVolume*r^2)
  linarith only [he,show 0 ≤ unitVolume * r^3 by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
