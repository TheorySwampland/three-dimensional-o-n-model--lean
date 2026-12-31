module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity

/-! A surface ball may be estimated in the chart centred at that ball. Two such charts also give global finiteness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

open Network.Volume (center unitVolume unitVolume_pos)

theorem ball_project (hz : ‖z‖ = 1) (hr : 0 ≤ r) (hr' : r < 2) :
    chart z ⁻¹' ball z r =
      center ⁻¹' (ball (0 : Network.Volume.Space) (projected r)) := by
  ext x
  rw [mem_preimage,projected_ball hz hr hr',mem_preimage,mem_ball,
    show (0 : Network.Volume.Space) = center 0 from rfl,Network.Volume.dist_center,sub_zero]

theorem ball_area_le (hz : ‖z‖ = 1) (hr : 0 ≤ r) (hr' : r < 2) :
    area (ball z r) ≤ volume (ball (0 : Network.Volume.Space) (projected r)) := by
  refine (area_le hz measurableSet_ball).trans_eq ?_
  rw [ball_project hz hr hr']
  exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet

theorem ball_area_finite (hz : ‖z‖ = 1) (hr : 0 ≤ r) (hr' : r < 2) :
    area (ball z r) < ⊤ := (ball_area_le hz hr hr').trans_lt measure_ball_lt_top

theorem ball_area (hz : ‖z‖ = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    area.real (ball z r) ≤ 8*unitVolume*r^3 := by
  have he := (ball_area_le hz hr.le (hr'.trans_lt one_lt_two)).trans
    (measure_mono (ball_subset_ball (projected_le hr.le hr')))
  refine (ENNReal.toReal_mono measure_ball_lt_top.ne he).trans ?_
  rw [← measureReal_def,Network.Volume.ball_volume _ (by positivity)]
  exact le_of_eq (by ring)

instance : IsFiniteMeasure area := by
  have hp : ‖-north‖ = 1 := by rw [norm_neg,north_norm]
  refine ⟨lt_of_le_of_lt (measure_mono_ae (t := ball north (3/2) ∪ ball (-north) (3/2)) ?_) ?_⟩
  · filter_upwards [area_ae] with p h _
    simp only [mem_union,mem_ball,dist_eq_norm,sub_neg_eq_add]
    have ht := parallelogram_law_with_norm ℝ p north
    rw [h,north_norm] at ht
    by_contra! he
    nlinarith only [ht,he.1,he.2]
  · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ball_area_finite north_norm (by norm_num) (by norm_num),
        ball_area_finite hp (by norm_num) (by norm_num)⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
