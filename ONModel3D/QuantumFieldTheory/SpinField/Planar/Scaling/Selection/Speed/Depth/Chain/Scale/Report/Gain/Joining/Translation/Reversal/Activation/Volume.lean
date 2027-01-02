module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Core

/-! The central part of a pin has finite and strictly positive volume. The estimate uses the inscribed Euclidean ball and does not discard the boundary strip of the mother cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Metric Network
open Network.Volume (Space center dist_center unitVolume unitVolume_pos ball_volume)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Start.Local (site region site_measurable region_measurable)
open scoped Classical ENNReal
variable {r u v : ℝ} {y : Space} {x : Site} {M V : Finset Site}

theorem finite (hr : 0 < r) (hu : r/2 ≤ u) (h : u+v < r) (x : Site) :
    volume (core r u v x) ≠ ⊤ :=
  ne_of_lt ((measure_mono (subset_region hr hu h (Finset.mem_singleton_self x))).trans_lt
    (lt_top_iff_ne_top.mpr (Acceleration.Start.Local.region_finite hr {x})))

theorem core_ball (r u v : ℝ) (x : Site) :
    ball (Network.Volume.center (r • embed x)) (size r u v) ⊆ core r u v x := by
  intro y hy
  change dist (Network.Volume.center (WithLp.ofLp y)) (Network.Volume.center (r • embed x)) < size r u v at hy
  rw [dist_center] at hy
  exact (Current.Multiple.norm_le_radius _).trans_lt hy

theorem volume_lower (hr : 0 < r) (hu : r/2 ≤ u) (hv : 0 ≤ v)
    (h : u+v < r) (x : Site) :
    size r u v ^ 3 * unitVolume ≤ volume.real (core r u v x) := by
  rw [← ball_volume (Network.Volume.center (r • embed x)) (size_pos hv h)]
  exact measureReal_mono (core_ball ..) (finite hr hu h x)

theorem volume_pos (hr : 0 < r) (hu : r/2 ≤ u) (hv : 0 ≤ v)
    (h : u+v < r) (x : Site) :
    0 < volume.real (core r u v x) :=
  (mul_pos (pow_pos (size_pos hv h) 3) unitVolume_pos).trans_le (volume_lower hr hu hv h x)

def density (r u v : ℝ) (x : Site) := (volume.real (core r u v x))⁻¹

theorem density_le (hr : 0 < r) (hu : r/2 ≤ u) (hv : 0 ≤ v)
    (h : u+v < r) (x : Site) :
    density r u v x ≤ (size r u v ^ 3 * unitVolume)⁻¹ := by
  rw [density,← one_div,← one_div]
  exact one_div_le_one_div_of_le (mul_pos (pow_pos (size_pos hv h) 3) unitVolume_pos)
    (volume_lower hr hu hv h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
