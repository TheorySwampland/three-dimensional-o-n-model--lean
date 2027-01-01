module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare a union of spherical balls with the Euclidean union
in one bounded chart. The estimate is for the whole union and
does not count overlaps repeatedly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

variable {z : Space} {x y : Point 2} {r : ℝ}

theorem chart (hz : ‖z‖ = 1) (hx : 1/8 ≤ Atlas.unit x) (hr : r ≤ 1/8)
    (h : dist (Atlas.chart z y) (Atlas.chart z x) < r) :
    radius (y-x) < 32*r := by
  have hu : 1/4 ≤ Real.sqrt (Atlas.unit x) := by
    nlinarith only [hx,Real.sqrt_nonneg (Atlas.unit x),Real.sq_sqrt (Atlas.unit_pos x).le]
  have he := dist_triangle (Atlas.chart z x) (Atlas.chart z y) (-z)
  rw [Mixed.Graph.chart_pole hz,Mixed.Graph.chart_pole hz,dist_comm] at he
  have hv : 1/8 ≤ Real.sqrt (Atlas.unit y) := by linarith
  rw [Atlas.chart_dist,Real.sqrt_mul (Atlas.unit_pos y).le] at h
  have hd := mul_le_mul hv hu (by norm_num) (Real.sqrt_nonneg _)
  linarith only [h,mul_le_mul_of_nonneg_right hd (Current.Multiple.radius_nonneg (y-x))]

open Network.Volume (center dist_center balls measurable_center)

variable {ι : Type*} [Fintype ι] {p : ι → Point 2} {a : ι → ℝ}

theorem area (hz : ‖z‖ = 1) (hx : ∀ i, 1/8 ≤ Atlas.unit (p i))
    (ha : ∀ i, 0 < a i) (hr : r ≤ 1/8) :
    Atlas.Gap.mass (Atlas.chart z ∘ p) (fun i => Atlas.unit (p i)*a i) r ≤
      Network.Volume.mass p a (32*r) := by
  unfold Atlas.Gap.mass Network.Volume.mass
  rw [measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (Network.Volume.mass_finite p a _).ne
  refine (Atlas.area_le hz (Atlas.Gap.cover_measurable ..)).trans ?_
  have hm := Network.Volume.measurableSet_balls p a (32*r)
  have he : volume (center ⁻¹' balls p a (32*r)) = volume (balls p a (32*r)) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet
  refine le_trans ?_ he.le
  apply measure_mono
  intro y hy
  obtain ⟨i,hi,hd⟩ := mem_iUnion.mp
    (show Atlas.chart z y ∈ Atlas.Gap.cover _ _ _ from hy)
  rw [mem_ball] at hd
  refine mem_iUnion.mpr ⟨i,?_,?_⟩
  · change Atlas.unit (p i)*a i ≤ r at hi
    linarith only [hi,ha i,mul_le_mul_of_nonneg_right (hx i) (ha i).le]
  rw [mem_ball,dist_center]
  exact chart hz (hx i) hr hd

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
