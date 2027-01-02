module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Mask
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A chart-local version of the spherical score agrees uniformly in the insertion point for every fixed finite list once the cutoffs are sufficiently small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

open Spherical
open Spherical.Atlas (area area_apply chart_change chart_continuous change openDomain)
open Spherical.Mixed (scale)
open Metric
open scoped ENNReal

variable {z w : Atlas.Space} {E : Set Atlas.Space}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hE : MeasurableSet E)
    (hx : x ∈ openDomain z w) (hy : y ∈ openDomain z w)

open Selection.Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Short (locations)
open Network.Flow (Family Plain)
open Network.Flow.Room (socket)
open Network.Flow.Mark (Leg word)
open Finset
open Network.Flow.Joint.Density.Annulus (Total)
variable {J : Type} [CommRing J] [Algebra ℝ J] {v : Family}
    {δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)

variable {κ : Type} (F : Network.Flow.Frame κ) (N : Network.Flow.Tuning κ)
    (z : Atlas.Space)

local notation "t₀" => Clip.width F N

theorem sensor_zero (t : ℝ) (l : Leg) (hy : t * size l < chord l.1 y) :
    sensor z t t y l = 0 := by
  have hn : y ∉ chart z ⁻¹' cap z t l := by
    rw [chord_chart z] at hy
    exact fun h => hy.not_ge (mem_ball.mp h).le
  refine Prod.ext (ite_eq_left hy) ?_
  exact Set.indicator_of_notMem hn (fun x => unit x ^ 3 * (area.real (cap z t l))⁻¹)

def localScore (j : ℕ) (y : Vector) (l : Leg) : Clip.PairScore :=
  if ρ (y-l.1) ≤ F.pit N (l.1,l.2.1) then sensor z (t₀ j) (t₀ j) y l else 0

theorem local_at (j : ℕ) (y : Vector) : Clip.At F N y (localScore F N z j y) :=
  fun _ h => Classical.byContradiction fun hn => h (ite_eq_right hn)

theorem local_eq (l : Leg) :
    ∀ᶠ j in atTop, ∀ y, localScore F N z j y l = sensor z (t₀ j) (t₀ j) y l := by
  have hp : 0 < F.pit N (l.1,l.2.1) := (Network.Flow.resize (F.finer _) _).2.property
  have he : Tendsto (fun j => t₀ j * l.2.1.val) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((Clip.width_limit F N).mono_right nhdsWithin_le_nhds).mul_const l.2.1.val
  filter_upwards [he.eventually_le_const (one_pos : (0:ℝ) < 1),
    he.eventually_le_const (half_pos hp)] with j hj hu y
  unfold localScore
  split
  · rfl
  rename_i hn
  refine (sensor_zero z _ l (lt_of_not_ge fun h => ?_)).symm
  rw [size,← mul_assoc] at h
  exact hn ((inside_tangent hj h).trans (by linarith only [hu]))

theorem score_eq (w : Family) :
    ∀ᶠ j in atTop, ∀ y, Clip.score (localScore F N z j y) w =
      Clip.score (sensor z (t₀ j) (t₀ j) y) w := by
  filter_upwards [eventually_all.mpr fun i => local_eq F N z (w.2 i).pin]
    with j hj y
  refine sum_congr rfl fun i _ => ?_
  have hv := hj i y
  cases h : w.2 i with
  | inl l => rw [h] at hv; exact hv
  | inr _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
