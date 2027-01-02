module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Root
import Mathlib.Tactic.Linarith

/-! Separation of a fixed remote word from an observation region eventually removes its entire cutoff charge there, uniformly over the unbounded region and without a common leg scale. -/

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
    (z : Atlas.Space) {Ω : Set Vector}

def Gap (Ω : Set Vector) (O : Family) : Prop :=
  ∀ i, ∃ ε > 0, ∀ y ∈ Ω, ε ≤ ρ (y-(O.2 i).pin.1)

local notation "t₀" => Clip.width F N

theorem fee_zero (l : Leg) {ε : ℝ} (he : 0 < ε) (hg : ∀ y ∈ Ω, ε ≤ ρ (y-l.1)) :
    ∀ᶠ j in atTop, ∀ y ∈ Ω, sensor z (t₀ j) (t₀ j) y l = 0 := by
  have ht : Tendsto (fun j => t₀ j * l.2.1.val) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((Clip.width_limit F N).mono_right nhdsWithin_le_nhds).mul_const l.2.1.val
  filter_upwards [ht.eventually_le_const (one_pos : (0:ℝ) < 1),
    ht.eventually_lt_const (half_pos he)] with j hj hu y hy'
  refine sensor_zero z _ l (lt_of_not_ge fun h => ?_)
  rw [size,← mul_assoc] at h
  linarith only [hg y hy',inside_tangent hj h,hu]

theorem Gap.score (hg : Gap Ω v) (hv : Plain v) :
    ∀ᶠ j in atTop, ∀ y ∈ Ω, Clip.score (sensor z (t₀ j) (t₀ j) y) v = 0 := by
  have hh (i : Fin v.1) : ∀ᶠ j in atTop,
      ∀ y ∈ Ω, sensor z (t₀ j) (t₀ j) y (v.2 i).pin = 0 := by
    obtain ⟨ε,he,h⟩ := hg i
    exact fee_zero F N z _ he h
  filter_upwards [eventually_all.mpr hh] with j hj y hy'
  rw [Clip.plain_score _ hv]
  exact sum_eq_zero fun i _ => hj i y hy'

theorem Gap.mono {Ω' : Set Vector} (hg : Gap Ω v) (h : Ω' ⊆ Ω) : Gap Ω' v := by
  intro i
  obtain ⟨ε,he,hi⟩ := hg i
  exact ⟨ε,he,fun y hy => hi y (h hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
