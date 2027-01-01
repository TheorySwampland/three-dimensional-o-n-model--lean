module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Correct

/-! Use the physical tangent length at each leg for both its spherical exclusion radius and the compactly supported subtraction. -/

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

def size (l : Leg) := l.2.1.val * unit l.1

def cap (z : Atlas.Space) (δ : ℝ) (l : Leg) :=
  ball (chart z l.1) (δ * size l)

def sensor (z : Atlas.Space) (δ t : ℝ) (y : Vector) (l : Leg) : Clip.PairScore :=
  (if t * size l < chord l.1 y then 0 else 1, normalized z (cap z δ l) y)

theorem size_pos (l : Leg) : 0 < size l :=
  mul_pos l.2.1.property (unit_pos _)

include hδ hz in
theorem cap_pos (l : Leg) : 0 < area.real (cap z δ l) :=
  mass_pos hz isOpen_ball (mem_ball_self (mul_pos hδ (size_pos l)))

include hδ hz in
theorem cap_total (l : Leg) (v : J) :
    Total Set.univ (fun y => normalized z (cap z δ l) y • v) v := by
  intro μ
  simp only [map_smul,smul_eq_mul,integrableOn_univ,setIntegral_univ,integral_mul_const,
    normalized_one (E := cap z δ l) hz measurableSet_ball (cap_pos hz hδ l),one_mul]
  exact ⟨(normalized_finite hz measurableSet_ball).mul_const _,trivial⟩

theorem size_change (z w : Atlas.Space) (l : Leg) : size (Mixed.leg z w l) = size l := by
  change (unit l.1 / unit (change z w l.1) * l.2.1.val) * unit (change z w l.1) = _
  rw [mul_right_comm,div_mul_cancel₀ _ (unit_pos _).ne',mul_comm]
  rfl

theorem chord_chart (z : Atlas.Space) (x y : Vector) :
    chord x y = dist (chart z y) (chart z x) := by
  rw [chord,chart_dist,chart_dist]

include hz hw hy in
theorem sensor_change (t δ : ℝ) (l : Leg) (hl : l.1 ∈ openDomain z w) :
    (sensor w δ t (change z w y) (Mixed.leg z w l)).1 = (sensor z δ t y l).1 ∧
    (scale z w y).val ^ 3 * (sensor w δ t (change z w y) (Mixed.leg z w l)).2 =
      (sensor z δ t y l).2 := by
  have h₁ : chord (Mixed.leg z w l).1 (change z w y) = chord l.1 y := by
    rw [chord_chart w,chord_chart z,chart_change hz hw hy]
    change dist _ (chart w (change z w l.1)) = _
    rw [chart_change hz hw hl]
  have h₂ : cap w δ (Mixed.leg z w l) = cap z δ l := by
    rw [cap,cap,size_change]
    change ball (chart w (change z w l.1)) _ = _
    rw [chart_change hz hw hl]
  simp only [sensor,h₁,h₂,size_change,normalized_change hz hw hy,and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
