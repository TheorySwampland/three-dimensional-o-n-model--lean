module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Agreement

/-! A single Jacobian applies to the active field and to every normalized subtraction on the full free algebra of allowed legs. -/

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

open Spherical.Mixed (lift place induced)
open Spherical.Mixed.Magnetic (Valid Compatible)
open Network.Flow.Mark (Space)
open Chain (leafOf leaf_plain)
variable {L H P : Space J →ₗ[J] J}

local notation "jac" => Subtype.val (scale z w y) ^ 3
local notation "jac₀" => algebraMap ℝ J (Subtype.val (scale z w y) ^ 3)
local notation "Y₀" => change z w y

theorem valid_leaf (hv : Valid z w v) : Valid z w (leafOf v) := by
  intro i
  have h : (v.2 i).pin.1 = (v.2 i).center := by cases v.2 i <;> rfl
  change (v.2 i).pin.1 ∈ openDomain z w
  rw [h]
  exact hv i

include hz hw hy

theorem score_change (δ t : ℝ) (hv : Valid z w v) :
    (Clip.score (sensor w δ t Y₀) (place z w (leafOf v))).1 = (Clip.score (sensor z δ t y) (leafOf v)).1 ∧ jac * (Clip.score (sensor w δ t Y₀) (place z w (leafOf v))).2 = (Clip.score (sensor z δ t y) (leafOf v)).2 := by
  have hp : Plain (place z w (leafOf v)) := fun _ => rfl
  have h (i : Fin v.1) :=
    sensor_change hz hw hy t δ (v.2 i).pin (valid_leaf hv i)
  constructor
  · rw [Clip.score_fst,Clip.score_fst,Clip.plain_score _ hp,Clip.plain_score _ (leaf_plain v)]
    exact sum_congr rfl fun i _ => (h i).1
  rw [Clip.score_snd,Clip.score_snd,Clip.plain_score _ hp,Clip.plain_score _ (leaf_plain v),
    mul_sum]
  exact sum_congr rfl fun i _ => (h i).2

set_option maxHeartbeats 800000 in
theorem compatible (δ t : ℝ) (c : J)
    (hl : Compatible L (induced L z w) z w)
    (hh : Compatible H (jac₀ • induced P z w) z w) :
    Compatible (Clip.test (sensor z δ t y) L H c)
      (jac₀ • induced (Clip.test (sensor w δ t Y₀) L P c) z w) z w := by
  intro v hv
  have hl' := hl _ (valid_leaf hv)
  have hh' := hh _ (valid_leaf hv)
  have he : word J v = word J (leafOf v) := rfl
  rw [he]
  simp only [LinearMap.smul_apply,smul_eq_mul,← Algebra.smul_def,induced,
    LinearMap.comp_apply,AlgHom.toLinearMap_apply,Mixed.lift_word] at hl' hh' ⊢
  have hp : Plain (place z w (leafOf v)) := fun _ => rfl
  obtain ⟨ha,hb⟩ := score_change hz hw hy δ t hv
  rw [Clip.test_word _ _ _ _ hp,Clip.test_word _ _ _ _ (leaf_plain v),
    Clip.coefficient,Clip.coefficient,smul_add,← mul_smul_comm,hh',← smul_mul_assoc,hl']
  simp only [Clip.keep,Clip.cost,ha,smul_neg,smul_smul,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
