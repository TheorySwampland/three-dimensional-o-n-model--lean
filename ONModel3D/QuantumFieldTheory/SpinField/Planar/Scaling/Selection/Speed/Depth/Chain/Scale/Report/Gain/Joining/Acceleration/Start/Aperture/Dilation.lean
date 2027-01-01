module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Geometry
import Mathlib.Tactic.Ring

/-! At any fixed direction away from the unit sphere the two rescaled hole tests eventually agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

def shifted (x : Vector) (t : ℝ) := (fun z => x+z) ⁻¹' mismatch x t

theorem measurable_shifted (x : Vector) (t : ℝ) : MeasurableSet (shifted x t) :=
  (measurable_const.add measurable_id) (measurable_mismatch x t)

theorem shifted_band (ht : 0 < t) (hu : t ≤ 1) :
    shifted x t ⊆ band 0 (t*(1/2)) (t*3) := by
  intro y hy
  have h : x+y ∈ mismatch x t := hy
  simpa only [band,Set.mem_ofPred_eq,sub_zero,add_sub_cancel_left] using mismatch_band ht hu h

def relative (x z : Vector) (t : ℝ) :=
  Real.sqrt (unit (x + t • z)) * Real.sqrt (unit x) * QFTInfra.Foundation.radius z

theorem chord_scale (x z : Vector) (ht : 0 < t) :
    chord x (x + t • z) = t * relative x z t := by
  rw [chord_eq,add_sub_cancel_left,radius_smul ht.le,relative]
  ring

theorem relative_limit (x z : Vector) :
    Tendsto (relative x z) (𝓝[>] 0) (𝓝 (unit x * QFTInfra.Foundation.radius z)) := by
  have hc : Continuous (relative x z) :=
    (((Spherical.Atlas.unit_smooth.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sqrt).mul
        continuous_const).mul continuous_const
  have he : relative x z 0 = unit x * QFTInfra.Foundation.radius z := by
    rw [relative,zero_smul,add_zero,Real.mul_self_sqrt (unit_pos x).le]
  rw [← he]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem scaled_eventually (x z : Vector) (hz : QFTInfra.Foundation.radius z ≠ 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t • z ∉ shifted x t := by
  rcases lt_or_gt_of_ne hz with h|h
  · have hh := (relative_limit x z).eventually
      (gt_mem_nhds (mul_lt_of_lt_one_right (unit_pos _) h))
    filter_upwards [self_mem_nhdsWithin,hh] with t ht hv
    have ht' : 0 < t := ht
    have hv' : relative x z t < unit x := hv
    intro ha
    change x + t • z ∈ mismatch x t at ha
    rcases ha with ⟨hr,_⟩|⟨_,hd⟩
    · rw [add_sub_cancel_left,radius_smul ht'.le] at hr
      exact (mul_lt_of_lt_one_right ht' h).not_ge hr.le
    rw [chord_scale x z ht'] at hd
    exact (mul_lt_mul_of_pos_left hv' ht').not_ge hd.le
  have hh := (relative_limit x z).eventually
    (lt_mem_nhds (lt_mul_of_one_lt_right (unit_pos _) h))
  filter_upwards [self_mem_nhdsWithin,hh] with t ht hv
  have ht' : 0 < t := ht
  have hv' : unit x < relative x z t := hv
  intro ha
  change x + t • z ∈ mismatch x t at ha
  rcases ha with ⟨_,hd⟩|⟨hr,_⟩
  · rw [chord_scale x z ht'] at hd
    exact (mul_lt_mul_of_pos_left hv' ht').not_ge hd
  rw [add_sub_cancel_left,radius_smul ht'.le] at hr
  exact (lt_mul_of_one_lt_right ht' h).not_ge hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
