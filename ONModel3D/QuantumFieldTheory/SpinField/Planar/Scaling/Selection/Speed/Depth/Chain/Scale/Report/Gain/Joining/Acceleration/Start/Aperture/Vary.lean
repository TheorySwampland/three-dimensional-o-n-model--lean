module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Graph
import Mathlib.Tactic.Abel

/-! The subtraction cap may shrink with the hard hole. Its integrated charge is unchanged at each finite order and each cutoff, independent of the size of the counterterm. -/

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

open Network.Flow.Mark (Space)
open Weak (Approach)
variable (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (L : Space J →ₗ[J] J) (K : Vector → Space J →ₗ[J] J)
    (c : ℕ → J) (u : ℕ → ℝ)

include hz hδ hr in
theorem varying_offset (O : Family) (d : ℕ → J) :
    Approach Set.univ (fun j y => offset z δ O (d j) y - offset z (r j) O (d j) y) 0 := by
  intro μ
  simp only [map_zero,map_sub]
  have hh (j) := offset_total hz hδ O (d j) μ
  have hh' (j) := offset_total hz (hr j) O (d j) μ
  refine ⟨.of_forall fun j => (hh j).1.sub (hh' j).1,
    tendsto_const_nhds.congr fun j => ?_⟩
  rw [integral_sub (hh j).1 (hh' j).1,← (hh j).2,← (hh' j).2,sub_self]

theorem cap_difference (hv : Plain v) (ε : ℝ) (d : J) :
    test L K ε t d z y (word J v) - test L K δ t d z y (word J v) =
      offset z δ v (d * L (word J v)) y - offset z ε v (d * L (word J v)) y := by
  have hk : Clip.keep J (Clip.score (sensor z ε t y) v) =
      Clip.keep J (Clip.score (sensor z δ t y) v) := by
    simp only [Clip.keep,outside hv]
  rw [test,test,Clip.test_word _ _ _ _ hv,Clip.test_word _ _ _ _ hv,
    Clip.coefficient,Clip.coefficient,hk,add_sub_add_left_eq_sub]
  simp only [Clip.cost,cost_eq hv,neg_mul,smul_mul_assoc,offset]
  abel

include hz hδ hr in
theorem vary (x : Space J) :
    Approach Set.univ (fun j y =>
      test L K (r j) (u j) (c j) z y x - test L K δ (u j) (c j) z y x) 0 := by
  induction x using Network.Flow.Mark.word_induction with
  | h v hv =>
    simp only [cap_difference L K hv]
    exact varying_offset hz hδ r hr v (fun j => c j * L (word J v))
  | ha x y hx hy =>
    have he := hx.add hy
    rw [add_zero] at he
    refine he.congr (.of_forall fun j => .of_forall fun y => ?_)
    simp only [map_add]
    abel
  | hs a d hd =>
    have hh := hd.left a
    rw [mul_zero] at hh
    simpa only [map_smul,smul_eq_mul,mul_sub] using hh

include hz hδ hr in
theorem varying {x : Space J} {v₀ : J}
    (h : Approach Set.univ (fun j y => test L K δ (u j) (c j) z y x) v₀) :
    Approach Set.univ (fun j y => test L K (r j) (u j) (c j) z y x) v₀ := by
  simpa only [sub_add_cancel,zero_add] using (vary hz hδ r hr L K c u x).add h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
