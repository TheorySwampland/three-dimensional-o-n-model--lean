module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Union

/-! The spherical score computes the intrinsic hard cutoff and subtracts exactly one normalized cap per original leg. -/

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

local notation "Q₀" => sensor z δ t y

theorem outside (hp : Plain v) :
    (Clip.score Q₀ v).1 = 0 ↔
      ∀ i, t * (v.2 i).first * unit (locations v i) < chord (locations v i) y := by
  rw [Clip.score_fst,Clip.plain_score _ hp]
  have hh (i : Fin v.1) : (sensor z δ t y (v.2 i).pin).1 = 0 ↔
      t * (v.2 i).first * unit (locations v i) < chord (locations v i) y := by
    have hs : (sensor z δ t y (v.2 i).pin).1 = 0 ↔
        t * size (v.2 i).pin < chord (v.2 i).pin.1 y := by
      simp only [sensor]
      split <;> simp_all
    rw [hs,size,← mul_assoc]
    unfold locations
    cases v.2 i <;> rfl
  constructor
  · intro h i
    exact (hh i).mp (Nat.eq_zero_of_le_zero (le_trans
      (Finset.single_le_sum (f := fun j => (Q₀ (v.2 j).pin).1)
        (fun _ _ => Nat.zero_le _) (mem_univ i)) h.le))
  exact fun h => sum_eq_zero fun i _ => (hh i).mpr (h i)

theorem cost_eq (hp : Plain v) :
    (Clip.score Q₀ v).2 = ∑ i, normalized z (cap z δ (v.2 i).pin) y := by
  rw [Clip.score_snd,Clip.plain_score _ hp]
  rfl

def offset (z : Atlas.Space) (δ : ℝ) (v : Family) (d : J) (y : Vector) :=
  (∑ i, normalized z (cap z δ (v.2 i).pin) y) • d

include hz hδ in
theorem offset_total (v : Family) (d : J) :
    Total Set.univ (offset z δ v d) (v.1 • d) := by
  have hh := Weak.sum univ (fun i _ => cap_total hz hδ (v.2 i).pin d)
  unfold offset
  simpa only [sum_const,card_univ,Fintype.card_fin,Finset.sum_smul] using hh

open Letter.Period.Magnetic.Recovery.Local.Word (Reorders)
open Network.Flow.Mark (Space moment)

include ht in
theorem corrected (L : Space J →ₗ[J] J) (I : Family → Vector → J)
    (hI : ∀ {u v : Family}, Reorders u v → ∀ y, I u y = I v y)
    (c : J) (hv : Network.Flow.Mark.Interior v) :
    Clip.test Q₀ L (Chain.pulse I y) c (word J v) =
      Aperture.hard (locations v) (fun i => (v.2 i).first) t (I v) y -
        offset z δ v (c * moment L v) y := by
  rw [Clip.test_word _ _ _ _ hv.1,Clip.coefficient,Clip.cost,cost_eq hv.1,
    neg_mul,smul_mul_assoc,← sub_eq_add_neg]
  refine congrArg₂ (fun x z : J => x-z) ?_ rfl
  simp only [Clip.keep,outside hv.1,Aperture.hard]
  split
  · rename_i h
    rw [one_mul]
    refine Chain.pulse_word I hI y hv fun i hi => ?_
    have hh := (mul_pos (mul_pos ht (v.2 i).first_pos) (unit_pos _)).trans (h i)
    rw [hi,chord,dist_self] at hh
    exact lt_irrefl _ hh
  exact zero_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
