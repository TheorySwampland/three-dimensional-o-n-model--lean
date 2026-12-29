module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Inversion at radius one quarter. The two dilations cancel in
ordinary products. In the reflected product they put every interior
window inside the unit ball at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Foundation (Point)
open Planar.Recovery.Layer.Match.Sphere (Row)
open Planar.Recovery.Layer.Match.Sphere
  (scale_support unit Positive)
open Stress.Multiple.Expansion.Window (width kelvin_acts)
open Stress.Geometry (radius_smul interaction_radius)
open Stress (ConformalLaw)

variable {R T : Row} {Q : FieldLaw 2} {Δ : ℝ}

private theorem away {U : Set (Point 2)} (h : Supported U R) (hu : ∀ x ∈ U, 0 < radius x) :
    R.good := by
  refine fun i => ⟨h.1 i,fun hi => ?_⟩
  have hp := hu 0 (h.2 i hi)
  simp [radius] at hp

theorem interior_good (h : Supported interior R) : R.good :=
  away h fun _ hx => hx.1

theorem exterior_good (h : Supported exterior R) : R.good :=
  away h fun _ hx => lt_trans (by norm_num : (0:ℝ) < 1/4) hx

theorem scaled_inside (h : Supported interior R) (Δ : ℝ) : (R.shrink Δ four).inside := by
  intro i
  refine ⟨(interior_good h).shrink Δ four i,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ four (h.1 i) hx
  rw [interaction_radius,radius_smul four.property.le,← interaction_radius]
  change 4 * radius y < 1
  linarith only [(h.2 i hy).2]

theorem mirror_good (h : R.good) (Δ : ℝ) : (mirror Δ R).good :=
  (((h.shrink Δ four).invert Δ).shrink Δ quarter)

theorem mirrored_out (h : Supported interior R) (Δ : ℝ) : Supported exterior (mirror Δ R) := by
  have hg := (scaled_inside h Δ).good
  refine ⟨(mirror_good (interior_good h) Δ).compact,fun i x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ quarter ((hg.invert Δ).compact i) hx
  obtain ⟨z,hz,rfl⟩ := (kelvin_acts Δ).support (hg i) hy
  change 1/4 < radius (quarter.val • UniqueCFT.Kelvin.inv z)
  rw [interaction_radius,radius_smul quarter.property.le,← interaction_radius,
    show radius (UniqueCFT.Kelvin.inv z) = (radius z)⁻¹ from
      UniqueCFT.Kelvin.radius_inv ((hg i).nonzero hz)]
  exact lt_mul_of_one_lt_right quarter.property
    ((one_lt_inv₀ (Collision.radius_pos ((hg i).nonzero hz))).mpr ((scaled_inside h Δ i).2 z hz))

theorem mirrored_in (h : Supported exterior R) (Δ : ℝ) : Supported interior (mirror Δ R) := by
  have hg := (exterior_good h).shrink Δ four
  refine ⟨(mirror_good (exterior_good h) Δ).compact,fun i x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ quarter ((hg.invert Δ).compact i) hx
  obtain ⟨z,hz,rfl⟩ := (kelvin_acts Δ).support (hg i) hy
  have hr : 1 < radius z := by
    obtain ⟨w,hw,rfl⟩ := scale_support Δ four (h.1 i) hz
    rw [interaction_radius,radius_smul four.property.le,← interaction_radius]
    change 1 < 4 * radius w
    linarith only [show 1/4 < radius w from h.2 i hw]
  change 0 < radius (quarter.val • UniqueCFT.Kelvin.inv z) ∧
    radius (quarter.val • UniqueCFT.Kelvin.inv z) < 1/4
  rw [interaction_radius,radius_smul quarter.property.le,← interaction_radius,
    show radius (UniqueCFT.Kelvin.inv z) = (radius z)⁻¹ from
      UniqueCFT.Kelvin.radius_inv ((hg i).nonzero hz)]
  exact ⟨mul_pos quarter.property (inv_pos.mpr (zero_lt_one.trans hr)),
    mul_lt_of_lt_one_right quarter.property (inv_lt_one_of_one_lt₀ hr)⟩

private theorem cancel (R : Row) (Δ : ℝ) :
    (R.shrink Δ quarter).shrink Δ four = R := by
  rw [Row.shrink_shrink,show width four quarter = unit by
    apply Subtype.ext
    norm_num [width,four,quarter,unit],Row.shrink_unit]

theorem mirror_shrink (R : Row) (Δ : ℝ) :
    (mirror Δ R).shrink Δ four = (R.shrink Δ four).invert Δ :=
  cancel ..

theorem mirror_twice (h : R.good) (Δ : ℝ) : mirror Δ (mirror Δ R) = R := by
  have he : (R.shrink Δ four).shrink Δ quarter = R := by
    rw [Row.shrink_shrink,show width quarter four = unit by
      apply Subtype.ext
      norm_num [width,four,quarter,unit],Row.shrink_unit]
  rw [mirror,mirror_shrink,Row.invert_invert (h.shrink Δ four),he]

theorem mirror_pair (hc : ConformalLaw Q Δ) (hr : R.good) (ht : T.good) :
    Row.pair Q (mirror Δ R) (mirror Δ T) = Row.pair Q R T := by
  rw [Row.pair_move hc (mirror_good hr Δ).compact (mirror_good ht Δ).compact four 0]
  change Row.pair Q ((mirror Δ R).shrink Δ four) ((mirror Δ T).shrink Δ four) = _
  rw [mirror_shrink,mirror_shrink,← Row.pair_invert hc (hr.shrink Δ four) (ht.shrink Δ four)]
  exact (Row.pair_move hc hr.compact ht.compact four 0).symm

theorem mirror_square (hc : ConformalLaw Q Δ) (hr : R.good) (hs : R.square Q) :
    (mirror Δ R).square Q :=
  ((hs.move hc hr.compact four 0).invert hc (hr.shrink Δ four)).move hc
    ((hr.shrink Δ four).invert Δ).compact quarter 0

theorem mirror_positive (hp : Positive Q Δ)
    (hc : ConformalLaw Q Δ) (hr : Supported interior R) (hs : R.square Q) :
    0 ≤ Row.pair Q R (mirror Δ R) := by
  rw [Row.pair_move hc hr.1 (mirrored_out hr Δ).1 four 0]
  change 0 ≤ Row.pair Q (R.shrink Δ four) ((mirror Δ R).shrink Δ four)
  rw [mirror_shrink]
  exact hp.nonneg hc (scaled_inside hr Δ) (hs.move hc hr.1 four 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
