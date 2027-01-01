module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Bound

/-! The first magnetic cutoff preserves the centered odd part.
In particular orthogonality in this smaller coordinate array
implies orthogonality to the entire first band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress.Shear.Positive (vacuum)
open Stress.Insertion.Radial (band_mono band_invariant UnitRadius flow_symm)
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn action_starProjection)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum (empty_fixed)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

namespace First

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4096

variable {Q : FieldLaw 2} {Δ p : ℝ} (s : Spectrum Q Δ) (hp : 0 ≤ p)
    [FiniteDimensional ℝ (low Q Δ Δ)]

local notation "G" => Coordinate.radial s hp
local notation "T" => action s.system s.orthogonal halfTurn
local notation "M" => low Q Δ Δ
abbrev odd : Type := (Coordinate.radial s hp).space (-1)
local notation "J" => odd s hp



instance (priority := high) oddNorm : NormedAddCommGroup J :=
  inferInstanceAs (NormedAddCommGroup ↥((Coordinate.radial s hp).space (-1)))

instance (priority := high) oddSemi : SeminormedAddCommGroup J :=
  (oddNorm s hp).toSeminormedAddCommGroup

instance (priority := high) oddInner : InnerProductSpace ℝ J :=
  inferInstanceAs (InnerProductSpace ℝ ↥((Coordinate.radial s hp).space (-1)))

instance (priority := high) oddSpace : NormedSpace ℝ J :=
  (oddInner s hp).toNormedSpace

instance (priority := high) oddModule : Module ℝ J :=
  (oddInner s hp).toModule

instance (priority := high) oddAction : SMul ℝ J :=
  (oddInner s hp).toSMul

def includeOdd : J →ₗᵢ[ℝ] space Q Δ :=
  (low Q Δ p).subtypeₗᵢ.comp ((Coordinate.radial s hp).space (-1)).subtypeₗᵢ

abbrev first := cut (E := J) (H := space Q Δ) (includeOdd s hp) M


instance (priority := high) cutModule : Module ℝ (first s hp) :=
  (inferInstance : InnerProductSpace ℝ (first s hp)).toModule

instance (priority := high) cutAction : SMul ℝ (first s hp) :=
  (inferInstance : InnerProductSpace ℝ (first s hp)).toSMul

theorem projection (hd : Δ ≤ p) (y : J) :
    ∃ z, includeOdd s hp z = (M).starProjection (includeOdd s hp y) := by
  let x := includeOdd s hp y
  let w : low Q Δ p :=
    ⟨(M).starProjection x,band_mono hd ((M).starProjection_apply_mem x)⟩
  have he : (G).sector (-1) y.val = y.val := ((G).mem (-1) _).mp y.property
  have hv : (G).value y.val = 0 := by rw [← he]; exact (G).clear _ _
  have hσ : (-1:ℝ)^2 = 1 := by norm_num
  have hs : (G).spin y.val = (-1:ℝ) • y.val := by
    have h := (G).sign (-1) hσ y.val
    rw [he] at h
    exact h
  have h₁ : (G).value w = 0 := by
    change ⟪(Coordinate.unit s hp).val,(M).starProjection x⟫ = 0
    have hM : (Coordinate.unit s hp).val ∈ M := band_mono s.positive.le (empty_fixed s.system).band
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hM]
    exact hv

  have h₂ : (G).spin w = (-1:ℝ) • w := by
    apply Subtype.ext
    change T ((M).starProjection x) = (-1:ℝ) • (M).starProjection x
    have ht : T x = (-1:ℝ) • x := congrArg Subtype.val hs
    rw [action_starProjection s.system s.orthogonal Δ,ht,map_smul]
  exact ⟨⟨w,((G).mem _ _).mpr ((G).restore _ h₁ h₂ hσ)⟩,rfl⟩

theorem complement [FiniteDimensional ℝ (low Q Δ p)] (hd : Δ ≤ p) {x : J}
    (hx : (Section.orthogonal («G» := J) (first s hp)).pull x = 0) :
    includeOdd s hp x ∈ Mᗮ :=
  orthogonal (E := J) (H := space Q Δ) (includeOdd s hp) M (projection s hp hd) (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx)

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
