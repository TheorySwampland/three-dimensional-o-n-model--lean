module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Sector

/-! Retain both spin parities inside the true radial band.
The vacuum is a unit vector in the even part and is removed
by its inner-product functional. -/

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
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn action_flow action_band)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum (half_vacuum norm_one empty_fixed)
open scoped RealInnerProductSpace

namespace Coordinate

variable {Q : FieldLaw 2} {Δ p : ℝ} (s : Spectrum Q Δ) (hp : 0 ≤ p)

local notation "U" => low Q Δ p
local notation "T" => action s.system s.orthogonal halfTurn

def unit : U :=
  ⟨vacuum (normalizedKernel Q) Δ,band_mono hp (empty_fixed s.system).band⟩

def spin (p : ℝ) : low Q Δ p →L[ℝ] low Q Δ p :=
  (((T).toContinuousLinearEquiv.toContinuousLinearMap.comp (low Q Δ p).subtypeL)).codRestrict
    (low Q Δ p) (fun x => action_band s.system s.orthogonal p halfTurn _ x.property)

theorem spin_apply (x : U) : (spin s p x).val = T x.val := rfl

theorem unit_fixed : spin s p (unit s hp) = unit s hp :=
  Subtype.ext (half_vacuum s.system s.orthogonal)

theorem spin_twice (p : ℝ) : Function.Involutive (spin s p) := by
  intro x
  apply Subtype.ext
  change (T*T) x.val = x.val
  rw [← map_mul,show Letter.Packet.Field.Annulus.Symmetry.halfTurn * Letter.Packet.Field.Annulus.Symmetry.halfTurn = 1 from rfl,map_one]
  rfl

def radial : Signed.Data U where
  spin := spin s p
  value := innerSL ℝ (unit s hp)
  unit := unit s hp
  fixed := unit_fixed s hp
  valid := norm_one s.system
  involutive := spin_twice s p
  even := by
    intro x
    have ht := (T).inner_map_map (unit s hp).val x.val
    rw [← spin_apply s (unit s hp),unit_fixed s hp] at ht
    exact ht

theorem normal : (radial s hp).Normal := by
  refine ⟨fun x => (T).norm_map x.val,fun x => ?_⟩
  exact real_inner_comm x (unit s hp)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
