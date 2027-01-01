module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Read

/-! The projected graph and the restricted radial flow commute by self-adjointness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Critical Network Network.Flow
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow flow_symm band_lower band_invariant)
open Letter.Packet.Field.Annulus.Symmetry (action_flow halfTurn)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum (empty_fixed)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ s : ℝ} (h : Spectrum Q Δ)
    (p : ℝ) [FiniteDimensional ℝ (low Q Δ p)] (hs : UnitRadius s)

local notation "U" => low Q Δ p
local notation "R" => flow (magneticExtension (normalizedKernel Q)) Δ s

open Calibration.High (Supply)
open Uniqueness.Rank.Radial.Wall.Read (space)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d u : ℝ} {η : Wide} {p} (X : Supply κ Q Δ p d u η)

theorem commute (x : space Q Δ) :
    action h p hs (X.m.π x) = X.m.π (R x) := by
  apply Subtype.ext
  rw [action_apply,X.projection]
  change R ((low Q Δ p).starProjection x) = (low Q Δ p).starProjection (R x)
  have hc := h.system.geometry.conformal
  have hb := h.system.geometry.bounded
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (band_invariant hc hb hs p _ ((low Q Δ p).starProjection_apply_mem x))
  intro w hw
  rw [← map_sub,flow_symm hc hb hs]
  exact Submodule.starProjection_inner_eq_zero x _ (band_invariant hc hb hs p w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
