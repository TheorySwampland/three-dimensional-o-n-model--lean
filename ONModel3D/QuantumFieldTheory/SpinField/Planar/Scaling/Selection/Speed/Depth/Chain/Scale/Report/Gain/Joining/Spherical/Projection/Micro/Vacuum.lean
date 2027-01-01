module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Band

/-! The radial change of basis preserves the scalar coordinate and the internal reversal. -/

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

theorem spin (x : U) :
    Coordinate.spin h p (action h p hs x) = action h p hs (Coordinate.spin h p x) :=
  Subtype.ext (action_flow h.system h.orthogonal hs halfTurn x.val)

theorem fixes (hp : 0 ≤ p) :
    action h p hs (Coordinate.unit h hp) = Coordinate.unit h hp := by
  have he := empty_fixed h.system _ hs
  rw [Real.rpow_zero,one_smul] at he
  exact Subtype.ext he

theorem value (hp : 0 ≤ p) (x : U) :
    (Coordinate.radial h hp).value (action h p hs x) = (Coordinate.radial h hp).value x := by
  change ⟪(Coordinate.unit h hp).val,R x.val⟫ = ⟪(Coordinate.unit h hp).val,x.val⟫
  rw [← flow_symm h.system.geometry.conformal h.system.geometry.bounded hs,
    ← action_apply h p hs (Coordinate.unit h hp),fixes h p hs hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
