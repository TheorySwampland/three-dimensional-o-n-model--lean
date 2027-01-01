module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Low

/-! Positive radial flow acts by an invertible map on the finite low-energy subspace. -/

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

def action (h : Spectrum Q Δ) (p : ℝ) [FiniteDimensional ℝ (low Q Δ p)] (hs : UnitRadius s) : low Q Δ p ≃L[ℝ] low Q Δ p := by
  let T := (R).toLinearMap.restrict
    (band_invariant h.system.geometry.conformal h.system.geometry.bounded hs p)
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have he : R x.val = 0 := congrArg Subtype.val hx
    have hl := band_lower h.system.geometry.conformal h.system.geometry.bounded x.property hs
    rw [he,norm_zero,mul_zero] at hl
    exact Subtype.ext (norm_le_zero_iff.mp hl)
  exact (LinearEquiv.ofBijective T ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

theorem action_apply (x : U) : (action h p hs x).val = R x.val := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
