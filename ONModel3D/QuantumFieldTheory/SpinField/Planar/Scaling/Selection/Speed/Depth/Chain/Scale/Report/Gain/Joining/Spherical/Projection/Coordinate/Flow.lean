module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Comparison

/-! The true radial motion commutes with the common spin
reversal and preserves the vacuum coefficient. This gives the
invariance required by the sector inverse. -/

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

open Calibration.High (Supply)
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d u ε : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

theorem preserved (hε : ε^2 = 1) :
    Band.Preserved X ((radial s hp).projection ε hε) := by
  let f := radial s hp
  have ht : UnitRadius X.F.ratio.val⁻¹ :=
    ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  have hc := s.system.geometry.conformal
  have hb := s.system.geometry.bounded
  let R := flow (magneticExtension (normalizedKernel Q)) Δ X.F.ratio.val⁻¹
  intro y
  let x : U := y.val
  have he : f.sector ε x = x := (f.mem ε x).mp y.property
  have h₁ : f.value x = 0 := by rw [← he]; exact f.clear ε x
  have h₂ : f.spin x = ε • x := by
    have hh := f.sign ε hε x
    rw [he] at hh
    exact hh
  let w : U := ⟨R x.val,band_invariant hc hb ht p _ x.property⟩

  have hv : R (unit s hp).val = (unit s hp).val := by
    have hh := empty_fixed s.system _ ht
    rw [Real.rpow_zero,one_smul] at hh
    exact hh
  have h₃ : f.value w = 0 := by
    change ⟪(unit s hp).val,R x.val⟫ = 0
    rw [← flow_symm hc hb ht,hv]
    exact h₁
  have h₄ : f.spin w = ε • w := by
    apply Subtype.ext
    change T (R x.val) = ε • R x.val
    have h₅ : T x.val = ε • x.val := congrArg Subtype.val h₂
    rw [action_flow s.system s.orthogonal ht,h₅,map_smul]
  refine ⟨⟨w,(f.mem ε w).mpr (f.restore ε h₃ h₄ hε)⟩,?_⟩
  rw [X.dilation,X.inclusion]
  rfl

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
