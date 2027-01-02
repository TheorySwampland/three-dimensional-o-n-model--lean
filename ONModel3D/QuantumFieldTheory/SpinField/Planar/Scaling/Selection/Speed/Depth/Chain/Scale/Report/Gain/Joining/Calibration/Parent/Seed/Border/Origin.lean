module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Endpoint

/-! Spatial rotations fix the central spin. The signed internal motion acts on the color, and the same representation fixes the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Network Network.Flow Critical
open Eliminate (low bandTurn)
open Experiment.Price (rotate rotate_apply)
open Letter.Packet.Field.Annulus.Symmetry (action)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open scoped RealInnerProductSpace Classical

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P : ℝ}
    (sp : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))

local notation "τ" => bandTurn sp.system sp.orthogonal

open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd
open Letter.Packet.Field.Annulus.Symmetry (action_spatial cube)

theorem center (g : Group3) (c : Fin 2) :
    action sp.system sp.orthogonal g (Magnet.state (normalizedKernel Q) Δ c) =
      g.2.sign c • Magnet.state (normalizedKernel Q) Δ (g.2.perm c) := by
  have he : action sp.system sp.orthogonal g =
      action sp.system sp.orthogonal (g.1,1) * action sp.system sp.orthogonal (1,g.2) := by
    rw [← map_mul]
    congr 1
    exact Prod.ext (mul_one _).symm (one_mul _).symm
  rw [he]
  change action sp.system sp.orthogonal (g.1,1)
    (action sp.system sp.orthogonal (1,g.2) _) = _
  rw [Chain.Lookup.Symmetry.Interval.Leg.action_state,map_smul,action_spatial]
  exact congrArg (g.2.sign c • ·)
    (Letter.Period.Magnetic.Ordinary.Ward.spin_fixed sp.system (g.2.perm c)
      (Uniqueness.Rank.Radial.Cube.orthogonal (cube g.1)))

theorem empty (g : Group3) :
    action sp.system sp.orthogonal g (Mobius.Table.state (normalizedKernel Q) Δ 1) =
      Mobius.Table.state (normalizedKernel Q) Δ 1 := by
  rw [← Spectrum.vacuum_state]
  exact (Carrier.Spin.vacuum_fixed sp.system sp.orthogonal).2 g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
