module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates

/-! The dual exterior readings transform by the same coordinate rotation. Check the equality against every rotated low test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Uniqueness.Rank.Radial.Wall.Read (space)
open ContinuousLinearMap (adjoint)

theorem dual_turn [FiniteDimensional ℝ (low Q Δ P)]
    {T : low Q Δ P →L[ℝ] space Q Δ}
    (ht : Grade.Fixed.Intertwines sp T) (g : Group3) (y : space Q Δ) :
    adjoint T (action sp.system sp.orthogonal g y) =
      turn g (adjoint T y) := by
  apply ext_inner_right ℝ
  intro z
  let a := turn g⁻¹ z
  have h : turn g a = z := by
    unfold a
    rw [← bandTurn_mul,mul_inv_cancel]
    apply Subtype.ext
    rw [bandTurn_apply,map_one]
    rfl
  rw [← h,ContinuousLinearMap.adjoint_inner_left,← ht]
  rw [(action sp.system sp.orthogonal g).inner_map_map]
  have he : ⟪turn g (adjoint T y),turn g a⟫ = ⟪adjoint T y,a⟫ :=
    (action sp.system sp.orthogonal g).inner_map_map (adjoint T y).val a.val
  rw [he,ContinuousLinearMap.adjoint_inner_left]

theorem coordinate_read [FiniteDimensional ℝ (low Q Δ P)]
    {T : low Q Δ P →L[ℝ] space Q Δ}
    (ht : Grade.Fixed.Intertwines sp T) (g : Group3) (y : space Q Δ) :
    Coordinate.read e (adjoint T) (action sp.system sp.orthogonal g y) =
      rotate sp e g (Coordinate.read e (adjoint T) y) := by
  change chart e (adjoint T _) = rotate sp e g (chart e (adjoint T y))
  rw [dual_turn sp ht,rotate_apply,ContinuousLinearEquiv.symm_apply_apply]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
