module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Preimage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Channel

/-! The intrinsic target commutes with the signed group action whenever its synthesis does. The proof keeps the specified radial step and orthogonal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
set_option maxRecDepth 4096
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

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

theorem radial_turn (g : Group3) (j : ℕ) (x : space Q Δ) :
    action sp.system sp.orthogonal g ((X.m.t^j) x) =
      (X.m.t^j) (action sp.system sp.orthogonal g x) := by
  have h : UnitRadius X.F.ratio.val⁻¹ :=
    ⟨inv_pos.mpr (one_pos.trans X.large),inv_le_one_of_one_le₀ X.large.le⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih,X.dilation]
    exact action_flow sp.system sp.orthogonal h _ _

theorem target_turn
    (hf : ∀ g x, X.m.f (rotate sp e g x) = action sp.system sp.orthogonal g (X.m.f x))
    (j : ℕ) : Commutes sp e (target X j) := by
  intro g x
  apply X.m.injective
  change X.m.i (motion X.m j (X.m.π (X.m.f (rotate sp e g x)))) = _
  rw [motion_read,hf]
  have hi (y : L) : X.m.i (turn g y) = action sp.system sp.orthogonal g (X.m.i y) := by
    rw [X.inclusion]
    rfl
  have hx (z : space Q Δ) : X.m.i (X.m.π (action sp.system sp.orthogonal g z)) =
      action sp.system sp.orthogonal g (X.m.i (X.m.π z)) := by
    rw [X.inclusion,X.projection]
    exact (action_starProjection sp.system sp.orthogonal p g z).symm
  rw [hi,hx]
  change _ = action sp.system sp.orthogonal g (X.m.i (motion X.m j (X.m.π (X.m.f x))))
  rw [motion_read,radial_turn sp X]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
