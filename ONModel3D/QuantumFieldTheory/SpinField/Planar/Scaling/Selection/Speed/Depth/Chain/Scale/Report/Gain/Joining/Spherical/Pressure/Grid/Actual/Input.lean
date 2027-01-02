module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Valid

/-! Insert real graph measures directly in the measured compatible fiber.
The same linear map is used for source packets and nonlinear corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (push)
open Slot (Mass)
open Critical (Spacing)
open Coupling
open Pressure.Convolution (Carried)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u a δ : ℝ} {η : Wide} {ρ : Spacing}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {i : Cell n} {T : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)

local notation "σ" => (1/(n:ℝ))
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "turn" => Reflected.change Reflected.action
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 140000

variable (h : Natural S P)

def enter (T : Finset (Cell n)) : N Graph →L[ℝ] W :=
  (Spherical.Projection.Carrier.enter S (P T)).comp Spherical.Projection.Carrier.place

theorem enter_read (T : Finset (Cell n)) (x : N Graph) : Spherical.Projection.Carrier.total (enter S P T x) = x := by
  change 0 + x = x
  exact zero_add _

theorem enter_bound (T : Finset (Cell n)) : ‖enter S P T‖ ≤ 1 + ‖S‖*‖P T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine ((Spherical.Projection.Carrier.enter S (P T)).le_of_opNorm_le (Spherical.Projection.Carrier.enter_bound S (P T))
    (Spherical.Projection.Carrier.place x)).trans_eq ?_
  rw [Spherical.Projection.Carrier.place_norm]

theorem enter_mem {x : N Graph} (hx : Carried (M.Valid Cell.center σ T) x) :
    enter S P T x ∈ compatible M a δ η ρ S P T := by
  have he : enter S P T x = Spherical.Projection.Carrier.packet M Cell.center σ T S (P T)
      (M.restrict Cell.center σ T x) :=
    congrArg (enter S P T) hx.fixed.symm
  rw [he]
  exact packet_mem S P _

include h

theorem enter_spin (T : Finset (Cell n)) (x : N Graph) :
    spin (enter S P T x) = enter S P T (Polarity.neg x) :=
  offered_spin S P h T x

theorem enter_turn (T : Finset (Cell n)) (x : N Graph) :
    turn (enter S P T x) = enter S P (Grid.Orbit.mirror T) (Reflected.reflect x) :=
  offered_mirror S P h T x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
