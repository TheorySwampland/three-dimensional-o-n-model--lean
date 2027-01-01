module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Stage

/-! Use the dedicated linear map on an isolated cell and the weighted graph push on every other isolated support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Real (exp)
open Acceleration.Scalar

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c D B : ℝ} {i : Finset (Cell (n*b))}

namespace Stage
variable (w : Stage M E U n b ha c D B)

def aloneOp (i : Finset (Cell (n*b))) : Common E →L[ℝ] Common E :=
  if hi : (contact (n*b) A ha).Connected i then
    if i.card = 1 then w.point (w.anchor i hi.1)
    else assign (alone_route w.positive w.anchor i) w.width w.scale hi w.threshold w.room
      w.S (w.P (w.target {.inl i}))
  else 0

theorem alone_bound (hi : (contact (n*b) A ha).Connected i) :
    ‖w.aloneOp i‖ ≤ D * (B * exp (M.toll A * i.card) * 2) := by
  rw [aloneOp,dite_eq_left hi]
  split
  next hc =>
    rw [hc,Nat.cast_one,mul_one]
    exact w.unit _
  exact assign_fee w.width w.scale w.positive w.threshold w.room w.S _ w.anchor hi
    (w.cost _) w.slope

theorem point_eq (x : Cell (n*b)) : w.aloneOp {x} = w.point x := by
  have hi : (contact (n*b) A ha).Connected {x} := Geometry.single _
  rw [aloneOp,dite_eq_left hi,ite_eq_left (card_singleton x)]
  exact congrArg w.point (mem_singleton.mp (w.anchor _ hi.1).property)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
