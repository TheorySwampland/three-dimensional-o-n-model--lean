module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Restricted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Label

/-! Neither a change of the cell origin nor a new marked shell
changes the internal sign. This applies to all normal inputs,
including those outside the registered support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity push)
open Slot (Mass)
open Mixed (Graph)
open Registration (Model)
open Letter.Period.Magnetic (N)
open Projection.Carrier (Common)
open Atlas (Cell)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {u : ℝ} {n : ℕ}


open Letter.Period.Magnetic
open QFTInfra.Foundation (Point)
open Acceleration
open Registration

theorem sign_shift (q : Point 2) (w : Slot.Local F' u) :
    polarity negative (Shift.label q w).val = polarity negative w.val := by
  change polarity negative (Shift.image q w) = _
  unfold Shift.image
  split
  · rw [polarity,polarity]
    refine Finset.prod_congr (show _ = (Finset.univ : Finset (Fin w.val.1)) from rfl)
      fun i _ => ?_
    change (if (Placement.shift q (w.val.2 i)).marks = 0 then
      negative.sign (Placement.shift q (w.val.2 i)).pin.2.2 else 1) = _
    rw [Placement.marks_shift]
    rfl
  rfl

theorem shift_sign (q : Point 2) (y : Mass F' u) :
    push negative (Shift.move q y) = Shift.move q (push negative y) := by
  apply N.ext
  intro L
  rw [Shift.move,Mark.Orbit.eval_push,N.eval_reindex,N.eval_reindex,Mark.Orbit.eval_push]
  refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
  rw [N.pre_apply,Mark.Orbit.pull_at,Mark.Orbit.pull_at,Coordinate.turn_neg,
    Coordinate.turn_neg,N.pre_apply,sign_shift]

variable {I J : Type} {M : Model F} {p : I → Atlas.Space} {q : J → Atlas.Space}
    {i : I} {j : J} {s r τ : ℝ} {a : Critical.Spacing}

theorem direct_sign (c : Arm.Conditions M τ)
    (h : Arm.Step M (p i) (q j) s r a n) (y : N Graph) :
    let R := Arm.direct (u := p) (q := q) (x := i) (y := j) c h
    Polarity.neg (R y) = R (Polarity.neg y) := by
  dsimp only
  rw [Arm.direct,_root_.smul_apply,map_smul,_root_.smul_apply]
  refine congrArg (((τ⁻¹)^(n+1)) • ·) ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Arm.applyTo,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Polarity.restrict_neg]
  apply N.ext
  intro L
  simp only [Arm.advance,Model.forget,Polarity.neg,Polarity.restricted,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ (M.restrict p s {i} y)) (Table.ext fun g => ?_)
  simp only [N.pull_apply,N.pre_apply,id_eq,Function.comp_apply,Arm.target,Unroll.sign_grow]
  rw [mul_left_comm]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
