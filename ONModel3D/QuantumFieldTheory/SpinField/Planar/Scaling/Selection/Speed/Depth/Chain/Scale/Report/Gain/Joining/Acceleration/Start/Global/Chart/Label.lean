module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Program

/-! Tag the same physical column for different registered observations. Both width relaxation and removal of the label commute with this operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

def plain : Activation.Label Unit Unit := Activation.Label.start ()

def tag (s : Activation.Label I Z) : N V →L[ℝ] N W :=
  N.reindex (Prod.mk s) (measurable_const.prodMk measurable_id)

theorem tag_norm (s : Activation.Label I Z) (x : N V) : ‖tag s x‖ ≤ ‖x‖ :=
  ((tag s).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (N.norm_reindex_le _ _))

def down (a θ : Wide) : N V →L[ℝ] N V :=
  N.push id (fun g => Surface.relax a θ (plain,g)) measurable_id
    ((Surface.relax_measurable a θ).comp (measurable_const.prodMk measurable_id))
    zero_le_one (fun g => Surface.relax_le a θ (plain,g))

theorem tag_down (s : Activation.Label I Z) (a θ : Wide) (x : N V) :
    tag s (down a θ x) = lower a θ (tag s x) := by
  apply N.ext
  intro f
  rw [tag,down,lower,N.eval_reindex,N.eval_push,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pre_apply,N.pull_apply,id_eq,Surface.relax]

theorem erase_tag (s : Activation.Label I Z) (ha : M.loss ≤ a.val) (x : N V) :
    erase M n a ha (tag s x) = erase M n a ha (tag plain x) := by
  apply N.ext
  intro f
  simp only [tag,Pressure.Convolution.Raw.Surface.erase,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pre_apply,N.pull_apply,Surface.relax]

theorem erase_lower (s : Activation.Label I Z) (ha : M.loss ≤ a.val) (h : a.val ≤ θ.val)
    (x : N V) :
    erase M n a ha (lower a θ (tag s x)) =
      erase M n θ (ha.trans h) (tag plain x) := by
  rw [← tag_down,erase_tag s ha,tag_down]
  let l := Pressure.Convolution.Raw.Surface.lower ha
  apply N.ext
  intro f
  simp only [Pressure.Convolution.Raw.Surface.erase,lower,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq]
  apply mul_left_cancel₀ (Surface.charge_pos θ w).ne'
  rw [← mul_assoc,lower_price h,← mul_assoc,lower_price (a := l) ha,← mul_assoc,
    lower_price (a := Pressure.Convolution.Raw.Surface.lower (ha.trans h)) (ha.trans h)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
