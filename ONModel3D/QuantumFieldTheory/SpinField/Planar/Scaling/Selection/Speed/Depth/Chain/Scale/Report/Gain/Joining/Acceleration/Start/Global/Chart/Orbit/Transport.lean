module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Action

/-! Descending the width is compatible with both involutions, as is forgetting the entire chart after that descent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit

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

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

open Pressure.Grid.Symmetry (polarity_eq polarity_join polarity_square)
open Pressure.Convolution (reversal reversal_project reversal_lift)
open Pressure.Grid.Orbit (mirror mirror_twice mirror_card)
variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R S : Rows M n} {T : ℕ → Table.Map (Surface.Chart M n)}

theorem spin_bound (x : N V) : ‖spin M n x‖ ≤ ‖x‖ := by
  refine ((spin M n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact N.norm_push_le _ _ _ _ _ _

theorem turn_bound (x : N V) : ‖turn M n x‖ ≤ ‖x‖ :=
  N.reindex_bound _ _ _

theorem down_spin (a θ : Wide) (x : N V) :
    down a θ (spin M n x) = spin M n (down a θ x) := by
  apply N.ext
  intro T
  simp only [spin,down,N.eval_push]
  exact congrArg (N.eval _ x) (Table.ext fun g => by
    simp only [N.pull_apply,id_eq,mul_left_comm])

theorem down_turn (a θ : Wide) (x : N V) :
    down a θ (turn M n x) = turn M n (down a θ x) := by
  apply N.ext
  intro T
  simp only [down,turn,N.eval_push,N.eval_reindex]
  exact congrArg (N.eval _ x) (Table.ext fun g => by
    simp only [N.pull_apply,N.pre_apply,id_eq,reverse_relax])

theorem untag_spin (hθ : M.loss ≤ θ.val) (x : N V) :
    untag hθ (spin M n x) = neg (untag hθ x) := by
  apply N.ext
  intro T
  simp only [untag,Pressure.Convolution.Raw.Surface.erase,neg,tag,spin,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pull_apply,N.pre_apply,id_eq,Function.comp_apply,parity]
  exact mul_left_comm _ _ _

theorem untag_turn (hθ : M.loss ≤ θ.val) (x : N V) :
    untag hθ (turn M n x) = reflect (untag hθ x) := by
  apply N.ext
  intro T
  simp only [untag,Pressure.Convolution.Raw.Surface.erase,reflect,tag,turn,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pull_apply,N.pre_apply,reverse_relax]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
