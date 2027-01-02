module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Slice

/-! Project to visits contained in a fixed set of cells. This projection preserves the exact support slice and commutes with all changes of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

variable (A : Finset I)

theorem contained_measurable : MeasurableSet {w : W | w.1.seen ⊆ A} :=
  measurable_fst (show MeasurableSet {y : Activation.Label I Z | y.seen ⊆ A} from trivial)

def gate : N W →L[ℝ] N W :=
  N.push id (fun w => if w.1.seen ⊆ A then (1:ℝ) else 0)
    measurable_id (Measurable.ite (contained_measurable A) measurable_const measurable_const)
    zero_le_one (fun _ => by split <;> norm_num)

theorem gate_dirac (w : W) :
    gate A (N.dirac w) = if w.1.seen ⊆ A then N.dirac w else 0 := by
  rw [gate,N.push_dirac,id_eq]
  split <;> simp

theorem gate_lower (a b : Wide) (x : N W) :
    gate A (lower a b x) = lower a b (gate A x) := by
  apply N.ext
  intro f
  simp only [gate,lower,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq]
  exact mul_left_comm _ _ _

theorem slice_gate (x : N W) : slice A (gate A x) = slice A x := by
  apply N.ext
  intro f
  simp only [slice,gate,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  by_cases hw : w.1.seen = A
  · simp only [N.pull_apply,id_eq,hw,Finset.Subset.refl,ite_true,one_mul]
  simp only [N.pull_apply,id_eq,ite_eq_right hw,zero_mul,mul_zero]

theorem gate_fixed (x : N W) (S : Finset I) (hx : ∀ f : Table.Map W,
    (∀ w, w.1.seen = S → f w = 0) → N.eval _ x f = 0) :
    gate A x = if S ⊆ A then x else 0 := by
  apply N.ext
  intro f
  rw [gate,N.eval_push]
  split
  · next h =>
    rw [← sub_eq_zero,← map_sub]
    refine hx _ fun w hw => ?_
    rw [← Table.eval_apply w,map_sub,Table.eval_apply,Table.eval_apply,N.pull_apply,id_eq,hw,ite_eq_left h,one_mul,sub_self]
  next h =>
    rw [map_zero,_root_.zero_apply]
    refine hx _ fun w hw => ?_
    rw [N.pull_apply,id_eq,hw,ite_eq_right h,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
