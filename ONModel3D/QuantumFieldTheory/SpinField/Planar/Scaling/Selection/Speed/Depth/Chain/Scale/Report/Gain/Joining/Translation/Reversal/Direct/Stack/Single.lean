module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Unary

/-! A single connected input is measured in its own coordinates. The arbitrary packet enumeration has no effect on this reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Shield.Final.Frozen (Row points)
open Shield.Final.Frozen
open Acceleration.Start (includeCell)
open Precision.Count (Connected)

theorem single_packet (hx : Connected H X) : Packet H {X} where
  connected _ hy := (mem_singleton.mp hy).symm ▸ hx
  apart _ hy _ hz hn := (hn ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim

theorem combined_single (hx : Connected H X) (w : ∀ X, Fiber F u r X) :
    combined (single_packet hx) w = (w X).val := by
  have one {n : ℕ} (hn : n = 1) (y : Fin n → Flow.Family)
      (hy : ∀ i, y i = (w X).val) : stack y = (w X).val := by
    subst n
    exact (Support.stack_one y).trans (hy 0)
  refine one (card_singleton _) _ (fun i => ?_)
  exact congrArg (fun Z => (w Z).val) (mem_singleton.mp ((single_packet hx).enumerate i).property)

theorem read_single (hx : Connected H X) (v : Tape) (x : Row F u r) :
    read g η (single_packet hx) v x = N.eval _ (x X) (project g η X v) := by
  let k := fun y : Row F u r => N.eval _ (y X) (project g η X v)
  have hk : Shield.Final.Frozen.Test {X} k := by
    refine ⟨fun y z he => ?_,fun y Z hZ => ?_⟩
    · exact congrArg (fun p => N.eval _ p (project g η X v)) (he X (mem_singleton_self X))
    rw [mem_singleton] at hZ
    subst Z
    exact ⟨project g η X v,fun p => by simp only [k,Function.update_self]⟩
  refine congrFun (Shield.Final.Frozen.Test.ext η (realized g η (single_packet hx) v).test hk ?_) x
  intro w
  rw [read_points,combined_single hx]
  exact (project_point g η (w X) v).symm

theorem extend_single {U : Finset Site} (hx : X ⊆ U) (v : Tape) (x : Space F u r X) :
    N.eval _ (includeCell F r le_rfl hx x) (project g η U v) =
      N.eval _ x (project g η X v) := by
  rw [includeCell,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,project,project,Shield.Frontier.Letter.Activation.Record.Arc.change,
    Shield.Frontier.Letter.Activation.Record.Arc.change,N.pull_apply,N.pull_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
