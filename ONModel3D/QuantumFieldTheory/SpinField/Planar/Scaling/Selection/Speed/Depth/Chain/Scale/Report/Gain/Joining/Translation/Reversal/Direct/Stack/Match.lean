module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality

/-! Match the measured full-volume graph to the exact tensor product of the separated active pieces. -/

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


open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Final.Frozen (Row)
open Acceleration.Start (drop damp includeCell)
variable {I Z : Type} {b : Wide} {W : Finset Site} {u₀ : ℝ}
    (hη : η.val ≤ b.val) (hu : u₀ ≤ u)
    (x : Row F u r) (hX : Register.support T ⊆ W)

local notation "sample₀" => Start.Transfer.RealArc.sample

def product : Space F u r (Register.support T) :=
  (layout g h).product η g.protect g.small (fun i => x (site h i))

theorem include_read (v : Tape) :
    N.eval _ (includeCell F r le_rfl hX (product g η h x)) (project g η W v) =
      read g η h v x := by
  rw [includeCell,N.eval_reindex]
  change N.eval _ (product g η h x) _ = N.eval _ (product g η h x) (project g η _ v)
  refine congrArg (N.eval _ (product g η h x)) (Table.ext fun w => ?_)
  rw [N.pre_apply,project,project,Arc.change,Arc.change,N.pull_apply,N.pull_apply]
  rfl

theorem recorded (o : F.Tables) (curve : ℝ → Table.Map F.Tone) (t : ℝ)
    (y : N (Label.State I Z F u₀ r W))
    (hy : Same η (erased η hη hu y) (includeCell F r le_rfl hX (product g η h x)))
    (hs : Symmetric η (project g η W (sample₀ F o η curve t))) :
    N.eval _ y (Arc.unmarked g.protect (hu.trans (g.small.le.trans (by norm_num))) r W
      I Z η o curve b t) = read g η h (sample₀ F o η curve t) x := by
  rw [unmarked g η hη hu,hy _ hs,include_read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
