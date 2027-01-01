module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Sample

/-! Forgetting the private label and lowering the width preserve the actual unmarked test. -/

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

def erased (y : N (Label.State I Z F u₀ r W)) : Space F u r W :=
  includeCell F r hu Subset.rfl
    (drop F u₀ r W hη (N.reindex Prod.snd measurable_snd y))

include hη in
theorem project_lower (v : Tape) (w : Fiber F u₀ r W) :
    damp F (b.val-η.val) w.val *
      project g η W v (⟨w.val,w.property.enlarge hu Subset.rfl⟩ : Fiber F u r W) =
      Arc.change g.protect (hu.trans (g.small.le.trans (by norm_num))) r W η b v w := by
  apply mul_left_cancel₀ (Slot.price_pos F b.val w.val).ne'
  rw [← mul_assoc,Start.price_damp,sub_sub_cancel,Arc.change_value _ _ hη]
  exact Arc.change_value g.protect (g.small.le.trans (by norm_num)) le_rfl v
    (⟨w.val,w.property.enlarge hu Subset.rfl⟩ : Fiber F u r W)

theorem unmarked (o : F.Tables) (curve : ℝ → Table.Map F.Tone) (t : ℝ)
    (y : N (Label.State I Z F u₀ r W)) :
    N.eval _ y (Arc.unmarked g.protect (hu.trans (g.small.le.trans (by norm_num))) r W
      I Z η o curve b t) =
      N.eval _ (erased η hη hu y) (project g η W (sample₀ F o η curve t)) := by
  rw [erased,includeCell,N.eval_reindex,drop,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pre_apply]
  refine (N.pre_apply Prod.snd measurable_snd _ w).trans ?_
  exact (project_lower g η hη hu (sample₀ F o η curve t) w.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
