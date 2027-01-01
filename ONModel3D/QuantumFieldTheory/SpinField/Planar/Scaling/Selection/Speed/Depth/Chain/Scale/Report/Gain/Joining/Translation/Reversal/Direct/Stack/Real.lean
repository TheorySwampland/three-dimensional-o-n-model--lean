module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Row

/-! The real packet is tested in every input. At point measures it reads exactly one stacked family. -/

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

open Acceleration.Scalar (Hull embed test test_norm test_embed)
open Shield.Frontier.Letter.Activation.Record
open Real (exp)

open Shield.Final.Frozen (Row points Realized)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)

def value (v : Tape) : ContinuousMultilinearMap ℝ (fun i => Space F u r (site h i)) ℝ :=
  ((N.eval _).flip (project g η (support T) v)).compContinuousMultilinearMap
    ((layout g h).product η g.protect g.small)

def read (v : Tape) (x : Row F u r) :=
  value g η h v (fun i => x (site h i))

theorem realized (v : Tape) : Realized T (read g η h v) := by
  refine ⟨h.enumerate,value g η h v,?_,fun _ => rfl⟩
  intro x i
  have ht : Tested ((N.eval _).flip (project g η (support T) v)) := ⟨_,fun _ => rfl⟩
  exact Turn.tested_slot (layout g h) η g.protect g.small ht x i

def combined (w : ∀ X, Fiber F u r X) :=
  stack (fun i => (w (site h i)).val)

include g in
theorem combined_carrier (w : ∀ X, Fiber F u r X) :
    Support.Carrier F u r (support T) (combined h w) := by
  let x := fun i => w (site h i)
  rw [show combined h w = ((layout g h).assemble x).val from (assemble g h x).symm]
  exact ((layout g h).assemble x).property

theorem read_points (v : Tape) (w : ∀ X, Fiber F u r X) :
    read g η h v (points η w) =
      F.diagram.level η (combined h w) * v (combined h w) := by
  let x := fun i => w (site h i)
  change N.eval _ ((layout g h).product η g.protect g.small
    (fun i => Support.point η (x i))) (project g η (support T) v) = _
  rw [Support.Layout.product_point,project_point,assemble]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
