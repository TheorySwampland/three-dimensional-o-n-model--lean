module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Action

/-! Pair arbitrary signed local inputs against a common measurement. Swapping sides preserves the paid value of a symmetric table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable (h : RoomFor r u u u X Y V) (a : Wide)
    (x : Space F u r X) (y : Space F u r Y)

def pair : Table.Map (Fiber F u r V) →L[ℝ] ℝ :=
  (N.eval _ (N.product x y)).comp (together h a)

theorem pair_apply (f : Table.Map (Fiber F u r V)) :
    pair h a x y f = N.eval _ (N.product x y) (together h a f) := rfl

theorem pair_glue (f : Table.Map (Fiber F u r V)) :
    pair h a x y f = N.eval _ (h.glue a x y) f := by
  rw [pair_apply,RoomFor.glue,RoomFor.fuse,N.eval_push]
  rfl

theorem pair_swap {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric a f) :
    pair h a x y f = pair h.swap a y x f := by
  rw [pair_apply,pair_apply,← N.product_swap x y,N.eval_push]
  apply congrArg (N.eval _ (N.product x y))
  refine Table.ext fun ⟨w,z⟩ => ?_
  rw [N.pull_apply,one_mul,show (w,z).swap = (z,w) from rfl]
  simpa only [view_apply,together,N.pull_apply] using view_swap h hf w z

theorem pair_dirac (z : Fiber F u r Y) (f : Table.Map (Fiber F u r V)) :
    pair h a x (N.dirac z) f = N.eval _ x (view h a z f) := rfl

theorem pair_add (x' : Space F u r X) (f : Table.Map (Fiber F u r V)) :
    pair h a (x+x') y f = pair h a x y f + pair h a x' y f := by
  simp only [pair_apply,N.eval_product,map_add,_root_.add_apply]

theorem pair_smul (c : ℝ) (f : Table.Map (Fiber F u r V)) :
    pair h a (c • x) y f = c * pair h a x y f := by
  simp only [pair_apply,N.eval_product,map_smul,_root_.smul_apply,smul_eq_mul]

theorem pair_sum {ι : Type} (t : Finset ι) (v : ι → Space F u r X)
    (f : Table.Map (Fiber F u r V)) :
    pair h a (∑ i ∈ t, v i) y f = ∑ i ∈ t, pair h a (v i) y f := by
  simp only [pair_apply,N.eval_product,map_sum,_root_.sum_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
