module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Test

/-! Suppress arrivals at specified addresses, while retaining unaddressed moves of existing nodes. Suppression commutes with restriction to a smaller region. -/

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

open Activation.Route.Trace

def mask (S : Finset Site) : Table.Map (Fiber F u r V) →L[ℝ]
    Table.Map (Site × Fiber F u r V) :=
  N.pull Prod.snd (fun z => if z.1 ∈ S then 0 else 1) measurable_snd
    (measurable_const.ite (measurable_fst (S.measurableSet)) measurable_const)
    zero_le_one (by intro z; split <;> simp)

theorem mask_at (S : Finset Site) (f : Table.Map (Fiber F u r V)) (i : Site)
    (w : Fiber F u r V) :
    mask S f (i,w) = if i ∈ S then 0 else f w := by
  rw [mask,N.pull_apply]
  by_cases hi : i ∈ S <;> simp [hi]

theorem mask_symmetric (S : Finset Site)
    {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric a f) :
    Component.Symmetric a (mask S f) := by
  intro i w z hw hz he
  rw [Component.paid,dite_eq_left hw,Component.paid,dite_eq_left hz,mask_at,mask_at]
  split
  · rw [mul_zero,mul_zero]
  exact hf ⟨w,hw⟩ ⟨z,hz⟩ he

def within (hx : X ⊆ V) :=
  N.pre (enlarge (F := F) (u := u) (r := r) hx) (measurable_enlarge hx)

theorem within_at (hx : X ⊆ V) (f : Table.Map (Fiber F u r V)) (w : Fiber F u r X) :
    within hx f w = f (enlarge hx w) := N.pre_apply ..

theorem within_symmetric (hx : X ⊆ V)
    {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric a f) :
    Stack.Symmetric a (within hx f) := by
  intro w z he
  rw [within_at,within_at]
  exact hf (enlarge hx w) (enlarge hx z) he

theorem mask_link (hx : X ⊆ V) (i j : Site) (h : j ∉ V \ X)
    {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric a f) :
    Component.Diamond.Linked F u r X V Component.emptyGraph 1
      (Component.paid a (untag (within hx f)) i) (Component.paid a (mask (V \ X) f) j) := by
  intro w z hw hz he
  rw [Component.empty_nodes,union_empty] at he
  rw [Component.paid,dite_eq_left hz,Component.paid,dite_eq_left hw,mask_at,ite_eq_right h,
    untag,N.pre_apply,one_mul,within_at]
  exact hf ⟨z,hz⟩ (enlarge hx ⟨w,hw⟩) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
