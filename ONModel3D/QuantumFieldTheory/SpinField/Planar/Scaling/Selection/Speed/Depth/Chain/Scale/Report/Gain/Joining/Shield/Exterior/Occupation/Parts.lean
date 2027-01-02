module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Screen

/-! A single address is either suppressed, or it appears in exactly one of the one-site increments. -/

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
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {δ : ℝ}
    {U A : Finset Site} {D : Program F u r η θ B}
    {f : Table.Map (Fiber F u r V)}

theorem eval_mask (j : Site) (w : Fiber F u r V) (S : Finset Site) (f : Table.Map (Fiber F u r V)) :
    Table.eval (j,w) (mask S f) = if j ∈ S then 0 else f w := mask_at ..

theorem parts (S : Finset Site) (f : Table.Map (Fiber F u r V)) :
    untag f = mask S f + ∑ i ∈ S, (mask (S.erase i) f - mask S f) := by
  refine Table.ext fun z => ?_
  rcases z with ⟨j,w⟩
  change Table.eval (j,w) (untag f) = Table.eval (j,w)
    (mask S f + ∑ i ∈ S, (mask (S.erase i) f - mask S f))
  rw [map_add,map_sum,Table.eval_apply,untag,N.pre_apply]
  change f w = _
  by_cases hj : j ∈ S
  · rw [sum_eq_single_of_mem j hj]
    · rw [map_sub,eval_mask,eval_mask,ite_eq_left hj,ite_eq_right (notMem_erase _ _),
        sub_zero,zero_add]
    intro i _ hi
    rw [map_sub,eval_mask,eval_mask,ite_eq_left (mem_erase.mpr ⟨hi.symm,hj⟩),
      ite_eq_left hj,sub_self]
  rw [sum_eq_zero,add_zero,eval_mask,ite_eq_right hj]
  intro i _
  rw [map_sub,eval_mask,eval_mask,ite_eq_right (show j ∉ S.erase i from fun h => hj (mem_erase.mp h).2),
    ite_eq_right hj,sub_self]

theorem run_plain (P : Bare F u r V η θ B) (a : Wide) (m : ℕ)
    (w : Fiber F u r V) (f : Table.Map (Fiber F u r V)) :
    N.eval _ ((plain P).run a m w) f = N.eval _ (P.run a m w) (untag f) := by
  change N.eval _ (N.reindex Prod.snd measurable_snd (P.run a m w)) f = _
  rw [N.eval_reindex]
  rfl

theorem within_congr {Z : Finset Site} (hx : X ⊆ U) (hy : X ⊆ Z)
    (P : ∀ V, Table.Map (Fiber F u r V)) (he : U = Z) :
    within hx (P U) = within hy (P Z) := by subst Z; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
