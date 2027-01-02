module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Weighted

/-! All registered sites are occupied precisely when both disjoint sets of registered sites are occupied. The corresponding projection is again a symmetric terminal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Circuit.Board (RoomFor)
open Mark.Tree (nodes)
open scoped Classical
variable {κ I Z J B : Type} {F : Frame κ} {u r : ℝ} {X Y W : Finset Site}
    (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
local notation "Left" => State I Z F u r X
local notation "Right" => State J B F u r Y
local notation "Both" => State I Z F u r (combinedSet X Y)
open Acceleration.Start (Channel damp price_damp width_lower width_upper width_zero)
open Slot (price price_pos)
open Activation.Record.Union (tensor parallel split idle combine rate rows rows_run rows_push)
variable {η θ : Wide} {D₀ D₁ D₂ : ℝ} {k n p q : ℕ}
    (D : Record F (State I Z F u r X) η θ D₀ W)
    (E : Record F (State J B F u r Y) η θ D₁ W)
    (R : Record F (State I Z F u r (X ∪ Y)) η θ D₂ W)
set_option maxHeartbeats 400000
open Precision.Shuffle (splitAt follows coefficient series merge_zero)
variable {D E R h}
    {x : ℕ → N (State I Z F u r X)} {y : ℕ → N (State J B F u r Y)}
    {z : ℕ → N (State I Z F u r (X ∪ Y))}

open Activation.Record (part)
def filled (f : Table.Map Left) : Table.Map Left :=
  N.pull id (fun w => if tracked w = X then (1:ℝ) else 0) measurable_id
    (Measurable.ite (measurable_tracked (measurableSet_singleton _)) measurable_const
      measurable_const) zero_le_one (fun w => by split <;> norm_num) f

theorem filled_apply (f : Table.Map Left) (x : Left) :
    filled f x = (if tracked x = X then (1:ℝ) else 0) * f x :=
  N.pull_apply ..

theorem filled_symmetric {f : Table.Map Left} (hf : symmetric a f) :
    symmetric a (filled f) := by
  intro v w hv ht hw
  rw [filled_apply,filled_apply,ht,mul_left_comm,mul_left_comm (Slot.price ..),
    hf v w hv ht hw]

theorem filled_eval (μ : N Left) (f : Table.Map Left) :
    N.eval _ μ (filled f) = N.eval _ (part tracked measurable_tracked X μ) f :=
  (N.eval_push ..).symm

theorem filled_assemble (h : RoomFor r u u u X Y (X ∪ Y))
    (hd : Disjoint X Y) (v : Left) (w : Right) :
    tracked (assemble h (v,w)) = X ∪ Y ↔ tracked v = X ∧ tracked w = Y := by
  rw [tracked_assemble]
  constructor
  · intro ht
    have hv : tracked v ⊆ X := inter_subset_right
    have hw : tracked w ⊆ Y := inter_subset_right
    constructor
    · refine Subset.antisymm hv fun i hi => ?_
      have : i ∈ tracked v ∪ tracked w := ht.symm ▸ mem_union_left Y hi
      exact (mem_union.mp this).resolve_right (fun h' => disjoint_left.mp hd hi (hw h'))
    refine Subset.antisymm hw fun i hi => ?_
    have : i ∈ tracked v ∪ tracked w := ht.symm ▸ mem_union_right X hi
    exact (mem_union.mp this).resolve_left (fun h' => disjoint_left.mp hd (hv h') hi)
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
