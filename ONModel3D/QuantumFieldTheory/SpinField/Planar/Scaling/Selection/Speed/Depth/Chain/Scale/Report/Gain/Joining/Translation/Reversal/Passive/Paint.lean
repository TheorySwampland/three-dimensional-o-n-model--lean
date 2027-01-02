module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Assemble

/-! Attach the empty observer and discard invalid registers. Pulling a symmetric reading back through this map gives precisely the legal reading on the bare space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}

open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Route.Trace (State tracked measurable_tracked erase measurable_erase)
variable (D : Bare F u r X η θ B) (hv : X ⊆ V)
local notation "Thin" => Mark F u r X
local notation "WideState" => State Empty Unit F u r X
set_option maxHeartbeats 500000
open Shield.Frontier.Letter.Activation.Route
open Shield.Frontier.Letter.Activation.Record (Scope Equivalent)
open Shield.Frontier.Letter.Activation.Route.Trace (symmetric)

def valid (w : Thin) : ℝ := if w.1 ⊆ X then 1 else 0

theorem measurable_valid : Measurable
    (valid (F := F) (u := u) (r := r) (X := X)) :=
  Measurable.ite (measurable_fst (Set.to_countable {s : Finset Site | s ⊆ X}).measurableSet)
    measurable_const measurable_const

theorem valid_le (w : Thin) : |valid w| ≤ 1 := by
  unfold valid
  split <;> norm_num

def paint : N Thin →L[ℝ] N WideState :=
  N.push blank valid measurable_blank measurable_valid zero_le_one valid_le

def narrow (f : Table.Map WideState) : Table.Map Thin :=
  N.pull blank valid measurable_blank measurable_valid zero_le_one valid_le f

theorem narrow_apply (f : Table.Map WideState) (w : Thin) :
    narrow f w = (if w.1 ⊆ X then (1:ℝ) else 0) * f (blank w) := N.pull_apply ..

theorem paint_eval (P : N Thin) (f : Table.Map WideState) :
    N.eval _ (paint P) f = N.eval _ P (narrow f) := N.eval_push ..

theorem legal_narrow {f : Table.Map WideState} (hf : Trace.symmetric a f) :
    Legal X a (narrow f) := by
  constructor
  · intro w hw
    rw [narrow_apply,ite_eq_right hw,zero_mul]
  intro x y ht hn
  rw [narrow_apply,narrow_apply,ht,mul_left_comm,mul_left_comm (Slot.price ..)]
  refine congrArg (_ * ·) (hf (blank x) (blank y) rfl ?_ hn)
  exact congrArg (· ∩ X) ht

theorem erase_le (w : WideState) : (erase w).1 ⊆ X := inter_subset_right

theorem paint_point (w : WideState) :
    paint (N.dirac (erase w)) = N.dirac (blank (erase w)) := by
  rw [paint,N.push_dirac,valid,ite_eq_left (erase_le w),one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
