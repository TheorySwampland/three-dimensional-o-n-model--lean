module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Output

/-! Filter for the exact final support and read the full passive word at the terminal width. -/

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
    (h : RoomFor r u v u X Y V) (D : Bare F u r X η θ B) (E : Bare F u r V η θ C)
local notation "Active" => Mark F u r X
local notation "Fixed" => Fiber F v r Y
local notation "Both" => Mark F u r V
set_option maxHeartbeats 500000
open Acceleration.Start (drop damp_bound measurable_damp)
open Shield.Frontier.Letter.Activation.Record.Union (tensor tensor_product)

open Acceleration.Start (width width_step width_zero)
open Precision.Shuffle (advance splitAt)
variable {h D E} {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (he : Compatible h D E) (h₀ : ∀ l, Accord h θ (P l) S (Q l))

include he h₀ in
theorem Compatible.reverse (hd : D.Natural) (hr : E.Natural) (n : ℕ) :
    Accord h η ((marked D).reverse P n) (drop F v r Y D.room.le S)
      ((marked E).reverse Q n) := by
  simp only [Record.reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,one_pow,one_smul]
  refine Accord.sum fun l _ => Accord.sum fun k hk => Accord.smul ?_ _
  have := mem_range.mp hk
  exact he.exit h₀ hd hr (by omega : k ≤ n) _ _

theorem Accord.project {P : N Active} {Q : N Both} {S : Space F v r Y}
    (e : Accord h a P S Q) :
    Direct.Stack.Same a (Passive.project X Q) (h.glue a (Precision.Seed.project F u r X P) S) := by
  intro f hf
  refine (N.eval_push ..).trans ((e _ (legal_final hf)).trans ?_)
  rw [RoomFor.glue,RoomFor.fuse,N.eval_push,
    N.eval_product,N.eval_product,Precision.Seed.project,N.eval_push]
  refine congrArg (N.eval _ P) (Table.ext fun x => ?_)
  rw [N.average_apply,N.pull_apply,N.average_apply,← smul_eq_mul,← map_smul]
  refine congrArg (N.eval _ S) (Table.ext fun y => ?_)
  have hs (c : ℝ) (g : Table.Map Fixed) : (c • g) y = c * g y := rfl
  rw [N.slice_apply,dual_apply,finalTest,N.pull_apply,hs,N.slice_apply,N.pull_apply,
    mul_left_comm]
  rfl

include he h₀ in
theorem Compatible.project_reverse (hd : D.Natural) (hr : E.Natural) (n : ℕ) :
    Direct.Stack.Same η (project X ((marked E).reverse Q n))
      (h.glue η (Precision.Seed.project F u r X ((marked D).reverse P n))
        (drop F v r Y D.room.le S)) :=
  (he.reverse h₀ hd hr n).project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
