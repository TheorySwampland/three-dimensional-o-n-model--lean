module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Order

/-! The exact active test is preserved through each derivative recursion, including all scalar Taylor degrees. -/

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

theorem first_drop (D : Bare F u r X η θ B) (n : ℕ) (S : Space F v r Y) :
    drop F v r Y (width_upper D.room n 0) S = S := by
  have aux (a : Wide) (ha : a.val ≤ θ.val) (e : a = θ) :
      drop F v r Y ha S = S := by
    subst a
    exact drop_same _ _
  exact aux _ _ (width_zero ..)

include he h₀ in
theorem Compatible.history (hx : X.card ≤ n) (hv : V.card ≤ n)
    (hk : k ≤ n) (l j : ℕ) :
    Accord h (width D.room n k) ((marked D).history P n l k j)
      (drop F v r Y (width_upper D.room n k) S) ((marked E).history Q n l k j) := by
  induction k generalizing j with
  | zero =>
    rw [first_drop D,width_zero,Record.history,Record.history]
    dsimp only
    split
    · exact h₀ l
    exact Accord.zero
  | succ k ih =>
    rw [Record.history,Record.history,Precision.Shuffle.advance,Precision.Shuffle.advance]
    unfold Precision.Shuffle.splitAt
    refine Accord.add ((next_pass hx hv hk (ih (by omega) _)).smul _)
      (Accord.sum fun i _ => ?_)
    exact next_insert he hx hv hk (ih (by omega) _) i

include he h₀ in
theorem Compatible.exit (hd : D.Natural) (hr : E.Natural)
    (hk : k ≤ n) (l j : ℕ) :
    Accord h η ((marked D).exit n k ((marked D).history P n l k j))
      (drop F v r Y D.room.le S) ((marked E).exit n k ((marked E).history Q n l k j)) := by
  let m := n+X.card+V.card
  have hm : n ≤ m := by unfold m; omega
  have hx : X.card ≤ m := by unfold m; omega
  have hv : V.card ≤ m := by unfold m; omega
  rw [← (marked D).exit_history P (marked_closed D hd) hm hk,
    ← (marked E).exit_history Q (marked_closed E hr) hm hk,paid_exit D hx,paid_exit E hv]
  have ht := (he.history h₀ hx hv (hk.trans hm) l j).pass (width_lower D.room m k)
  rw [drop_trans] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
