module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Schedule

/-! The same terminal graph is retained when either a scalar derivative or an insertion occupies the next degree. -/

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
variable {h E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}
open Acceleration.Start (width width_step width_zero)

variable {D}
    (he : Compatible h D E)
    (hx : X.card ≤ n) (hv : V.card ≤ n) (hk : k < n)
    (h₀ : Accord h (width D.room n k) P (drop F v r Y (width_upper D.room n k) S) Q)

include hx hv hk h₀ in
theorem next_pass :
    Accord h (width D.room n (k+1)) (((marked D).operation n).relax k P)
      (drop F v r Y (width_upper D.room n (k+1)) S)
      (((marked E).operation n).relax k Q) := by
  rw [paid_pass D hx hk,paid_pass E hv hk]
  have hp := h₀.pass (falling D.room hk)
  rw [drop_trans] at hp
  exact hp

include he hx hv hk h₀ in
theorem next_insert (i : ℕ) :
    Accord h (width D.room n (k+1)) (((marked D).operation n).insert k i P)
      (drop F v r Y (width_upper D.room n (k+1)) S)
      (((marked E).operation n).insert k i Q) := by
  rw [paid_channel D hx hk,paid_channel E hv hk]
  have hp := he.insert (width_lower D.room n (k+1)) (width_upper D.room n (k+1)) i
    (paid_run D hx hk i) (paid_run E hv hk i) (falling D.room hk) h₀
  rw [drop_trans] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
