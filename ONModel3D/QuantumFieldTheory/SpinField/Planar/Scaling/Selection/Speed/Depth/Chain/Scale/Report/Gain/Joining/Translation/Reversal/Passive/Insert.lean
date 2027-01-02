module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Visit

/-! A single geometric compatibility at the inserted width suffices for the complete signed channel. -/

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
variable {h D E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}
variable {L₀ J₀ : ℝ} {L : Channel (Mark F u r X) (Mark F u r X) L₀}
    {J : Channel (Mark F u r V) (Mark F u r V) J₀}
    (hh : Compatible h D E) (ha : η.val ≤ a.val) (ht : a.val ≤ θ.val) (i : ℕ)
    (hL : ∀ x, L.run x = damp F (b.val-a.val) x.2.val • D.visit a i x)
    (hJ : ∀ x, J.run x = damp F (b.val-a.val) x.2.val • E.visit a i x)

include hh ha ht hL hJ in
theorem Compatible.insert (hab : a.val ≤ b.val) (he : Accord h b P S Q) :
    Accord h a (L.push P) (drop F v r Y hab S) (J.push Q) := by
  refine Accord.transition h hab L J (fun _ hf => hh.legal ha ht i hJ hf) ?_ he
  intro f hf x y
  rw [hJ,hL]
  simp only [lower,map_smul,_root_.smul_apply,smul_eq_mul]
  rw [← mul_assoc,damp_factor h a b]
  rw [mul_assoc _ (RoomFor.factor a _) _,hh.adjacent a ha ht i f hf x y]
  simp only [mul_assoc]
  exact mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
