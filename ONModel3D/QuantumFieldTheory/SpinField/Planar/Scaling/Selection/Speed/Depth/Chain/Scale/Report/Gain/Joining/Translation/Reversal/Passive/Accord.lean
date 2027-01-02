module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Step

/-! Agreement on all admissible tests is linear in the active graph distribution and remains valid under every finite sum of histories. -/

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

def Accord (h : RoomFor r u v u X Y V) (a : Wide) (P : N Active)
    (S : Space F v r Y) (Q : N Both) : Prop :=
  ∀ f, Legal X a f → N.eval _ Q f = N.eval _ (N.product P S) (dual h a f)

variable {h D E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}

theorem Accord.zero : Accord h a (0 : N Active) S 0 := by
  intro f _
  rw [map_zero,_root_.zero_apply,map_zero,_root_.zero_apply,map_zero,_root_.zero_apply]

theorem Accord.add (x : Accord h a P S Q) (y : Accord h a P' S Q') :
    Accord h a (P+P') S (Q+Q') := by
  intro f hf
  rw [map_add,_root_.add_apply,map_add,_root_.add_apply,map_add,_root_.add_apply,x f hf,y f hf]

theorem Accord.smul (x : Accord h a P S Q) (c : ℝ) :
    Accord h a (c • P) S (c • Q) := by
  intro f hf
  rw [map_smul,_root_.smul_apply,map_smul,_root_.smul_apply,map_smul,_root_.smul_apply,x f hf]

theorem Accord.sum {ι : Type} {s : Finset ι} {P : ι → N Active} {Q : ι → N Both}
    (x : ∀ e ∈ s, Accord h a (P e) S (Q e)) :
    Accord h a (∑ e ∈ s, P e) S (∑ e ∈ s, Q e) := by
  intro f hf
  rw [map_sum,_root_.sum_apply,map_sum,_root_.sum_apply,map_sum,_root_.sum_apply]
  exact sum_congr rfl fun i hi => x i hi f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
