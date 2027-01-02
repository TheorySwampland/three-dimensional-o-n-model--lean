module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Pass

/-! An occupied exterior site cannot be forgotten by a later visit. The insertion therefore sends legal tests back to legal tests. -/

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

theorem visit_out {f : Table.Map Both} (hf : Legal X a f)
    (w : Both) (hw : ¬ w.1 ⊆ X) : N.eval _ (E.visit a i w) f = 0 := by
  rw [Bare.visit,N.eval_reindex]
  refine (congrArg _ (show N.pre (Bare.track w.1) (Bare.measurable_track w.1) f = 0 from
    Table.ext fun p => ?_)).trans (map_zero _)
  rw [N.pre_apply]
  apply hf.1
  unfold Bare.track
  split
  · exact fun h => hw ((subset_insert ..).trans h)
  exact hw

include hh ha ht hJ in
theorem Compatible.legal {f : Table.Map Both} (hf : Legal X a f) :
    Legal X b (J.testTable f) := by
  have he (p : Both) : J.testTable f p =
      damp F (b.val-a.val) p.2.val * N.eval _ (E.visit a i p) f := by
    change N.eval _ (J.run p) f = _
    rw [hJ,map_smul,_root_.smul_apply,smul_eq_mul]
  constructor
  · intro w hw
    rw [he,visit_out (E := E) i hf w hw,mul_zero]
  intro w z hw hn
  rw [he,he,← mul_assoc,← mul_assoc (Slot.price ..),price_damp,price_damp,sub_sub_cancel]
  exact hh.symmetric a ha ht i f hf w z hw hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
