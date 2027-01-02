module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Erase

/-! View an ordinary graph as a state with an empty private alphabet. The only price enlarged by this representation is the allowed size of the surrounding domain. -/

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

def blank (w : Thin) : WideState := (Label.start (),w)

theorem measurable_blank : Measurable
    (blank (F := F) (u := u) (r := r) (X := X)) :=
  measurable_const.prodMk measurable_id

theorem blank_unique (l : Label Empty Unit) : Label.start () = l := by
  obtain ⟨s,v⟩ := l
  have he : s = ∅ := eq_empty_of_forall_notMem fun i => Empty.elim i
  have hm : v = fun _ => () := funext fun i => Empty.elim i
  rw [he,hm]
  rfl

theorem erase_blank (w : Thin) (hw : w.1 ⊆ X) : erase (blank w) = w :=
  Prod.ext (inter_eq_left.mpr hw) rfl

def ordinary : Record F WideState η θ B V where
  graph w := w.2.2.val
  measured := measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  used _ := 0
  run a i w := N.reindex blank measurable_blank (D.visit a i (erase w))
  one := D.one
  room := D.room
  test a i f := by
    simp only [N.eval_reindex]
    exact (D.test_visit a i _).comp measurable_erase
  support _ _ _ := by
    intro f hf
    rw [show f = 0 from Table.ext (fun w => hf w (Nat.zero_le _)),map_zero]
  cost a ha hb i w :=
    (N.reindex_bound _ _ _).trans ((D.visit_bound a ha hb i (erase w)).trans
      (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr (card_le_card hv)) le_rfl)
        (pow_nonneg (zero_le_one.trans D.one) _)))

theorem ordinary_closed (hd : D.Natural) : (ordinary D hv).closed := by
  intro a b ha hab hb i w f g he
  simp only [ordinary,N.eval_reindex]
  exact marked_closed D hd a b ha hab hb i (erase w) _ _ fun p => by
    rw [N.pre_apply,N.pre_apply]
    exact he (blank p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
