module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reading

/-! Forget which sites have been visited without modifying any graph, insertion weight or price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)


variable {a b : Wide}
open Joining.Translation.Reversal.Origin (onChart)
set_option maxHeartbeats 1100000

def plain : Record F (Fiber F u r X) η θ B X where
  graph := Subtype.val
  measured := measurable_subtypeVal
  used _ := 0
  run a i w := N.reindex Prod.snd measurable_snd (D.run a i w)
  one := D.one
  room := D.room
  test a i f := D.test a i (N.pre Prod.snd measurable_snd f)
  support a i w f hf := by
    have he : f = 0 := Table.ext fun z => hf z (Nat.zero_le _)
    rw [he,map_zero]
  cost a ha hb i w := (N.reindex_bound _ _ _).trans (D.cost a ha hb i w)

theorem plain_visit (a : Wide) (i : ℕ) (w : Mark F u r X)
    (f : Table.Map (Fiber F u r X)) :
    N.eval _ ((marked D).run a i w) (N.pre Prod.snd measurable_snd f) =
      N.eval _ ((plain D).run a i w.2) f := by
  change N.eval _ (D.visit a i w) _ = N.eval _ (N.reindex Prod.snd measurable_snd
    (D.run a i w.2)) f
  rw [Bare.visit,N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ (D.run a i w.2)) (Table.ext fun z => ?_)
  rw [N.pre_apply,N.pre_apply,N.pre_apply]
  rfl

theorem plain_closed (hd : D.Natural) : (plain D).closed := by
  intro a b ha hab hb i w f g he
  have h : ∀ z : Mark F u r X,
      Acceleration.Start.damp F (b.val-a.val) ((marked D).graph z) *
      N.pre Prod.snd measurable_snd f z = N.pre Prod.snd measurable_snd g z := by
    intro z
    rw [N.pre_apply,N.pre_apply]
    exact he z.2
  have hz := marked_closed D hd a b ha hab hb i (∅,w) _ _ h
  rw [plain_visit,plain_visit] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
