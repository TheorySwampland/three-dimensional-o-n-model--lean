module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Labels

/-! The gate deletes one neutral mark. The old magnetic pins partition exactly over the two continuing halves, with their original signs, regardless of the side of the new point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}

theorem no_pin (g : Gate F q) {x : Item} (hx : x.marks = 0) :
    x ≠ g.item ∧ ¬g.lower x ∧ ¬g.upper x := by
  obtain ⟨p,m,hg,_,_⟩ := g.mark
  rcases x with x|x
  · refine ⟨fun h => ?_,?_⟩
    · rw [hg] at h
      cases h
    simp only [Gate.lower,Gate.upper,hg,Flow.lowItem,Flow.highItem,Sum.map_inr,
      reduceCtorEq,and_false,not_false_eq_true,and_self]
  exact (Nat.succ_ne_zero _ hx).elim

theorem drop_sign (a : Group3) (hs : Contact.Setup F T u)
    (hw : Ready F u r X q n w) (hg : g.item ∈ nodes w) :
    polarity a.2 (g.follow none w) = polarity a.2 w := by
  have he : points (g.follow none w) = points w := by
    ext x
    rw [points,points,mem_filter,mem_filter,Gate.follow_mem hs.fit hw.buffer.legal hg]
    by_cases hx : x.marks = 0
    · obtain ⟨hl,h₁,h₂⟩ := no_pin g hx
      simp only [Gate.accepts,Gate.adds,h₁,h₂,or_self,or_false]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hl⟩,h.2⟩⟩
    simp only [hx,and_false]
  let f := fun i : Item => a.2.sign i.pin.2.2
  rw [signs a hs.fit (hw.branch hs hg none).1.1,signs a hs.fit hw.buffer.legal]
  simpa only [points,prod_filter,f] using congrArg (fun S => ∏ i ∈ S, f i) he

theorem pair_sign (a : Group3) (hs : Contact.Setup F T u)
    (hw : Ready F u r X q n w) (hg : g.item ∈ nodes w) (b : Pair F) :
    polarity a.2 (g.follow (some b) w) * polarity a.2 (g.shelf b w) =
      polarity a.2 w * pairSign F a b := by
  rw [← drop_sign a hs hw hg]
  simp only [Gate.follow,Gate.shelf]
  have ht : polarity a.2 (g.inside b w) * polarity a.2 (g.outside b w) =
      polarity a.2 (g.follow none w) * pairSign F a b := by
    rw [Gate.inside,Gate.outside,Gate.follow,unmark,polarity_join,polarity_join,polarity_join,
      pattern_sign,pattern_sign (t := F.ends.inner b.2),mul_mul_mul_comm]
    rfl
  split
  · exact ht
  exact (mul_comm ..).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
