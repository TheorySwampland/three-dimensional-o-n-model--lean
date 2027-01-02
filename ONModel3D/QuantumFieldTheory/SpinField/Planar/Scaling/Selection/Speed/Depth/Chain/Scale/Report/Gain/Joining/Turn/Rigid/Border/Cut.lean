module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Cap

/-! Cutting a specified protected mark changes only the two fragments of that mark. Every ordinary point occurs on exactly one of the two pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {R : Rigid} {γ : Group3} {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000

theorem unmark_points (hf : Fit G) (hw : Legal G.protect G.ratio.val w.2)
    {m : ℕ} (hm : IsMark w m) :
    points (unmark G.ratio.val G.ratio.property (markSphere G.ratio w m) w) = points w := by
  obtain ⟨j,hc⟩ := Room.cut_at hf hw hm
  ext y
  rw [points,points,mem_filter,mem_filter]
  by_cases hp : y.marks = 0
  · rw [and_iff_left hp,and_iff_left hp,unmark,nodes_join,mem_union,
      mem_nodes,mem_nodes,hc.iff_left,hc.iff_right,mem_nodes]
    obtain ⟨t,n,he,_,_⟩ := hc.mark
    have h₁ : Flow.lowItem G.ratio.val (markSphere G.ratio w m) (w.2 j) ≠ y := by
      rw [he]
      intro hh
      rw [← hh] at hp
      exact Nat.succ_ne_zero _ hp
    have h₂ : Flow.highItem G.ratio.val G.ratio.property (markSphere G.ratio w m) (w.2 j) ≠ y := by
      rw [he]
      intro hh
      rw [← hh] at hp
      exact Nat.succ_ne_zero _ hp
    have h₃ : w.2 j ≠ y := by rw [he]; intro hh; rw [← hh] at hp; exact Nat.succ_ne_zero _ hp
    constructor
    · rintro ((⟨i,_,hi⟩ | ⟨_,hi⟩) | (⟨i,_,_,hi⟩ | ⟨_,hi⟩))
      · exact ⟨i,hi⟩
      · exact (h₁ hi).elim
      · exact ⟨i,hi⟩
      exact (h₂ hi).elim
    rintro ⟨i,hi⟩
    by_cases hw' : Within G.protect G.ratio.val (w.2 i) (w.2 j)
    · exact .inl (.inl ⟨i,hw',hi⟩)
    exact .inr (.inl ⟨i,fun h => h₃ (h ▸ hi),hw',hi⟩)
  simp only [hp,and_false]

theorem unmarked_sign (γ : Group3) (hf : Fit G) (hw : Legal G.protect G.ratio.val w.2)
    {m : ℕ} (hm : IsMark w m) :
    polarity γ.2 (unmark G.ratio.val G.ratio.property (markSphere G.ratio w m) w) =
      polarity γ.2 w := by
  obtain ⟨j,hc⟩ := Room.cut_at hf hw hm
  rw [signs γ hf hc.unmark_legal,signs γ hf hw]
  simpa only [points,prod_filter] using
    congrArg (fun S => ∏ i ∈ S, γ.2.sign i.pin.2.2) (unmark_points hf hw hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
