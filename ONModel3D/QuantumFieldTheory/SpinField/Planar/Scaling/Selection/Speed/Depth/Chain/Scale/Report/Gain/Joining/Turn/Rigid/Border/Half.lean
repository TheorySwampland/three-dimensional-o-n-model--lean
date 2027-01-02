module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Branch

/-! Move the two genuine halves of a specified seam, keeping the outer template on the inner half and the inner template on the outer half. -/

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

namespace Match
variable (H : Match R G u r X Y p p')

include H in
theorem first (hr : F.ratio = G.ratio) :
    (nodes (Seam.half F true p).1).image R.item = nodes (Seam.half F true p').1 ∧
      (Seam.half F true p').2 = R.sphere (Seam.half F true p).2 := by
  simp only [Seam.half,Motor.half,Seam.index,Motor.seam,hr,Bool.cond_true]
  have ht := R.inner_link H.family G.ratio.val (Seam.sphere G p)
  rw [← H.sphere] at ht
  exact ⟨ht,H.sphere⟩

include H in
theorem upper (he : transformed R.turn (pairNodes G i) = pairNodes G j) :
    (nodes (Seam.inner G i p)).image R.item = nodes (Seam.inner G j p') := by
  have h₁ := H.first (F := G) rfl
  rw [Seam.inner,Seam.inner,Motor.capped,Motor.capped,nodes_join,nodes_join,image_union,
    h₁.1,h₁.2,Motor.word,Motor.word,Bool.cond_true,Bool.cond_true,
    R.pattern_link _ (t := G.ends.outer i.1) (t' := G.ends.outer j.1)
      (p := G.ends.unit) (congrArg Prod.fst he)]

include H in
theorem lower (he : transformed R.turn (pairNodes G i) = pairNodes G j) :
    (nodes (Seam.outer G i p)).image R.item = nodes (Seam.outer G j p') := by
  have ht : (nodes (Seam.half G false p).1).image R.item = nodes (Seam.half G false p').1 := by
    have h₁ := R.outer_link H.family G.ratio.val G.ratio.property (Seam.sphere G p)
    rw [← H.sphere] at h₁
    exact h₁
  have hb : (Seam.half G false p').2 = R.sphere (Seam.half G false p).2 := H.sphere
  rw [Seam.outer,Seam.outer,Motor.capped,Motor.capped,nodes_join,nodes_join,image_union,
    ht,hb,Motor.word,Motor.word,Bool.cond_false,Bool.cond_false,
    R.pattern_link _ (t := G.ends.inner i.2) (t' := G.ends.inner j.2)
      (p := G.ends.unit) (congrArg Prod.snd he)]

end Match

theorem upper_same (he : pairNodes G i = pairNodes G j) (p : Root) :
    nodes (Seam.inner G i p) = nodes (Seam.inner G j p) := by
  have h : nodes ((G.ends.outer i.1).at G.ends.unit Frame.unit) =
      nodes ((G.ends.outer j.1).at G.ends.unit Frame.unit) := congrArg Prod.fst he
  rw [Seam.inner,Seam.inner,Motor.capped,Motor.capped,nodes_join,nodes_join,
    Motor.word,Motor.word,Bool.cond_true,Bool.cond_true,pattern_nodes,
    pattern_nodes (G.ends.outer j.1),h]

theorem lower_same (he : pairNodes G i = pairNodes G j) (p : Root) :
    nodes (Seam.outer G i p) = nodes (Seam.outer G j p) := by
  have h : nodes ((G.ends.inner i.2).at G.ends.unit Frame.unit) =
      nodes ((G.ends.inner j.2).at G.ends.unit Frame.unit) := congrArg Prod.snd he
  rw [Seam.outer,Seam.outer,Motor.capped,Motor.capped,nodes_join,nodes_join,
    Motor.word,Motor.word,Bool.cond_false,Bool.cond_false,pattern_nodes,
    pattern_nodes (G.ends.inner j.2),h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
