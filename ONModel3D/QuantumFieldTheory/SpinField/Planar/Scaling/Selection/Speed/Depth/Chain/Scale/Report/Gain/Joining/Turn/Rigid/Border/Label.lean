module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Enumerate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Domain

/-! Reindex the individual tips of the lower template by their actual nodes. The identity motion handles different representatives of the same template. -/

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

open Seam.Tip (Leg)
open Turn.Integral.Seam (still fixed_nodes sign_one)

theorem same_match (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1) :
    Match (turning 1) G u r X X p p :=
  ⟨hw,hw,hm,hm,rfl,by rw [still,image_id],(Turn.Integral.Seam.fixed _).symm⟩

theorem same_test (h : Diamond.Natural G u r X V) :
    Covariant (turning 1) G u r X X V V := by
  refine ⟨h,h,?_⟩
  intro w z hw hz he
  rw [still,image_id] at he
  change _ = polarity (1 : Group3).2 _ * _
  rw [sign_one,one_mul,h _ _ hw hz he]

theorem same_label (he : pairNodes G i = pairNodes G j) :
    transformed (turning 1).turn (pairNodes G i) = pairNodes G j := by
  rw [he]
  exact Prod.ext (fixed_nodes _) (fixed_nodes _)

theorem same_multiplier (w : Flow.Family) (i : Pair G) :
    polarity (turning 1).turn.2 w * pairSign G (turning 1).turn i = 1 := by
  simp only [turning,pairSign,sign_one,one_mul]

theorem Match.positions (H : Match R G u r X Y p p') (hf : Fit G)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j) :
    ∃ e : Leg G i ≃ Leg G j, ∀ l,
      R.item (Motor.tip G false i.2 l (Seam.half G false p)) =
        Motor.tip G false j.2 (e l) (Seam.half G false p') := by
  let q := Seam.sphere G p
  let q' := Seam.sphere G p'
  have hn : (nodes ((G.ends.inner i.2).at G.ends.unit q)).image R.item =
      nodes ((G.ends.inner j.2).at G.ends.unit q') := by
    unfold q'
    rw [H.sphere]
    exact R.pattern_link q (p := G.ends.unit)
      (t := G.ends.inner i.2) (t' := G.ends.inner j.2) (congrArg Prod.snd he)
  exact Turn.Integral.Seam.enumerate R hf
    (w := (G.ends.inner i.2).at G.ends.unit q)
    (v := (G.ends.inner j.2).at G.ends.unit q')
    ((hf.inner i.2).legal q) ((hf.inner j.2).legal q') hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
