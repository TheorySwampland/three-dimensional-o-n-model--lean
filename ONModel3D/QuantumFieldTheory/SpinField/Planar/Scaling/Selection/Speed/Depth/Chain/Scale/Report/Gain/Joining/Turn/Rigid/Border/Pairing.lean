module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant

/-! The two capped diagrams carry the input color and both endpoint signs. Their restored product therefore has the exact weight tested by the dual matrix. -/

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

variable (hs : Contact.Setup G T u)
    (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)

include hs hw hm in
theorem inside (i : Pair G) : Carrier G u r X (Seam.inner G i p) := by
  have h := (Seam.support (p := p) hs.fit hw hm hs.templates i).1
  exact h.enlarge le_rfl (singleton_subset_iff.mpr (Seam.registration (p := p) hs.fit hw hm).1)

include hs hw hm in
theorem outside (i : Pair G) : Carrier G u r X (Seam.outer G i p) :=
  (Seam.support (p := p) hs.fit hw hm hs.templates i).2

theorem border_sign (γ : Group3) (hf : Fit G) (hw : Legal G.protect G.ratio.val p.2.2.2)
    (hm : IsMark p.2.2 p.2.1) (i : Pair G) :
    polarity γ.2 (Seam.inner G i p) * polarity γ.2 (Seam.outer G i p) =
      polarity γ.2 p.2.2 * pairSign G γ i := by
  rw [← unmarked_sign γ hf hw hm,Seam.inner,Seam.outer,Motor.capped,Motor.capped,
    unmark,polarity_join,polarity_join,polarity_join,pattern_sign,
    pattern_sign (t := Motor.word G false i.2),mul_mul_mul_comm]
  rfl

include hs hw hm in
theorem equal_base (hW : Diamond.Natural G u r X W) (hV : Diamond.Natural G u r X V)
    (he : pairNodes G i = pairNodes G j) :
    W (Seam.inner G i p) * V (Seam.outer G i p) =
      W (Seam.inner G j p) * V (Seam.outer G j p) :=
  congrArg₂ (· * ·)
    (hW _ _ (inside hs hw hm i) (inside hs hw hm j) (upper_same he p))
    (hV _ _ (outside hs hw hm i) (outside hs hw hm j) (lower_same he p))

include hs in
theorem Match.base (H : Match R G u r X Y p p')
    (hW : Covariant R G u r X Y W W) (hV : Covariant R G u r X Y V P)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j) :
    W (Seam.inner G i p) * V (Seam.outer G i p) =
      polarity R.turn.2 p.2.2 * pairSign G R.turn i *
        (W (Seam.inner G j p') * P (Seam.outer G j p')) := by
  rw [hW.read _ _ (inside hs H.old H.left i) (inside hs H.new H.right j) (H.upper he),
    hV.read _ _ (outside hs H.old H.left i) (outside hs H.new H.right j) (H.lower he),
    mul_mul_mul_comm,border_sign R.turn hs.fit H.old.1 H.left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
