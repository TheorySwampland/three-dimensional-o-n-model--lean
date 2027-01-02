module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Pairing

/-! The upper derivative lives in the original frame. Repricing changes the label of its cap and leaves both signs intact. -/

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
open QFTInfra.Foundation (Point)
open Transfer.RealArc (column sampled shrink shell)
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u)
local notation "W₀" => Contact.raw F o η x t
local notation "C₀" => Transfer.RealArc.column e s v t
local notation "D₀" => Transfer.RealArc.matrix e s t
local notation "L₀" => sampled (shrink s) η x t
local notation "Y₀" => sampled (shell s) η x t
set_option maxHeartbeats 1400000
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Calibration.Parent.Seed.Kernel (PairInvariant)
open Filter
open scoped Topology
open Transfer.RealArc (lift)
variable {e s v}
    (A : Evidence e s v t) (H : Match R G u r X Y p p')
    (hV : Covariant R G u r X Y V P)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem upper_sign (ha : Intrinsic.Aligned F G) (γ : Group3) (p : Root) (i : Pair G) :
    polarity γ.2 (Seam.half F true p).1 * polarity γ.2 (G.topWord i.1 Frame.unit.2) =
      polarity γ.2 (Seam.inner G i p) := by
  rw [Seam.inner,Motor.capped,polarity_join,pattern_sign γ]
  have hq : Seam.half F true p = Seam.half G true p := by
    simp only [Seam.half,Motor.half,Motor.seam,ha.ratio]
  rw [hq]
  rfl

include A H he in
theorem upper_read (k : Fin d) :
    (s.motor.side true (lift e.ends i.1)).form W₀ (Seam.half F true p,k) =
      polarity R.turn.2 (Seam.inner G i p) *
        (s.motor.side true (lift e.ends j.1)).form W₀ (Seam.half F true p',k) := by
  obtain ⟨hn,hq⟩ := H.first A.aligned.reverse.ratio
  have ho : Room.Pane F true (Seam.half F true p).1 (Seam.half F true p).2 :=
    Seam.pane (p := p) A.fit (A.aligned.reverse.carrier H.old) H.left true
  have hy : Room.Pane F true (Seam.half F true p').1 (Seam.half F true p').2 :=
    Seam.pane (p := p') A.fit (A.aligned.reverse.carrier H.new) H.right true
  rw [hq] at hy
  have htop : (nodes (G.topWord i.1 Frame.unit.2)).image (Cube.item R.turn) =
      nodes (G.topWord j.1 Frame.unit.2) := congrArg Prod.fst he
  rw [cast_top e.ends,cast_top e.ends] at htop
  have ht := A.sides.moved R ho hy hn (lift e.ends i.1) (lift e.ends j.1) k htop
  rw [← hq,← show G.topWord i.1 Frame.unit.2 = F.topWord (lift e.ends i.1) Frame.unit.2
    from cast_top e.ends i.1,upper_sign A.aligned R.turn p i] at ht
  exact ht

include hs A H he hV in
theorem inside_read (k : Fin d) :
    Seam.Actual.inside s η x (lift e.ends i.1) k i t p V =
      polarity R.turn.2 p.2.2 * pairSign G R.turn i *
        Seam.Actual.inside s η x (lift e.ends j.1) k j t p' P := by
  rw [Seam.Actual.inside,Seam.Actual.inside,upper_read A H he k,
    hV.read _ _ (outside hs H.old H.left i) (outside hs H.new H.right j) (H.lower he),
    mul_mul_mul_comm,border_sign R.turn hs.fit H.old.1 H.left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
