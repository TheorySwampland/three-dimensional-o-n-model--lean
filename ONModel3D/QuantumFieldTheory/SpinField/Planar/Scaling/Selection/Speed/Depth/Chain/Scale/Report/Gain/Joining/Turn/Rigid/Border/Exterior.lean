module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Integral

/-! Rotating the opposite cap preserves its template length. Reindex all lower tips by the positions of the transported nodes. -/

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
open Seam.Tip (Leg location pointer)
open Transfer (Reads)
variable {f f' : Table.Map Flow.Family}
    (hf : Reads G u r X false p.1 f c V)
    (hf' : Reads G u r Y false p'.1 f' c P)

include h hs A H he hV hf hf' in
theorem outside_read :
    Seam.Actual.outside e s v i t p V =
      polarity R.turn.2 p.2.2 * pairSign G R.turn i *
        Seam.Actual.outside e s v j t p' P := by
  have hW : Covariant R G u r X Y W₀ W₀ := A.raw
  obtain ⟨q,hq⟩ := H.positions hs.fit he
  have hsize : (Motor.word G false i.2).size = (Motor.word G false j.2).size := by
    simpa only [Leg,Fintype.card_fin] using Fintype.card_congr q
  have hb := H.base hs hW hV he
  rw [Seam.Actual.outside,Seam.Actual.outside,mul_add,mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact H.integral h hs C₀ D₀ L₀ hW hV A.columnLaw (A.pairs R.turn) he
  · rw [Seam.Actual.unitTerm,Seam.Actual.unitTerm,hsize,Seam.Actual.fixed,Seam.Actual.fixed,
      hb,mul_left_comm]
  rw [mul_sum,← Equiv.sum_comp q]
  exact sum_congr rfl fun l _ => lower_read h hs A H hV he hf hf' l (q l) (hq l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
