module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.TipSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Halo

/-! Match the same numbered lower leg in the annular integral and the full series of contact corrections. -/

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
theorem lower_read (l : Leg G i) (m : Leg G j)
    (hl : R.item (Motor.tip G false i.2 l (Seam.half G false p)) =
      Motor.tip G false j.2 m (Seam.half G false p')) :
    Seam.Actual.halo η x T i l (Transfer.RealArc.column e s v) (Transfer.RealArc.matrix e s)
      (sampled (shrink s) η x) (sampled (shell s) η x) o t p V +
      ∑ k, Seam.Actual.endpoint e s v i l k t p V =
    polarity R.turn.2 p.2.2 * pairSign G R.turn i *
      (Seam.Actual.halo η x T j m (Transfer.RealArc.column e s v) (Transfer.RealArc.matrix e s)
        (sampled (shrink s) η x) (sampled (shell s) η x) o t p' P +
        ∑ k, Seam.Actual.endpoint e s v j m k t p' P) := by
  have hW : Covariant R G u r X Y W₀ W₀ := A.raw
  have hin := hW.read _ _ (inside hs H.old H.left i) (inside hs H.new H.right j) (H.upper he)
  have hi : Contact.leg (Seam.outer G j p') (pointer j m p') =
      R.item (Contact.leg (Seam.outer G i p) (pointer i l p)) := by
    rw [Seam.Tip.tip,Seam.Tip.tip,hl]
  have hr := halo_turn h hs (outside hs H.old H.left i) (outside hs H.new H.right j)
    (Seam.Tip.point i l p) (Seam.Tip.point j m p') L₀ Y₀ C₀ D₀ p.1
    (H.lower he) hi hW hV A.columnLaw (A.pairs R.turn)
  have ht := tip_response (p := location i l p) (p' := location j m p') hs A.drive A.near
    (outside hs H.old H.left i) (outside hs H.new H.right j)
    (Seam.Tip.point i l p) (Seam.Tip.point j m p') (H.lower he) hi hV A.cost hf hf'
  rw [mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Seam.Actual.halo,location,H.price]
    rw [hin,hr,mul_mul_mul_comm,border_sign R.turn hs.fit H.old.1 H.left]
  simp only [Seam.Actual.endpoint,← mul_sum]
  rw [hin,ht,mul_mul_mul_comm,show (location i l p).2.2 = Seam.outer G i p from rfl,
    border_sign R.turn hs.fit H.old.1 H.left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
