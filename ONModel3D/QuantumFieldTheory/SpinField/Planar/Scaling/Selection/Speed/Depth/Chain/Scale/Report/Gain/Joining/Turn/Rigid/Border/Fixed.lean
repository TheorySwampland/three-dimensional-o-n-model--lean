module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Body

/-! The ordinary seam has its own sampled link factor. Its symmetry joins the matrix contraction on the same root and test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Orbit (polarity)
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

set_option maxHeartbeats 1400000

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ}
    {R : Rigid} {p p' : Root}
    {W V P : Values}
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u)
local notation "W₀" => Contact.raw F o η x t
variable {e s v}
    (A : Evidence e s v t) (H : Match R G u r X Y p p')
    (hV : Covariant R G u r X Y V P)
open Transfer (Reads)
variable {f f' : Table.Map Flow.Family}
    (hf : Reads G u r X false p.1 f c V)
    (hf' : Reads G u r Y false p'.1 f' c P)

include hs A H hV in
theorem fixed_sum :
    (∑ i, Seam.Actual.link e s v i t * Seam.Actual.fixed η x o i t p V) =
      polarity R.turn.2 p.2.2 *
        ∑ i, Seam.Actual.link e s v i t * Seam.Actual.fixed η x o i t p' P := by
  have hW : Covariant R G u r X Y W₀ W₀ := A.raw
  apply Rigid.matrix hs.fit (A.link R.turn)
  · exact fun _ _ h₀ => equal_base hs H.old H.left hW.left hV.left h₀
  · exact fun _ _ h₀ => equal_base hs H.new H.right hW.right hV.right h₀
  exact fun _ _ h₀ => H.base hs hW hV h₀

include h hs A H hV hf hf' in
theorem actual_read :
    Seam.Actual.all e s v t p V =
      polarity R.turn.2 p.2.2 * Seam.Actual.all e s v t p' P := by
  have hb := body_sum h hs A H hV hf hf'
  unfold body at hb
  simp only [Seam.Actual.all,Seam.Actual.term,neg_mul,sum_add_distrib,sum_neg_distrib]
  rw [hb,fixed_sum hs A H hV,mul_add,mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
