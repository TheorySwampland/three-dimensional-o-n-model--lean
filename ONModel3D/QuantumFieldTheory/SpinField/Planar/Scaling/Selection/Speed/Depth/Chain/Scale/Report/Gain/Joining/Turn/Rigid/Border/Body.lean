module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Exterior

/-! Combine the two cap derivatives before applying the symmetry of the sampled inverse pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Orbit (polarity)
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

set_option maxHeartbeats 1400000

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ}
    {R : Rigid} {p p' : Root}
    {i j : Pair G} {W V P : Values}
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u)
local notation "D₀" => Transfer.RealArc.matrix e s t
open Transfer.RealArc (lift)
variable {e s v}
    (A : Evidence e s v t) (H : Match R G u r X Y p p')
    (hV : Covariant R G u r X Y V P)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j)
open Transfer (Reads)
variable {f f' : Table.Map Flow.Family}
    (hf : Reads G u r X false p.1 f c V)
    (hf' : Reads G u r Y false p'.1 f' c P)

variable (e s v)

def body (i : Pair G) (τ : ℝ) (p : Root) (V : Values) : ℝ :=
  Seam.Actual.outside e s v i τ p V +
    ∑ k, v τ k * Seam.Actual.inside s η x (lift e.ends i.1) k i τ p V

variable {e s v}

include h hs A H hV he hf hf' in
theorem body_read :
    body e s v i t p V =
      polarity R.turn.2 p.2.2 * pairSign G R.turn i * body e s v j t p' P := by
  rw [body,body,mul_add]
  refine congrArg₂ (· + ·) (outside_read h hs A H hV he hf hf') ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [inside_read hs A H hV he k,mul_left_comm]

include h hs A hf in
theorem body_same (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (h₀ : Diamond.Natural G u r X V) (he : pairNodes G i = pairNodes G j) :
    body e s v i t p V = body e s v j t p V := by
  have ht := body_read h hs A (same_match hw hm) (same_test h₀) (same_label he) hf hf
  rw [same_multiplier,one_mul] at ht
  exact ht

include h hs A H hV hf hf' in
theorem body_sum :
    (∑ i, D₀ i * body e s v i t p V) =
      polarity R.turn.2 p.2.2 * ∑ i, D₀ i * body e s v i t p' P := by
  apply Rigid.matrix hs.fit (A.pairs R.turn)
  · exact fun _ _ h₀ => body_same h hs A hf H.old H.left hV.left h₀
  · exact fun _ _ h₀ => body_same h hs A hf' H.new H.right hV.right h₀
  exact fun _ _ h₀ => body_read h hs A H hV h₀ hf hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
