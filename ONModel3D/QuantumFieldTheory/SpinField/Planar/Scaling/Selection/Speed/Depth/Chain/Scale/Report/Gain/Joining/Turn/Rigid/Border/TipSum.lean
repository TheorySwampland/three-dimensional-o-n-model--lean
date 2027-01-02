module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Tip

/-! Exchange the finite endpoint sum and the convergent depth corrections on both cap readings. The same measured arc is used throughout. -/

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
open Seam.Tip (sample target response)
open Transfer (Reads)
open Contact (drive coefficient leg)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {M : Motor F T d o} {v : ℝ → Fin d → ℝ}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
local notation "W₀" => Contact.raw F o η x t
variable (hs : Contact.Setup G T u)
    (hv : ∀ (i : Contact.Key G d) n j, drive M e v i t (n,j,i.2) =
      v t i.2 * (coefficient M (Contact.move e.ends i.1)).form (Contact.raw F o η x t) (n,j,i.2))
    (hM : Near M (Contact.raw F o η x t))
    (hw : Carrier G u r X p.2.2) (hz : Carrier G u r Y p'.2.2)
    (hm : IsPoint p.2.2 p.2.1) (hm' : IsPoint p'.2.2 p'.2.1)
    (hn : (nodes p.2.2).image R.item = nodes p'.2.2)
    (hl : leg p'.2.2 p'.2.1 = R.item (leg p.2.2 p.2.1))
    (hV : Covariant R G u r X Y V P)
set_option maxHeartbeats 1500000

include hs hv hM hw hz hm hm' hn hl hV in
theorem tip_response (hc : 1 ≤ c)
    {f f' : Table.Map Flow.Family}
    (hf : Reads G u r X false p.1 f c V) (hf' : Reads G u r Y false p'.1 f' c P) :
    (∑ i : Contact.Key G d, Seam.Tip.response T i.1 i.2 (drive M e v i t) V p) =
      polarity R.turn.2 p.2.2 *
        ∑ i : Contact.Key G d, Seam.Tip.response T i.1 i.2 (drive M e v i t) P p' := by
  have h₁ : HasSum (fun n => ∑ i : Contact.Key G d, atTip G T p V i (drive M e v i t) n)
      (∑ i : Contact.Key G d, Seam.Tip.response T i.1 i.2 (drive M e v i t) V p) :=
    hasSum_sum (s := univ) (fun i _ => tip_series hs hw hm i.1 hc i.2 _ hf)
  have h₂ : HasSum (fun n => ∑ i : Contact.Key G d, atTip G T p' P i (drive M e v i t) n)
      (∑ i : Contact.Key G d, Seam.Tip.response T i.1 i.2 (drive M e v i t) P p') :=
    hasSum_sum (s := univ) (fun i _ => tip_series hs hz hm' i.1 hc i.2 _ hf')
  exact h₁.unique ((h₂.mul_left _).congr_fun fun n =>
    tip_depth hs hv hM hw hz hm hn hl hV n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
