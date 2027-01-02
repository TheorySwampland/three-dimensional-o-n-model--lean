module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Edit

/-! At a fixed depth sum the two types of contact endpoints of the lower cap. The resulting sign is that of the entire outer diagram. -/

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

def atTip (G : Frame κ) (T : Tuning κ) (p : Root) (V : Values)
    (i : Contact.Key G d) (z : Table.Map (Contact.Index d)) (n : ℕ) :=
  Contact.sign i.1 * G.ratio.val^n * z (Seam.Tip.sample i.2 (p,n)) * V (Seam.Tip.target T i.1 (p,n))

include hv in
theorem read_tip (p : Root) (V : Values) (n : ℕ) (j : Fin d) (b : Contact.End G) :
    atTip G T p V (b,j) (drive M e v (b,j) t) n =
      (G.ratio.val^n * v t j) * (factorAt e.ends M W₀ j n (leg p.2.2 p.2.1).color b *
        V (edit G T b n p.2.2 (leg p.2.2 p.2.1))) := by
  have he := hv (b,j) n (leg p.2.2 p.2.1).color
  change Contact.sign b * G.ratio.val^n *
    drive M e v (b,j) t (n,(leg p.2.2 p.2.1).color,j) *
    V (edit G T b n p.2.2 (leg p.2.2 p.2.1)) = _
  change drive M e v (b,j) t (n,(leg p.2.2 p.2.1).color,j) = _ at he
  rw [he,factorAt]
  dsimp only
  ring

include hs hv hM hw hz hm hn hl hV in
theorem tip_depth (n : ℕ) :
    (∑ i : Contact.Key G d, atTip G T p V i (drive M e v i t) n) =
      polarity R.turn.2 p.2.2 *
        ∑ i : Contact.Key G d, atTip G T p' P i (drive M e v i t) n := by
  have hx : leg p.2.2 p.2.1 ∈ points p.2.2 := mem_filter.mpr ⟨leg_mem hm,hm.2⟩
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := (univ : Finset (Contact.End G))),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [read_tip hv,hl,← mul_sum]
  rw [hM.edited e.ends hs hw hz hn hx hV j n,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
