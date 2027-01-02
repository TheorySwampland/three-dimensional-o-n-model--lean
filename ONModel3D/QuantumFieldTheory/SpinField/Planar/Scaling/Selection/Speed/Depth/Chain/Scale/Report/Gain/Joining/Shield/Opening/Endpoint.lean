module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Response

/-! The chosen point of the lower template has the same physical position after the exterior has been appended. Its local halo and both correction families acquire the single multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}
open Transfer.Shell (Root)
open Occurrence (number position index)
open Room (Cut cut_at)
variable {a : Wide} {p p' : Root} {s : Flow.Sphere} {b : Transfer.Pair F}

namespace Common

variable (H : Common F u r X U v p p')
include H

open Seam.Tip (Leg location pointer response target sample start)
variable {W P Q : Values} {C : ℝ}
    (hs : Contact.Setup F T u) (hL : Diamond.Linked F u r X U v C P Q)
include hs hL

theorem test (b : Transfer.Pair F) :
    Q (Seam.outer F b p') = C * P (Seam.outer F b p) :=
  hL _ _ (Seam.support (p := p) H.fit H.small H.old hs.templates b).2
    (Seam.support (p := p') H.fit H.full H.new hs.templates b).2 (H.lower b)

theorem halo (ht : Room.Ample F T K) (ha : p'.1 = p.1)
    (hW : Diamond.Natural F u r U W) (hQ : Diamond.Natural F u r U Q)
    (b : Transfer.Pair F) (i : Leg F b) (d : Transfer.Vector F)
    (A : Transfer.Dual F) (L g : Table.Map ℕ) :
    Transfer.Shell.raw F T W Q d A L g (location b i p') =
      C * Transfer.Shell.raw F T W P d A L g (location b i p) := by
  rw [location,location,ha]
  exact Occurrence.halo H.toSide ht hs
    (Seam.support (p := p) H.fit H.small H.old hs.templates b).2
    (Seam.support (p := p') H.fit H.full H.new hs.templates b).2 (H.lower b)
    (Seam.Tip.point b i p) (Seam.Tip.point b i p') (H.leg b i) hW hQ hL p.1 d A L g

theorem endpoint {d : ℕ} (b : Transfer.Pair F) (i : Leg F b)
    (e : Contact.End F) (j : Fin d) (f : Table.Map (Contact.Index d)) :
    response T e j f Q (location b i p') = C * response T e j f P (location b i p) := by
  obtain ⟨_,ht⟩ := hs.ample
  have hw := (Seam.support (p := p) H.fit H.small H.old hs.templates b).2
  have hz := (Seam.support (p := p') H.fit H.full H.new hs.templates b).2
  have hm := Seam.Tip.point b i p
  have hi : Contact.leg (Seam.outer F b p) (pointer b i p) ∈ nodes (Seam.outer F b p) :=
    mem_nodes.mpr ⟨⟨_,hm.1⟩,(slot_eq _ ⟨_,hm.1⟩ 0).symm⟩
  rw [response,response,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hs' : Seam.Tip.sample j (location b i p',n) =
      Seam.Tip.sample j (location b i p,n) := by
    simp only [Seam.Tip.sample,Seam.Tip.start,location,Contact.entry,H.leg b i,Flow.root]
  have he : nodes (target T e (location b i p',n)) =
      nodes (target T e (location b i p,n)) ∪ nodes v := by
    simp only [target,Seam.Tip.start,location,Contact.entry,H.leg b i]
    exact Occurrence.edit_added H.toSide H.fit hw (H.lower b) ht.margins hi e n
  rw [hs',hL _ _ (Seam.Tip.carrier (p := location b i p) hs hw hm e n)
    (Seam.Tip.carrier (p := location b i p') hs hz (Seam.Tip.point b i p') e n) he,
    mul_left_comm]

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening
end
