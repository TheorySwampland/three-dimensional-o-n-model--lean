module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Clear

/-! The original carrier is retained through a cut. After the final step the joint output certifies that the passive input can be reattached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}
open Network.Flow.Room (of_fit tag)
open Trace.Component.Diamond (Gate Ready Natural)
open Transfer (openValue Values)
variable {q : Flow.Sphere} {n : ℕ} {W V : Values} {s : ℝ}
    {o' : Flow.Family}
open Trace.Component.Diamond (order selected drop_added inside_same outside_added)
open Passage (SiteInput)
open Transfer (localValue)

theorem outside {g : Gate F q} (hs : Contact.Setup F T u) (hw : Carrier F s r X w)
    (hg : g.item ∈ nodes w) (a : Transfer.Pair F) : Carrier F s r X (g.outside a w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hs.fit hw.1 hg
  obtain ⟨x,hx,he⟩ := Passage.kept hc hw
  exact Passage.outer hc hs.fit hs.templates hw he hx a.2

theorem finish (hs : Contact.Setup F T u) (hp : Carrier F u r U p)
    (hV : Natural F u r U V) (W : Values) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (R : Ready F u r U q n w) (S : Ready F u r U q n z)
    (he : nodes z = nodes w ∪ nodes p) (hd : Disjoint (nodes w) (nodes p))
    (hw : tag (w,q) ∉ F.blocked) (hz : tag (z,q) ∉ F.blocked) :
    openValue F W d D n V z q = openValue F W d D n (Cell.attach F p V) w q := by
  rw [Transfer.open_clear _ _ _ _ _ hw,Transfer.open_clear _ _ _ _ _ hz,Transfer.plain,
    Transfer.plain]
  refine tsum_congr fun m => congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  have hs' := S.shoots hs hz i m
  rw [Transfer.connected,Transfer.connected,
    evaluate hV (R.shoots hs hw i m) hp hs' (by rw [nodes_join,nodes_join,he,union_right_comm])
      (separate_shoot hs.fit hs' he hd),evaluate hV R.registered.1 hp S.registered.1 he hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
