module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Local

/-! Every admissible chain opening has a transported candidate, and the order of all eligible levels on that particular chain is preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}

theorem markAt {i : Item} (h : MarkAt B q k i) :
    MarkAt B (R.sphere q) k (R.item i) := by
  obtain ⟨p,l,rfl,hk,hq⟩ := h
  exact ⟨p,l,rfl,hk,hq⟩

theorem from_markAt {i : Item} {t : Flow.Sphere} (h : MarkAt B t k (R.item i)) :
    ∃ p, R.sphere p = t ∧ MarkAt B p k i := by
  obtain ⟨a,n,h,hl,ht⟩ := h
  rcases i with i|⟨x,s,m⟩
  · contradiction
  have he : (R.point x,s,m) = (t.1,a,n) := Sum.inr.inj h
  obtain ⟨hx,hz⟩ := Prod.mk.inj he
  obtain ⟨ha,hm⟩ := Prod.mk.inj hz
  subst a n
  exact ⟨(x,t.2),Prod.ext hx rfl,s,m,rfl,hl,ht⟩

def moved (g : Gate F q) : Gate F (R.sphere q) where
  item := R.item g.item
  ball := R.sphere g.ball
  level := g.level
  mark := R.markAt g.mark
  meets := (R.meets ..).mpr g.meets
  least t l ht hm := by
    obtain ⟨p,rfl,hp⟩ := R.from_markAt ht
    exact g.least p l hp ((R.meets ..).mp hm)

theorem entrance : (R.moved g).enters ↔ g.enters := by
  simp only [Gate.enters,moved,sphere,R.gap]

theorem moved_mem (he : (nodes w).image R.item = nodes v) (hg : g.item ∈ nodes w) :
    (R.moved g).item ∈ nodes v := by
  rw [← he]
  exact mem_image_of_mem R.item hg

theorem clear (he : (nodes w).image R.item = nodes v) (hw : tag (w,q) ∉ F.blocked) :
    tag (v,R.sphere q) ∉ F.blocked := by
  intro h
  obtain ⟨j,hj,_⟩ := Diamond.selected h
  rw [← he] at hj
  obtain ⟨i,hi,hij⟩ := mem_image.mp hj
  obtain ⟨l,rfl⟩ := Mark.Tree.mem_nodes.mp hi
  obtain ⟨p,hs,hp⟩ := R.from_markAt (show MarkAt F.ratio.val j.ball j.level (R.item (w.2 l))
    from hij.symm ▸ j.mark)
  exact hw ⟨_,Diamond.blocks (w := w) (i₀ := l) (F := F) hp
    ((R.meets ..).mp (hs.symm ▸ j.meets))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
