module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Multiplier

/-! Transport a rooted update under matching transformed low-template nodes. The unit template may have several representatives. -/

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
open Network.Flow.Room (tag socket)
open Acceleration.Start
open Contact (End move sign coefficient)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Mark.Tree (nodes_join)
open Recovery.Letter.Restart.Symmetry (site)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
variable {G : Frame κ} {T : Tuning κ} {o : F.Tables} {ℓ : ℕ}
    {g : Group3} {x : Item} {i j : Contact.End G}
set_option maxHeartbeats 1200000
open Room (Margins bottom)
open Acceleration.Support (Carrier)
variable {X Y : Finset Site} {u r : ℝ}

theorem segment_link (h : turnLabel R.turn (label G i) = label G j)
    (T : Tuning κ) (n : ℕ) (q : Flow.Sphere) :
    (nodes (Contact.segment G T i q n)).image R.item =
      nodes (Contact.segment G T j (R.sphere q) n) := by
  rw [Contact.segment,Contact.segment,nodes_join,nodes_join,image_union,
    ← R.node_image,R.ring]
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have hh : R.turn.2.perm a = b := Sum.inl.inj h
      subst b
      rw [← R.node_image]
      rfl
    | inr b => contradiction
  | inr a =>
    cases j with
    | inl b => contradiction
    | inr b =>
      rw [Contact.endWord,Contact.endWord,R.pattern_link (bottom G.ratio q (n+1))
        (p := G.ends.unit) (t := G.ends.inner a) (t' := G.ends.inner b) (Sum.inr.inj h)]
      rfl

theorem edit_image (h : Margins G T) (he : (nodes w).image R.item = nodes v)
    (hi : turnLabel R.turn (label G i) = label G j) (x : Item) (n : ℕ) :
    (nodes (edit G T i n w x)).image R.item = nodes (edit G T j n v (R.item x)) := by
  rw [edit,Contact.output_eq h,nodes_join,image_union]
  change (nodes (sift Differs x w)).image R.item ∪
    (nodes (Contact.segment G T i (socket x) n)).image R.item = _
  rw [← R.node_image,← R.sift_root,R.segment_link hi,sift_nodes,R.node_image,he,
    edit_nodes h,R.socket_image]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
