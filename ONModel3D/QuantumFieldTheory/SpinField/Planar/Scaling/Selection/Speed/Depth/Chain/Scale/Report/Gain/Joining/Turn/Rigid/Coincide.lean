module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Endpoint

/-! Coincident low-template nodes give identical output nodes. Their physical sign is unaffected by either enumeration. -/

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

theorem equal_segment (he : label G i = label G j) (T : Tuning κ)
    (q : Flow.Sphere) (n : ℕ) :
    nodes (Contact.segment G T i q n) = nodes (Contact.segment G T j q n) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [show i = j from Sum.inl.inj he]
    | inr j => simp [label] at he
  | inr i =>
    cases j with
    | inl j => simp [label] at he
    | inr j =>
      rw [Contact.segment,Contact.segment,nodes_join,nodes_join,
        Contact.endWord,Contact.endWord,pattern_nodes,pattern_nodes (G.ends.inner j)]
      have hh : nodes (G.lowWord i) = nodes (G.lowWord j) := Sum.inr.inj he
      unfold Frame.lowWord at hh
      rw [hh]

theorem equal_multiplier (hf : Fit G) (he : label G i = label G j) (g : Group3) :
    multiplier G g i = multiplier G g j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [show i = j from Sum.inl.inj he]
    | inr j => simp [label] at he
  | inr i =>
    cases j with
    | inl j => simp [label] at he
    | inr j =>
      exact signs_eq g hf ((hf.inner i).legal _) ((hf.inner j).legal _) (Sum.inr.inj he)

theorem equal_edit (hs : Contact.Setup G T u) (he : label G i = label G j)
    (w : Flow.Family) (x : Item) (n : ℕ) :
    nodes (edit G T i n w x) = nodes (edit G T j n w x) := by
  obtain ⟨_,ht⟩ := hs.ample
  rw [edit_nodes ht.margins,edit_nodes ht.margins,equal_segment he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
