module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Arm

/-! On each of two charts keep the actual legal carrier and the exact signed action on unordered terminal tests. The field appearing on the untouched side has the same transformation rule. -/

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
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}

structure Covariant (R : Rigid) (F : Frame κ) (u r : ℝ) (X Y : Finset Site)
    (V P : Values) : Prop where
  left : Natural F u r X V
  right : Natural F u r Y P
  read : ∀ w v, Carrier F u r X w → Carrier F u r Y v →
    (nodes w).image R.item = nodes v → V w = polarity R.turn.2 w * P v

theorem component (h : Carrier F u r X (Flow.join w v)) : Carrier F u r X v := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have hh : Fin.natAdd w.1 i ≠ Fin.natAdd w.1 j := by
      intro hh
      apply hij
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hh))
    simpa only [Flow.join,Fin.append_right] using h.1 hh
  · intro i
    simpa only [Flow.join,Fin.append_right] using h.2.1 (Fin.natAdd w.1 i)
  intro i
  simpa only [Flow.join,Fin.append_right] using h.2.2 (Fin.natAdd w.1 i)

theorem same_connected (hs : Contact.Setup F T u) (hW : Natural F u r X W)
    (hV : Natural F u r X V) (hw : Ready F u r X q n w) (hc : tag (w,q) ∉ F.blocked)
    (k : ℕ) (i j : Fin F.ends.count) (he : nodes (F.lowWord i) = nodes (F.lowWord j)) :
    Transfer.connected F W V w q i k = Transfer.connected F W V w q j k := by
  have hi := hw.shoots hs hc i k
  have hj := hw.shoots hs hc j k
  have ht := shoot_same q k he
  rw [Transfer.connected,Transfer.connected,hW _ _ (component hi) (component hj) ht,
    hV _ _ hi hj (by rw [nodes_join,nodes_join,ht])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
