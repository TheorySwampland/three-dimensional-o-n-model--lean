module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Terminal

/-! Separate the analytic matrix coefficient from its two endpoint readings. Either orientation evaluates one half immediately and continues on the other. -/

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
variable {R}
def Moves (R : Rigid) (F : Frame κ) (u r : ℝ) (X Y : Finset Site)
    (W : Values) (d : Transfer.Vector F) (D : Transfer.Dual F) (q : Flow.Sphere) (n : ℕ) : Prop :=
  ∀ V P, Covariant R F u r X Y V P → ∀ w v, Ready F u r X q n w →
    Ready F u r Y (R.sphere q) n v → (nodes w).image R.item = nodes v →
    openValue F W d D n V w q =
      polarity R.turn.2 w * openValue F W d D n P v (R.sphere q)

def onShelf (g : Gate F q) (W V : Values) := if g.enters then V else W

def half (g : Gate F q) (W V : Values) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (w : Flow.Family) (n : ℕ) (i : Pair F) :=
  openValue F W d D n (g.test W V (some i)) (g.follow (some i) w) q *
    onShelf g W V (g.shelf i w)

theorem expand (g : Gate F q) (W V : Values) (d : Transfer.Vector F)
    (D : Transfer.Dual F) (w : Flow.Family) (n : ℕ) :
    g.expand W V d D n w =
      openValue F W d D n V (g.follow none w) q - ∑ i, D i * half g W V d D w n i := by
  rw [Gate.expand,Fintype.sum_option,Gate.fee,Gate.test,one_mul,sub_eq_add_neg,
    ← sum_neg_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by
    rw [Gate.fee,half,onShelf,neg_mul,neg_mul,mul_assoc,mul_comm (openValue ..)])

theorem shelf_natural (g : Gate F q) (hW : Natural F u r X W)
    (hV : Natural F u r X V) : Natural F u r X (onShelf g W V) := by
  rw [onShelf]
  split <;> assumption

theorem same_half (hs : Contact.Setup F T u) (hW : Natural F u r X W)
    (hV : Natural F u r X V) (hw : Ready F u r X q (n+1) w)
    (hg : g.item ∈ nodes w) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (i j : Pair F) (hi : pairNodes F i = pairNodes F j) :
    half g W V d D w n i = half g W V d D w n j := by
  rw [half,half,(shelf_natural g hW hV) _ _ (hw.shelf hs hg i) (hw.shelf hs hg j)
    (shelf_same g w hi)]
  exact congrArg (· * _) ((Diamond.order hs hW d D q n).1 _
    (Gate.test_natural hW hV g (some i)) _ _ (hw.follow hs hg (some i))
    (hw.follow hs hg (some j)) (follow_same g w hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
