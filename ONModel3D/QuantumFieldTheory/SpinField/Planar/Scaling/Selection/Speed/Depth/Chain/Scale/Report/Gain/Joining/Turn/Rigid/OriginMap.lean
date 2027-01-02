module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Validity

/-! For a rotation about the lattice origin the rigid map agrees exactly with the cubic action, including prices and the sign of each local graph. -/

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
open Recovery.Letter.Restart.Symmetry (site)
open Acceleration.Start (Token tag chart)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare valid measurable_valid)
open Precision.Seed.Bare (track)
open Turn.Seed (Match RowTest)
open Network.Flow.Mark.Tree (mem_nodes)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open MeasureTheory
variable {X Y : Finset Site} {u r c : ℝ} {a : Wide} {g : Group3}
    {x : Token F u r X} {y : Token F u r Y}
    {f : Table.Map (Site × Fiber F u r X)} {h : Table.Map (Site × Fiber F u r Y)}
    (e : X.image (site g.1) = Y) (hx : Match g x y) (ht : RowTest a g x y f h)
set_option maxHeartbeats 800000

def turning (g : Group3) : Rigid := ⟨g,0⟩

theorem turned_point (g : Group3) (z : Point 2) :
    (turning g).point z = point_linear g.1 z := by rw [point,turning,add_zero]

theorem turned_item (g : Group3) : (turning g).item = Cube.item g := by
  funext i
  rw [item,turning]
  change Placement.shift 0 (Cube.item g i) = _
  cases Cube.item g i <;> simp [Placement.shift]

theorem turned_family (g : Group3) (w : Flow.Family) :
    (turning g).family w = Cube.family g w := by
  rw [family,turned_item]
  rfl

theorem amount_turn (g : Group3) (w : Flow.Family) (c : ℝ) :
    Acceleration.Start.Transfer.amount c (Cube.family g w) =
      Acceleration.Start.Transfer.amount c w := by
  unfold Acceleration.Start.Transfer.amount
  exact congrArg (c ^ ·) (sum_congr rfl fun i _ => Cube.marks g (w.2 i))

theorem amount_match (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hv : Legal F.protect F.ratio.val v.2) (he : (nodes w).image (Cube.item g) = nodes v)
    (c : ℝ) :
    Acceleration.Start.Transfer.amount c w = Acceleration.Start.Transfer.amount c v := by
  rw [← amount_turn g w c]
  exact amount_eq hf (Cube.legal g hw) hv ((Cube.nodes ..).trans he) c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
