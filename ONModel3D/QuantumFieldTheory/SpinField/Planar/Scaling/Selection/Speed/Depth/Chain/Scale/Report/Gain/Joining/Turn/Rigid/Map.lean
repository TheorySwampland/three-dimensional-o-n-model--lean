module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Picture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place

/-! A signed spatial permutation followed by a translation on the same enumeration of a diagram. The sign uses only the colour action, while all geometric radii are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical

structure Rigid where
  turn : Group3
  offset : Point 2

namespace Rigid

variable (R : Rigid)

def point (x : Point 2) := point_linear R.turn.1 x + R.offset

def sphere (q : Flow.Sphere) : Flow.Sphere := (R.point q.1,q.2)

def item (i : Item) := Placement.shift R.offset (Cube.item R.turn i)

def family (w : Flow.Family) : Flow.Family := ⟨w.1,R.item ∘ w.2⟩

theorem family_eq (w : Flow.Family) :
    R.family w = Placement.translate R.offset (Cube.family R.turn w) := rfl

theorem injective : Function.Injective R.point :=
  fun _ _ he => (point_linear R.turn.1).injective (add_right_cancel he)

theorem sub (x y : Point 2) :
    R.point x - R.point y = point_linear R.turn.1 (x-y) := by
  rw [point,point,add_sub_add_right_eq_sub,map_sub]

theorem gap (x y : Point 2) :
    QFTInfra.Foundation.radius (R.point x - R.point y) = QFTInfra.Foundation.radius (x-y) := by
  rw [R.sub,Cube.radius_spin]

theorem center (i : Item) : (R.item i).center = R.point i.center := by
  rw [item,Placement.center_shift,Cube.center_item,point]

theorem first (i : Item) : (R.item i).first = i.first := by
  rw [item,Placement.first_shift,Cube.first]

theorem last (i : Item) (B : ℝ) : (R.item i).last B = i.last B := by
  rw [item,Placement.last_shift,Cube.last]

theorem marks (i : Item) : (R.item i).marks = i.marks := by
  rw [item,Placement.marks_shift,Cube.marks]

theorem height (i : Item) : (R.item i).height = i.height := by cases i <;> rfl

theorem hole (i : Item) (A : ℝ) : (R.item i).hole A = i.hole A := by
  rw [item,Placement.hole_shift,Cube.hole]

theorem node_image (w : Flow.Family) : nodes (R.family w) = (nodes w).image R.item := by
  rw [nodes,nodes,image_image]
  rfl

theorem join (w v : Flow.Family) :
    R.family (Flow.join w v) = Flow.join (R.family w) (R.family v) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change R.item (Fin.append w.2 v.2 i) = Fin.append (R.item ∘ w.2) (R.item ∘ v.2) i
  cases i using Fin.addCases <;> simp

end Rigid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
