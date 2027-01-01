module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Mass

/-! A simultaneous action rotates heights about the origin, changes
the colours, and leaves the scale and length of every chain intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear point_linear_apply)
open Letter.Packet.Field.Annulus.Symmetry (radius_point)

variable (g h : Group3)

def item : Item → Item :=
  Sum.map (fun z => (point_linear g.1 z.1,z.2.1,g.2.perm z.2.2))
    (fun z => (point_linear g.1 z.1,z.2))

theorem item_mul (x : Item) : item g (item h x) = item (g*h) x := by
  have he (z : Point 2) : point_linear g.1 (point_linear h.1 z) = point_linear (g*h).1 z := by
    simp only [point_linear_apply,Prod.fst_mul,map_mul]
    rfl
  cases x <;> simp only [item,Sum.map_inl,Sum.map_inr,he]; rfl

theorem item_one (x : Item) : item 1 x = x := by
  have he (z : Point 2) : point_linear (1 : Group3).1 z = z := by
    rw [point_linear_apply,Prod.fst_one,map_one]
    rfl
  cases x <;> simp only [item,Sum.map_inl,Sum.map_inr,he]; rfl

theorem injective : Function.Injective (item g) :=
  Function.LeftInverse.injective (g := item g⁻¹) fun x => by rw [item_mul,inv_mul_cancel,item_one]

theorem center_item (x : Item) : (item g x).center = point_linear g.1 x.center := by
  cases x <;> rfl

theorem first (x : Item) : (item g x).first = x.first := by cases x <;> rfl

theorem last (x : Item) (B : ℝ) : (item g x).last B = x.last B := by cases x <;> rfl

theorem hole (x : Item) (A : ℝ) : (item g x).hole A = x.hole A := by cases x <;> rfl

theorem marks (x : Item) : (item g x).marks = x.marks := by cases x <;> rfl

theorem gap (x y : Item) :
    QFTInfra.Foundation.radius ((item g x).center - (item g y).center) = QFTInfra.Foundation.radius (x.center-y.center) := by
  rw [center_item,center_item,← map_sub,radius_spin]

theorem within (A B : ℝ) (x y : Item) :
    Within A B (item g x) (item g y) ↔ Within A B x y := by
  rw [Within,Within,gap,last,hole]

theorem free (A B : ℝ) (x y : Item) :
    Free A B (item g x) (item g y) ↔ Free A B x y := by
  rw [Free,Free,within,within,Apart,Apart,gap,last,last]

theorem clear (A B : ℝ) (x : Item) :
    Mark.Tree.Clear A B (item g x) ↔ Mark.Tree.Clear A B x := by
  rw [Mark.Tree.Clear,Mark.Tree.Clear,Mark.Tree.Surround,Mark.Tree.Surround,
    center_item,radius_spin,hole,last]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
