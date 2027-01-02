module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen

/-! Place each descendant in a half-cell at the physical mesh. The union of the daughters is contained in the corresponding parent cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}

def cell (a : ℝ) (x : Point 2) (z : Site) : Set (Point 2) :=
  {w | dist (w+x) (Shield.Lattice.axis a z) ≤ a/2}

theorem cell_child (ha : 0 < a) (x : Point 2) (z : Site) (d : ↥(box m)) :
    cell a x (child m z d) ⊆ cell (a * width m) x z := by
  intro w hw
  rw [cell,Set.mem_ofPred_eq,← axis_mul]
  refine (dist_triangle _ (Shield.Lattice.axis a (child m z d)) _).trans ((add_le_add hw
    (axis_dist ha _ _).le).trans ?_)
  rw [dist_eq_norm,child,add_sub_cancel_left]
  have hd := mul_le_mul_of_nonneg_left (mem_box_norm.mp d.property) ha.le
  unfold width
  push_cast
  linarith only [hd]

theorem cell_level (ha : 0 < a) (x : Point 2) (z : Site) (i : ℕ) (d : ↥(box m)) :
    cell (a * (width m:ℝ)^i) x (child m z d) ⊆
      cell (a * (width m:ℝ)^(i+1)) x z := by
  rw [pow_succ,← mul_assoc]
  exact cell_child (mul_pos ha (pow_pos (Nat.cast_pos.mpr (width_pos _)) _)) x z d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
