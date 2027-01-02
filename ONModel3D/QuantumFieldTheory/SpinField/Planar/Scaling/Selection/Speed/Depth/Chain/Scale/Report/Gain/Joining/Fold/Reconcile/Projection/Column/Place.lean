module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern

/-! At center zero the exact lattice rotation and rotation before
rounding differ by at most one site. The color, reference distance,
and order of every leg agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset Critical Network
open Flow.Mark.Group (pattern)
open Lag.Axis (list)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Reconcile.Cubic (turnMark sign)
open scoped Classical

variable (a : Group3) (τ r : Spacing) (v : Flow.Pattern)

def leg (i : Fin v.size) : Signal.Mark :=
  Relay.Layout.mark 0 τ r (v.point i) (v.color i)

theorem sign_list :
    sign a (list τ r v) = factor a.2 v.color := by
  rw [Cubic.sign_map,list,List.map_ofFn,Fin.prod_ofFn]
  rfl

theorem displacement (i : Fin v.size) :
    (leg τ r (pattern a v) i).2 = (turnMark a (leg τ r v i)).2 ∧
    ‖(leg τ r (pattern a v) i).1 - (turnMark a (leg τ r v i)).1‖ ≤ 1 := by
  refine ⟨rfl,?_⟩
  have h := Cubic.rounded (Relay.Layout.mesh r) a.1 0 (v.point i)
  have h₀ : Collision.cell (Relay.Layout.mesh r) 0 = 0 := by
    funext i
    simp [Collision.cell]
  rw [zero_add,h₀,zero_add] at h
  simp only [leg,Relay.Layout.mark,Relay.Layout.point,turnMark,zero_add]
  exact h

theorem list_turned :
    (list τ r v).map (turnMark a) = List.ofFn (turnMark a ∘ leg τ r v) := by
  rw [list,List.map_ofFn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
