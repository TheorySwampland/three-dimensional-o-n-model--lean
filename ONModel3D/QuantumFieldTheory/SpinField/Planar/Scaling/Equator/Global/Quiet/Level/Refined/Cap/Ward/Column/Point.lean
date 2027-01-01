module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Response
import Mathlib.Tactic.Positivity

/-! A point in the disk pairs with every primary at the enclosing
sphere as if it were at the center. Only the inserted vector needs
energy three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Primary Eigen Lowest)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d D : ℝ} {r R : Spacing} {y z : ℂ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
variable (T : Component Q Δ)

theorem shifted (s : Radial.System Q Δ) (h : Vertex.Joint Q)
    (x : Point 2) (r : Spacing) (v : Stress.Insertion.Radial.Space K₁ Δ) :
    Annulus.Symmetry.Physical.Translation.shift s x (Vertex.chart s h 0 r v) = Vertex.chart s h x r v := by
  have he := Vertex.shift_insertion s h v x 0 r
  rw [zero_add,Vertex.insertion,Vertex.insertion,map_smul] at he
  exact smul_right_injective (Radial.Ambient Q) (inv_ne_zero (pow_pos r.property 3).ne') he

theorem centered (v : Primary K₁ Δ d) {x : Point 2} (hx : r.val + radius x ≤ R.val) :
    ⟪Vertex.chart T.system T.joint 0 R v.val,
      Vertex.insertion T.system T.joint T.vector x r⟫ =
      (R.val^3)⁻¹ * ⟪v.val,T.vector⟫ := by
  have hu := Vertex.response_shift T.system T.joint v.property.2 hx
    (Vertex.insertion_inside T.system T.joint T.vector 0 r)
  rw [Vertex.response_apply,Vertex.response_apply,Vertex.shift_insertion,zero_add] at hu
  have hr : r.val ≤ R.val := (le_add_of_nonneg_right (show 0 ≤ radius x from sqrt_nonneg _)).trans hx
  rw [mul_left_cancel₀ (pow_pos R.property 3).ne' hu,real_inner_comm,
    Vertex.insertion_pair T.system T.joint T.eigen hr
      (Vertex.chart_outside T.system 0 R T.joint v.val),
    Vertex.insertion,real_inner_smul_left,LinearIsometry.inner_map_map,real_inner_comm]

theorem point (v : Primary K₁ Δ d) (hy : r.val + radius (planeLift y-planeLift z) ≤ R.val) :
    ⟪Vertex.chart T.system T.joint (planeLift z) R v.val,T.insertion r y⟫ =
      -((R.val^3)⁻¹ * ⟪v.val,T.vector⟫) := by
  have he := (Annulus.Symmetry.Physical.Translation.shift T.system (planeLift z)).inner_map_map
    (Vertex.chart T.system T.joint 0 R v.val)
    (Vertex.insertion T.system T.joint T.vector (planeLift y-planeLift z) r)
  rw [shifted,Vertex.shift_insertion,sub_add_cancel,centered T v hy] at he
  rw [Component.insertion,inner_neg_right,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
