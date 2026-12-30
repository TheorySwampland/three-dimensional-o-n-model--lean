module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint

/-! The controlled thermal reset is a self-adjoint contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Planar.Recovery.Plane
open Equator.Plane (data)

open Critical Filter Matrix UniqueCFT.Entropy
open Equator.Loop.Time.Light
open scoped Matrix.Norms.L2Operator

variable (β : ℕ → Length.Band)

variable (a : ℕ → Spacing) (X Z : Set ℂ) (hd : Disjoint X Z)

def reset : Ultra.operators Wave.Layer :=
  ⟨fun p => Hole.Project.T (Patch.total p) (Law.bits a X p)
      (Hole.Assembly.single (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p)),
    1, fun p => Hole.Project.T_norm_le_one (Hole.Assembly.single_normal (data (Surface.sample (β p.1) p.2.1))
      (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits_disjoint a X Z p hd))⟩

theorem reset_norm (p : Index) : ‖(reset β a X Z hd).val p‖ ≤ 1 :=
  Hole.Project.T_norm_le_one (Hole.Assembly.single_normal (data (Surface.sample (β p.1) p.2.1))
    (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits_disjoint a X Z p hd))

theorem reset_self (V : Ultrafilter Index) :
    IsSelfAdjoint (Ultra.operator V (reset β a X Z hd)) := by
  refine (Ultra.operator_adjoint (A := reset β a X Z hd) (B := reset β a X Z hd) V ?_).symm
  exact .of_forall fun _ => (Hole.Project.T_star _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
