module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Ring

/-! The Euclidean velocity on the thermal time slice pairs with
the Lorentzian jump. The two spatial slots acquire the factor i,
and the time slot remains real. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open QFTInfra.Foundation
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open MeasureTheory
open scoped Topology InnerProductSpace

def weight (V : Point 2 → Point 2) (s : ℝ) (f : Fin 3 → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin 3, V (Cylinder.point s z) j •
    ((if j = 2 then (1:ℂ) else Complex.I) * f (Axis.Purity.Insert.Rotation.π j) z)

theorem weight_axis (s : ℝ) (f : Fin 3 → ℂ → ℂ) (z : ℂ) :
    weight (fun _ => QFTInfra.CFT.axis 2) s f z = f 0 z := by
  simp [weight,Fin.sum_univ_three,QFTInfra.CFT.axis,Axis.Purity.Insert.Rotation.π,Equiv.swap_apply_def]

theorem weight_velocity (s : ℝ) (f : Fin 3 → ℂ → ℂ) (z : ℂ) :
    weight (velocity 1) s f z =
      s^2 • f 0 z - ‖z‖^2 • f 0 z +
        (2 * Complex.I * s) * (z.re • f 1 z + z.im • f 2 z) := by
  have hr : QFTInfra.Foundation.radius (Cylinder.point s z)^2 = ‖z‖^2 + s^2 := by
    rw [Planar.Stress.Geometry.radius_sq,Complex.sq_norm,Complex.normSq_apply]
    simp [dotProduct,Fin.sum_univ_three,Cylinder.point]
    ring
  simp only [weight,velocity,inv_one,Planar.Stress.WardFlux.specialField,hr,
    Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp [Cylinder.point,QFTInfra.CFT.axis,Axis.Purity.Insert.Rotation.π,Equiv.swap_apply_def,← Complex.coe_smul,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
