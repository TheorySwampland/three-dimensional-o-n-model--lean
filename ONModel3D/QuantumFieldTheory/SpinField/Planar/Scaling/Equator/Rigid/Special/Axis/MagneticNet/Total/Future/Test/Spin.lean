module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides

/-! Both real components suffice to test a vector-valued magnetic distribution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical
open Recovery.Plane (future)

theorem future_spin_test_zero (L : SpinTest 2 →L[ℝ] ℂ)
    (h : ∀ (i : Fin 2) (f : RealTest), HasCompactSupport ⇑f → tsupport ⇑f ⊆ future →
      L (componentTest i f) = 0) (F : SpinTest 2)
    (hF : HasCompactSupport ⇑F) (hfuture : tsupport ⇑F ⊆ future) :
    L F = 0 := by
  rw [← sum_component_project F, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h i (projectTest i F) (hasCompactSupport_projectTest hF i)
      ((tsupport_projectTest_subset i F).trans hfuture)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
