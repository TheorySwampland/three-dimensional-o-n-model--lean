module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Gate
import Mathlib.Tactic.Linarith

/-! Both factors of the spherical cutoff depend only on
the quadratic radial coordinate. Its gate estimates also
control the density after the radial change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Sphere (chord)

theorem opposite (p : Chart) (y : Point 2) :
    1-chord 0 (atPoint p.s (p.x y))/4 = (D p.s (p.x y))⁻¹ := by
  rw [Source.Cap.opposite_origin,quadratic_atPoint p.pos.le,D]

theorem near (p : Chart) (y : Point 2) :
    chord 0 (atPoint p.s (p.x y))/4 = 1 - (D p.s (p.x y))⁻¹ := by
  linarith only [opposite p y]

theorem window : Regular (fun p y => Source.Cap.window p.n (atPoint p.s (p.x y))) := by
  simp only [Source.Cap.window,near,sub_sub_cancel]
  have h := denominator.inv Chart.base
  exact ((Regular.const 1).sub h).gate.mul h.gate

theorem jac : Regular (fun p y => jacobian p.t p.s (p.x y) p.u) :=
  ((clock.mul radial).pow 3).mul stretch

theorem jac_one (p : Chart) (y : Point 2) :
    1 ≤ jacobian p.t p.s (p.x y) p.u :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le p.tread (one_le_J p.pos.le p.path _)))
    (stretch_range p.pos.le _ p.path).1

theorem temperature : Regular (fun p _ => exp (6*p.t)) :=
  Regular.fixed (Moderate.constant (exp_pos 6).le) fun p =>
    (Real.norm_of_nonneg (exp_pos _).le).le.trans (exp_le_exp.mpr (by linarith only [p.shift.2]))

theorem density : Regular (fun p y =>
    Spatial.density p.n p.t p.s (p.x y) p.u / jacobian p.t p.s (p.x y) p.u) :=
  (window.mul (temperature.mul (radial.pow 6))).divide jac jac_one

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
