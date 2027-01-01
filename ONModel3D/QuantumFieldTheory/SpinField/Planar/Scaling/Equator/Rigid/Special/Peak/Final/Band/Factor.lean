module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Original

/-! Uniform prices for the moving length and volume ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

theorem curvature : Regular (fun p _ => p.s) :=
  Regular.fixed Moderate.variable_price fun p => (Real.norm_of_nonneg p.pos.le).le.trans p.curve.2

theorem level : Regular (fun p y => Q p.s (p.x y)) :=
  curvature.mul quadratic

theorem denominator : Regular (fun p y => D p.s (p.x y)) :=
  (Regular.const 1).add level

theorem parameter : Regular (fun p _ => p.u) :=
  Regular.fixed (Moderate.constant zero_le_one) fun p =>
    (Real.norm_of_nonneg p.path.1).le.trans p.path.2

theorem Chart.base (p : Chart) (y : Point 2) :
    1 ≤ D p.s (p.x y) := le_add_of_nonneg_right (Q_nonneg p.pos.le _)

theorem Chart.factor (p : Chart) (y : Point 2) :
    1 ≤ 1+p.u*Q p.s (p.x y) :=
  le_add_of_nonneg_right (mul_nonneg p.path.1 (Q_nonneg p.pos.le _))

theorem Chart.vertical (p : Chart) (y : Point 2) :
    1 ≤ 1+p.u^2*Q p.s (p.x y) :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Q_nonneg p.pos.le _))

theorem Chart.height (p : Chart) (y : Point 2) :
    1 ≤ U p.s (p.x y) p.u :=
  one_le_J (u := p.u^2) p.pos.le ⟨sq_nonneg _,by
    rw [sq]
    exact (mul_le_of_le_one_left p.path.1 p.path.2).trans p.path.2⟩ _

theorem factor : Regular (fun p y => 1+p.u*Q p.s (p.x y)) :=
  (Regular.const 1).add (parameter.mul level)

theorem radial : Regular (fun p y => J p.s (p.x y) p.u) :=
  denominator.divide factor Chart.factor

theorem vertical : Regular (fun p y => U p.s (p.x y) p.u) :=
  denominator.divide ((Regular.const 1).add ((parameter.pow 2).mul level)) Chart.vertical

theorem stretch : Regular (fun p y => Source.Motion.stretch p.s (p.x y) p.u) :=
  (Regular.const 1).add ((((Regular.const 2).mul level).mul
    ((Regular.const 1).sub parameter)).divide (denominator.mul factor) (fun p y =>
      one_le_mul_of_one_le_of_one_le (p.base y) (p.factor y)))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
