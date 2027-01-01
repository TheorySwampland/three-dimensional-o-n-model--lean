module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moving clock, translated center and physical
sensor breadth have polynomial variation on the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

theorem clock : Regular (fun p _ => exp p.t) :=
  Regular.fixed (Moderate.constant (exp_pos 1).le) fun p =>
    (Real.norm_of_nonneg (exp_pos _).le).le.trans (exp_le_exp.mpr p.shift.2)

theorem local_time : Regular (fun p y => Spatial.time p.t p.s (p.x y) p.u) := by
  have ht : Regular (fun p _ => p.t) :=
    Regular.fixed (Moderate.constant zero_le_one) fun p =>
      (Real.norm_of_nonneg p.shift.1).le.trans p.shift.2
  exact ht.add (vertical.logarithm Chart.height)

theorem center : Regular (fun p y => Spatial.center p.t p.s (p.x y) p.u) :=
  (clock.mul vertical).smul (parameter.smul original)

theorem root : Regular (fun p _ => √p.s) := by
  refine Regular.fixed Moderate.variable_price fun p => ?_
  rw [Real.norm_of_nonneg (sqrt_nonneg _),sqrt_le_iff]
  exact ⟨p.large.le,p.curve.2.trans (by rw [sq]; exact le_mul_of_one_le_right p.large.le p.one)⟩

theorem root_inv : Regular (fun p _ => (√p.s)⁻¹) := by
  refine Regular.fixed Moderate.variable_price fun p => ?_
  rw [← sqrt_inv,Real.norm_of_nonneg (sqrt_nonneg _),sqrt_le_iff]
  exact ⟨p.large.le,p.inverse.trans (by rw [sq]; exact le_mul_of_one_le_right p.large.le p.one)⟩

theorem width : Regular (fun p => Spatial.width p.t p.s p.u) := by
  have he (p : Chart) (y : Point 2) :
      Spatial.width p.t p.s p.u y = exp p.t * D p.s (p.x y) * (√p.s)⁻¹ /
        (1+p.u*Q p.s (p.x y))^2 := by
    change breadth _ _ (p.x y) _ = _
    rw [breadth,chartScale,exp_shiftTime _ p.pos.le,slot,quadratic_atPoint p.pos.le,
      div_eq_mul_inv (exp p.t * D p.s (p.x y))]
  change Regular (fun p y => Spatial.width p.t p.s p.u y)
  simp_rw [he]
  exact ((clock.mul denominator).mul root_inv).divide (factor.pow 2)
    (fun p y => one_le_pow₀ (p.factor y))

theorem inverse_width : Regular (fun p y => (Spatial.width p.t p.s p.u y)⁻¹) := by
  have he (p : Chart) (y : Point 2) :
      (Spatial.width p.t p.s p.u y)⁻¹ =
        (1+p.u*Q p.s (p.x y))^2 * √p.s / (exp p.t * D p.s (p.x y)) := by
    change (breadth _ _ (p.x y) _)⁻¹ = _
    rw [breadth,chartScale,exp_shiftTime _ p.pos.le,slot,quadratic_atPoint p.pos.le,
      inv_div,div_div_eq_mul_div]
  simp_rw [he]
  exact ((factor.pow 2).mul root).divide (clock.mul denominator)
    (fun p y => one_le_mul_of_one_le_of_one_le p.tread (p.base y))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
