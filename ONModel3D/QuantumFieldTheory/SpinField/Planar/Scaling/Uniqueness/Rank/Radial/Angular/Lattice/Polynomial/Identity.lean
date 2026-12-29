module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Polynomial.Definition
import Mathlib.Tactic.Ring

/-! Averaging the two orders of a quadratic insertion cancels
its imaginary cross terms under the replica change of angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral

private theorem half_sum (u v : Circle) :
    XY.re u * XY.re v = (1/2:ℝ) * (XY.re (u*v) + XY.re (u/v)) := by
  rw [XY.real_mul,XY.real_div]
  ring

theorem diagonal_apply (p : XY.Charge Site) (x y : Site → Circle) :
    tensor (test p) (test p) (x/y,x*y) =
      (1/2:ℝ) * (test (p*p) x + test (p*p) y) := by
  simp only [tensor_apply,test_apply,ContinuousMonoidHom.mul_apply,map_div,map_mul]
  rw [half_sum,show p x / p y * (p x * p y) = p x * p x from by
    rw [mul_left_comm,div_mul_cancel]]
  have he : p x / p y / (p x * p y) = (p y * p y)⁻¹ := by
    rw [← inv_div,div_div_eq_mul_div,mul_assoc,mul_div_cancel_left]
  rw [he]
  exact congrArg (fun r => (1/2:ℝ) * (XY.re (p x * p x) + r))
    (show XY.re (p y * p y)⁻¹ = XY.re (p y * p y) by
      rw [XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]; rfl)

private theorem split_test (p q : XY.Charge Site) (x y : Site → Circle) :
    test (p*q) (x/y) * test (p/q) (x*y) =
      (1/2:ℝ) * (XY.re (p x * p x / (q y * q y)) + XY.re (q x * q x / (p y * p y))) := by
  rw [test_apply,test_apply,half_sum]
  change (1/2:ℝ) * (XY.re ((p (x/y) * q (x/y)) * (p (x*y) / q (x*y))) +
    XY.re ((p (x/y) * q (x/y)) / (p (x*y) / q (x*y)))) = _
  have hh (r : XY.Charge Site) : r (x/y) * r (x*y) = r x * r x := by
    rw [map_div,map_mul,mul_left_comm,div_mul_cancel]
  have hd (r : XY.Charge Site) : r (x/y) / r (x*y) = (r y * r y)⁻¹ := by
    rw [map_div,map_mul,← inv_div,div_div_eq_mul_div,mul_assoc,mul_div_cancel_left]
  have h₁ (a b c d : Circle) : a*b*(c/d) = a*c*(b/d) := by
    rw [← mul_div_assoc,← mul_div_assoc,mul_right_comm]
  have h₂ (a b c d : Circle) : a*b/(c/d) = b*d*(a/c) := by
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_assoc a,mul_comm a]
  rw [h₁,h₂,hh,hd,hh,hd]
  simp only [div_eq_mul_inv]

theorem combo_apply (p q : XY.Charge Site) (x y : Site → Circle) :
    combo p q (x/y,x*y) =
      (1/2:ℝ) * (test (p*p) x * test (q*q) y + test (q*q) x * test (p*p) y) := by
  have hm := split_test p q x y⁻¹
  rw [div_inv_eq_mul,← div_eq_mul_inv,mul_comm (test (p*q) (x*y))] at hm
  simp only [combo,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,tensor_apply]
  rw [split_test,hm]
  simp only [test_apply,ContinuousMonoidHom.mul_apply,map_inv,← mul_inv,div_inv_eq_mul,
    XY.real_div,XY.real_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
