module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
import Mathlib.Tactic.Ring

/-! Products of real circle tests and evaluation in the independent pair law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral

theorem tensor_apply (f g : Angle) (z : (Site → Circle) × (Site → Circle)) :
    tensor f g z = f z.1 * g z.2 := rfl

theorem test_apply (p : XY.Charge Site) (z : Site → Circle) : test p z = XY.re (p z) := by
  change XY.re (p z * 1) = _
  rw [mul_one]

theorem tensor_mul (f g h k : Angle) : tensor f g * tensor h k = tensor (f*h) (g*k) := by
  ext z
  exact mul_mul_mul_comm (f z.1) (g z.2) (h z.1) (k z.2)

theorem test_mul (p q : XY.Charge Site) :
    test p * test q = (1/2:ℝ) • (test (p*q) + test (p/q)) := by
  ext z
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,test_apply,ContinuousMonoidHom.mul_apply,show (p/q) z = p z / q z from rfl,
    XY.real_mul,XY.real_div]
  ring

theorem test_inv (p : XY.Charge Site) : test p⁻¹ = test p := by
  ext z
  rw [test_apply,test_apply]
  change XY.re (p z)⁻¹ = _
  rw [XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]
  rfl

theorem test_norm (p : XY.Charge Site) : ‖test p‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z => ?_
  rw [test_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

theorem tensor_norm (f g : Angle) : ‖tensor f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun z => ?_
  rw [tensor_apply,norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem average_tensor (ν : Thermal.Bond.State) (p q : XY.Charge Site) :
    average ν (tensor (test p) (test q)) = NonGaussian.Dipole.corr ν p * NonGaussian.Dipole.corr ν q := by
  simp only [average,tensor_apply,test_apply]
  exact integral_prod_mul (μ := ν.toMeasure) (ν := ν.toMeasure)
    (fun σ => XY.re (p (XY.points Site σ))) (fun σ => XY.re (q (XY.points Site σ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
