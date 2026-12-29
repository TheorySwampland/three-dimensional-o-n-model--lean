module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! The radius-weighted price on a doubling annulus in logarithmic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology

theorem radial_log_window (f : ℝ → ℝ) (x : ℝ)
    (hi : IntegrableOn (fun r => r*f r) (Icc (exp x) (2*exp x))) :
    IntegrableOn (fun s => (exp s)^2 * f (exp s)) (Icc x (x+log 2)) ∧
      (∫ s in Icc x (x+log 2), (exp s)^2 * f (exp s)) =
        ∫ r in Icc (exp x) (2*exp x), r * f r := by
  have he : exp '' Icc x (x+log 2) = Icc (exp x) (2*exp x) := by
    rw [continuous_exp.image_Icc_of_strictMono exp_strictMono,exp_add,
      exp_log (by norm_num : (0:ℝ) < 2),mul_comm (exp x)]
  have hd (s : ℝ) (_ : s ∈ Icc x (x+log 2)) : HasDerivWithinAt exp (exp s) (Icc x (x+log 2)) s :=
    (hasDerivAt_exp s).hasDerivWithinAt
  have hu : (fun s => |exp s| • (exp s * f (exp s))) = fun s => (exp s)^2 * f (exp s) := by
    funext s
    rw [smul_eq_mul,abs_of_pos (exp_pos _),sq,mul_assoc]
  rw [← he] at hi ⊢
  rw [← hu]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
    exp_strictMono.injective.injOn (fun r => r*f r)).mp hi,
    (integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd
      exp_strictMono.injective.injOn (fun r => r*f r)).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
