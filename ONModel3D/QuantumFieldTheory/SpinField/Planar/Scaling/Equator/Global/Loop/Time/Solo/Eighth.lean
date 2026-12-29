module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive power of the aperture gains the small density factor
when the angular law is integrated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Selection.FiniteArm

variable {p ε : ℝ}

theorem eighth (hp : 0 < p) (he : 0 < ε) :
    Integrable (fun z => (ε*z)^(1/8:ℝ)) (Potential.Power.law p) ∧
      (∫ z, (ε*z)^(1/8:ℝ) ∂Potential.Power.law p) ≤ 8*p*ε^(1/8:ℝ) := by
  have hm := Potential.Power.moment hp (q := 1/8) (by linarith)
  have heq : (fun z : ℝ => (ε*z)^(1/8:ℝ)) =ᵐ[Potential.Power.law p]
      (fun z : ℝ => ε^(1/8:ℝ)*z^(1/8:ℝ)) := by
    filter_upwards [Potential.Power.support p] with z hz
    exact mul_rpow he.le hz.1.le
  refine ⟨(hm.const_mul _).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_const_mul,Potential.Power.integral hp,slopeMoment]
  have hr : (∫ z in Ioc (0:ℝ) 1, p*z^(p-1)*z^(1/8:ℝ)) = p * (1/(p+1/8)) := by
    have h : -1 < p - 1 + 1/8 := by linarith
    have hv := integral_power h zero_le_one
    rw [one_rpow,show p-1+1/8+1 = p+1/8 by ring] at hv
    rw [← hv,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    rw [mul_assoc,← rpow_add hz.1]
  rw [hr,mul_comm (8*p)]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg he.le _)
  rw [mul_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by linarith)) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
