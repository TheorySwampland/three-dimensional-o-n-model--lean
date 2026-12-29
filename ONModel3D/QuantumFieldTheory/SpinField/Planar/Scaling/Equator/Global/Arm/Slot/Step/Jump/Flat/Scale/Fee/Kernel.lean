module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Fee.Definition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! The inverse square root has finite angular mass at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
theorem kernel {k : ℝ} (hk : 0 < k) (B : ℝ) :
    IntegrableOn (fun b => B / √b) (Ioo 0 k) ∧
      (∫ b in Ioo 0 k, B / √b) = 2 * √k * B := by
  let p : ℝ := -(1/2)
  have hp : -1 < p := by unfold p; norm_num
  have hq : p + 1 = 1/2 := by unfold p; norm_num
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := k) hp
  have he : EqOn (fun b => B / √b) (fun b => B * b^p) (Ioo 0 k) := by
    intro b hb
    dsimp only [p]
    rw [sqrt_eq_rpow,div_eq_mul_inv,rpow_neg hb.1.le]
  have hi' : IntegrableOn (fun b => B * b^p) (Ioo 0 k) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).mp hi).const_mul B
  refine ⟨hi'.congr_fun he.symm measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he,integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hk.le,integral_rpow (.inl hp),hq,
    zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0),sub_zero,← sqrt_eq_rpow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee
end
