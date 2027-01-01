module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Disk
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pulling an unnormalized planar density back to the unit disk cancels the cubic weight against the area and the conformal lapse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal

open Filter MeasureTheory Real Set Metric
variable {R : ℝ}

theorem integral (w : ℂ) (hR : 0 < R) (f : ℂ → ℝ) :
    (∫ y in ball w R, f y) = ∫ y in ball (0:ℂ) 1, R^2 * f (R • y + w) := by
  let g := (ball w R).indicator f
  have he : (∫ z, g z) = ∫ y, R^2 * g (R • y + w) := by
    let h := fun z => g (z+w)
    change _ = ∫ y, R^2 * h (R • y)
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume h R (hR := hR.le),
      Complex.finrank_real_complex,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ hR.ne')]
    exact (integral_add_right_eq_self g w).symm
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  refine he.trans (integral_congr_ae (.of_forall fun y => ?_))
  dsimp only
  have hy : R • y + w ∈ ball w R ↔ y ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hR.le,
      mem_ball,dist_zero_right,mul_lt_iff_lt_one_right hR]
  by_cases h : y ∈ ball (0:ℂ) 1
  · rw [indicator_of_mem h,show g (R • y + w) = _ from indicator_of_mem (hy.mpr h) f]
  rw [indicator_of_notMem h,show g (R • y + w) = 0 from indicator_of_notMem (mt hy.mp h) f,
    mul_zero]

theorem scale (w : ℂ) (hR : 0 < R) (f F : ℂ → ℝ)
    (h : ∀ z, F z = R^3 * f (R • z + w)) :
    (∫ y in ball w R, Ward.weight w R y * f y) =
      ∫ y in ball (0:ℂ) 1, Ward.weight 0 1 y * F y := by
  rw [integral w hR]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [h,Ward.weight,Ward.weight,sub_zero,add_sub_cancel_right,
    norm_smul,Real.norm_of_nonneg hR.le]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal
end
