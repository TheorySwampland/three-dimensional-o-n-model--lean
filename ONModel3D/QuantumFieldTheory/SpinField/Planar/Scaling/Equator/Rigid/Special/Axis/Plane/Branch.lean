module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Turn

/-! The real boundary value of the normalized multiplier is real on
the lower edge. Crossing the pole on the upper edge adds a fixed
unimodular phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Complex

def branch (q y : ℝ) : ℂ :=
  if 0 ≤ y then 1 else ((-I) ^ (-(q:ℂ)))⁻¹ * I ^ (-(q:ℂ))

theorem branch_norm (q y : ℝ) : ‖branch q y‖ = 1 := by
  unfold branch
  split
  · exact norm_one
  rw [norm_mul,unit,one_mul,← ofReal_neg,norm_cpow_real,norm_I,Real.one_rpow]

theorem factor_real (q y : ℝ) :
    factor q y = branch q (1+y) * (↑(|1+y| ^ (-q)) : ℂ) := by
  rw [factor,show (1:ℂ)+y = ↑(1+y : ℝ) by simp]
  by_cases hy : 0 ≤ 1+y
  · have hne : (-I) ^ (-(q:ℂ)) ≠ 0 := by
      intro he
      have h := unit q
      rw [he,inv_zero,norm_zero] at h
      exact zero_ne_one h
    rw [branch,ite_eq_left hy,abs_of_nonneg hy,mul_ofReal_cpow _ hy,← mul_assoc,
      inv_mul_cancel₀ hne,one_mul,one_mul,ofReal_cpow hy,ofReal_neg]
  have hx := not_le.mp hy
  rw [branch,ite_eq_right hy,abs_of_neg hx,
    show -I * (↑(1+y : ℝ) : ℂ) = I * ↑(-(1+y) : ℝ) by rw [ofReal_neg]; ring,
    mul_ofReal_cpow _ (neg_nonneg.mpr hx.le),ofReal_cpow (neg_nonneg.mpr hx.le),
    ofReal_neg q,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
end
