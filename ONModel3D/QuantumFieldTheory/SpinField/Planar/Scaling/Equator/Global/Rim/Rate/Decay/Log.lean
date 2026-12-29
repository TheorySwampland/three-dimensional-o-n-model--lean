module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The logarithmic loss in the annular sum can be absorbed into
any strict power below one, with a cost depending only on the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real

theorem log_power {ν : ℝ} (hν : ν < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → q*(1+|log q|) ≤ C*q^ν := by
  have he := sub_pos.mpr hν
  refine ⟨1 + (1-ν)⁻¹,by positivity,fun q hq hq' => ?_⟩
  have hp := rpow_le_rpow_of_exponent_ge hq hq' hν.le
  rw [rpow_one] at hp
  have hl := neg_rpow_div_le_log hq.le he
  rw [neg_sub,rpow_sub_one hq.ne',neg_div,neg_le] at hl
  rw [abs_of_nonpos (log_nonpos hq.le hq'),mul_add,mul_one]
  refine (add_le_add hp (mul_le_mul_of_nonneg_left hl hq.le)).trans_eq ?_
  rw [← mul_div_assoc,mul_div_cancel₀ _ hq.ne',div_eq_inv_mul,add_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
