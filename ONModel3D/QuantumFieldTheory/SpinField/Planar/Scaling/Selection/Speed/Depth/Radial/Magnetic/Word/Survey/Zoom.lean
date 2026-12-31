module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Level

/-! Choose one cutoff for a quadratic amplification and a
polynomial moment bound. A fixed multiplicative constant is
absorbed by increasing the target exponential precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Filter
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology
variable {C B : ℝ} {b d D : ℕ}

theorem zoom (hC : 0 ≤ C) (hB : 1 ≤ B) (hb : 1 ≤ b) (D d : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop, ∃ t ≥ (1:ℝ),
      t^2 * (A⁻¹)^j + t⁻¹ * (C * stageWeight d (D*b^j)) ≤ (B⁻¹)^j := by
  obtain ⟨A,hA,h⟩ := level (show 0 ≤ C+1 by positivity) hB hb D d
  have ht := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) hB
  refine ⟨A^2,one_le_pow₀ hA,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨t,ht₀,ht₁⟩ := hj
  let W := stageWeight d (D*b^j)
  have hw : 1 ≤ W := Meet.Reading.Orbit.weight_one _ _
  have hn := zero_lt_one.trans_le hw
  have he := ht₁.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht))
  have h₁ : t * (A⁻¹)^j ≤ 1 :=
    (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht₀.le)
      (mul_nonneg (by positivity) hn.le))).trans he
  have h₂ : t⁻¹ * ((C+1)*W) ≤ 1 := (le_add_of_nonneg_left (by positivity)).trans he
  rw [inv_mul_le_iff₀ ht₀,mul_one] at h₂
  have h₃ := (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC) hw).trans h₂
  refine ⟨t,h₃,le_trans (add_le_add ?_ ?_) (ht₁.trans ?_)⟩
  · rw [← inv_pow,pow_right_comm _ 2 j,← mul_pow]
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) h₁
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hn.le) (inv_nonneg.mpr ht₀.le)
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (zero_lt_one.trans_le hB)
      (le_mul_of_one_le_left (zero_le_one.trans hB) (by norm_num : (1:ℝ) ≤ 2))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
