module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Point

/-! On the positive edge the denominator stays positive and the real trajectory stays inside the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

variable {a b z x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.Ioo (-a) b) (hz : 0 < z)

include ha hb hz

theorem center_pos : 0 < center a b z := by unfold center; positivity

theorem bottom : |skew a b z| ≤ max a⁻¹ b⁻¹ := by
  rw [skew,abs_div,abs_of_pos (by positivity : 0 < a*z+b)]
  rcases le_total 1 z with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (le_max_left _ _)
    rw [← one_div,div_le_div_iff₀ (by positivity) ha]
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  apply le_trans _ (le_max_right _ _)
  rw [← one_div,div_le_div_iff₀ (by positivity) hb]
  nlinarith

include hx

theorem skew_pos : 0 < 1 + skew a b z*x := by
  have he := sub_pos.mpr hx.2
  have h₁ := center_pos ha hb hz
  have h₂ := past_pos ha hb hx
  have hp : 0 < 1+z*past a b x := by positivity
  rw [split ha hb hx (by positivity)] at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem position_inside :
    offset a b z + (z/center a b z^2) * (x/(1+skew a b z*x)) ∈ Set.Ioo (-a) b := by
  rw [← position ha hb hx (by positivity) (skew_pos ha hb hx hz)]
  have hp := past_pos ha hb hx
  have ht := mul_pos hz hp
  have hd : 0 < 1+z*past a b x := by positivity
  rw [Set.mem_Ioo,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · nlinarith only [mul_pos (add_pos ha hb) ht]
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
