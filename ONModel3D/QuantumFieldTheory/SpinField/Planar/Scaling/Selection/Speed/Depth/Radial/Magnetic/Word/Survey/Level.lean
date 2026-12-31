module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Envelope

/-! At every fixed moment order the truncation level can be
selected exponentially in the zoom. This keeps the requested
exponential precision after paying for the input window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Filter
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology

private theorem cancel {r x : ℝ} (hr : 0 < r) (j : ℕ) :
    r^j * ((x*r)⁻¹)^j = (x⁻¹)^j := by
  rw [← mul_pow,mul_inv,mul_left_comm,mul_inv_cancel₀ hr.ne',mul_one]

theorem level {C B : ℝ} (hC : 0 ≤ C) (hB : 1 ≤ B) {b : ℕ} (hb : 1 ≤ b) (D d : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ᶠ j in atTop, ∃ t > (0:ℝ),
      t * (A⁻¹)^j + t⁻¹ * (C * stageWeight d (D*b^j)) ≤ ((2*B)⁻¹)^j := by
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  let r := (b:ℝ)^d
  let s := 4 * B * r
  have h₂ : 1 ≤ 4 * B := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  have h₃ : 1 ≤ s := one_le_mul_of_one_le_of_one_le h₂ (one_le_pow₀ h₁)
  have hr : 0 < r := zero_lt_one.trans_le (one_le_pow₀ h₁)
  have hs := zero_lt_one.trans_le h₃
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨4*B*s,one_le_mul_of_one_le_of_one_le h₂ h₃,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (1+C*(D+1:ℝ)^d))] with j hj
  refine ⟨s^j,pow_pos hs j,?_⟩
  have hw : stageWeight d (D*b^j) ≤ (D+1:ℝ)^d * r^j := by
    dsimp only [stageWeight,r]
    rw [pow_right_comm (b:ℝ) d j,← mul_pow,add_mul,one_mul,Nat.cast_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (one_le_pow₀ h₁)) _
  calc
    _ ≤ s^j * ((4*B*s)⁻¹)^j + (s^j)⁻¹ * (C * ((D+1:ℝ)^d * r^j)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw hC) (by positivity))
    _ = (1+C*(D+1:ℝ)^d) * ((4*B)⁻¹)^j := by
      rw [cancel hs,← inv_pow,← mul_assoc C,mul_comm (C * _),← mul_assoc (s⁻¹ ^ j),
        mul_comm (s⁻¹ ^ j),show s = 4*B*r from rfl,cancel hr]
      ring
    _ ≤ 2^j * ((4*B)⁻¹)^j := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = _ := by rw [show 4*B = 2*B*2 by ring,cancel (by norm_num : (0:ℝ)<2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
