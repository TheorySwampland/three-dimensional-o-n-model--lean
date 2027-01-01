module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Connected

/-! A quartic annulus pays the cubic error cost for both tested
powers and every choice of physical marker. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Real Filter
open scoped Topology

def variationCost (H c : ℝ) (j : ℕ) :=
  let t := thickness 4 j
  2*(H * (1+(t:ℝ))^2 * exp (-(c*((t:ℝ)-((t/2:ℕ):ℝ)))))

theorem cubic {H c : ℝ} (hH : 0 < H) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, variationCost H c j ≤ exp (-2 * (j:ℝ)^3) := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((8*H+10)/(c/2))] with j hj hh
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hg : ((j^4/2:ℕ):ℝ) * 2 ≤ (j:ℝ)^4 := by exact_mod_cast Nat.div_mul_le_self (j^4) 2
  have h₀ : 1 + (j:ℝ)^4 ≤ 2 * (j:ℝ)^4 := by linarith [one_le_pow₀ (n := 4) h]
  have h₁ : 8*H ≤ exp (8*H) := by linarith only [add_one_le_exp (8*H)]
  have h₂ : (j:ℝ)^8 ≤ exp (8*j) := by
    rw [show (8:ℝ) * j = (8:ℕ) * (j:ℝ) by norm_num,exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (j:ℝ)]) _
  have h₃ : 8*H+10 ≤ c/2*j := by
    rw [mul_comm (c/2)]
    exact (div_le_iff₀ (half_pos hc)).mp hh
  simp only [variationCost,thickness,max_eq_right hj,Nat.cast_pow]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 2) hH.le) zero_le_two)
      (exp_pos _).le).trans ?_
  rw [show 2*(H*(2*(j:ℝ)^4)^2) = 8*H*(j:ℝ)^8 by ring]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h₃ (pow_nonneg (Nat.cast_nonneg j) 3),
    mul_le_mul_of_nonneg_left hg hc.le,
    le_self_pow₀ h (by decide : (3:ℕ) ≠ 0),
    le_mul_of_one_le_right hH.le (one_le_pow₀ h (n := 3))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
