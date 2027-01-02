module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Exponential

/-! A number of doublings fitting inside the gap suffices for the required higher decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Filter Real
open scoped Topology

variable {b D ε γ c C T α₀ A B K η H : ℝ} {p j n : ℕ}

theorem scaled_cost (he : D < p) (A b : ℝ) :
    ∀ᶠ T : ℝ in atTop, A*(b/T)^p ≤ T^(-D) := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr he)).eventually_ge_atTop (A*b^p),
    eventually_gt_atTop (0:ℝ)] with T ht hT
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hT _),← Real.rpow_natCast T p,
    ← Real.rpow_add hT,neg_add_eq_sub]
  exact ht

theorem scale_index (hT : 16 ≤ T) :
    ∃ n : ℕ, 16*(2:ℝ)^n ≤ T ∧ (2:ℝ)⁻¹ ^ n ≤ 32/T := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    (show 1 ≤ T/16 by linarith only [hT]) (one_lt_two : (1:ℝ)<2)
  refine ⟨n,by linarith only [hn],?_⟩
  have ht : 0 < T := by linarith only [hT]
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) ht]
  rw [pow_succ] at hn'
  linarith only [hn']

theorem dyadic_cost (hc : 0 ≤ C) (he : 0 < ε) (hp : D*4 < p) :
    ∀ᶠ T : ℝ in atTop, ∃ n : ℕ, 16*(2:ℝ)^n ≤ T ∧
      C*(Real.sqrt (exp (-(T^ε))) + ((2:ℝ)⁻¹ ^ p)^n) ≤ (T^(-D))^4 := by
  filter_upwards [exponential he (by norm_num : (0:ℝ) < 1/2) (2*C) (D*4),
    scaled_cost hp (2*C) 32,eventually_ge_atTop (16:ℝ)] with T hx hy ht
  obtain ⟨n,hn,hz⟩ := scale_index ht
  have ht' : 0 < T := by linarith only [ht]
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz p)
    (by positivity : 0 ≤ 2*C)).trans hy
  refine ⟨n,hn,?_⟩
  rw [half_exp,← pow_mul,mul_comm p, pow_mul,← Real.rpow_mul_natCast ht'.le]
  push_cast
  rw [neg_mul]
  linarith only [hx,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
