module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Uniform

/-! A fixed polynomial cost in the shape and exterior cutoffs
suffices for the actual close-cluster iteration. The required
elimination order is chosen after the common isolation margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Dyadic Filter

variable {P : FieldLaw 2} {Δ κ : ℝ}

theorem Expansion.short (h : Expansion P Δ) (hg : Relative (Reheat.profile P))
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1) (hκ : 0 ≤ κ) : Short P Δ κ := by
  intro N a _ α hα
  obtain ⟨D,hw⟩ := h N
  let J := max 1 ((2*(N:ℝ)^2 + 3 + D + 13)/α)
  have hJ : 1 ≤ J := le_max_left ..
  have hpay : 2*(N:ℝ)^2 + 3 + D + 13 ≤ α*J :=
    (div_le_iff₀' hα).mp (le_max_right ..)
  obtain ⟨m,K,R,ε,hK,hε,ht⟩ := hw J hJ
  have hK' := zero_lt_one.trans_le hK
  refine ⟨m+m,K*K,one_le_mul_of_one_le_of_one_le hK hK,?_⟩
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (4*K), eventually_far N,
    Table.lower hg N,ht,(tendsto_rpow_neg_atTop hα).eventually_le_const hε,
    (tendsto_rpow_atTop (half_pos hα)).eventually_ge_atTop 8,
    (tendsto_rpow_atTop (show 0 < α/8 by positivity)).eventually_ge_atTop R]
    with s hs hsK hf hz htest hsε hs₈ hsR x hx b hb A hA i hi k _ hk
  have hp := zero_lt_one.trans hs
  have hb' := hα.trans_le hb.1
  have hd : (2:ℝ)^k ≤ s ^ (3*b) := by
    simpa only [dilation,pow_zero,div_one] using (hk 0 (Nat.zero_le _)).2
  have hfit := fits hA hi hs hb' hf (hx i) hd
    (hs₈.trans (Real.rpow_le_rpow_of_exponent_le hs.le (by linarith only [hb.1])))
    (hsR.trans (Real.rpow_le_rpow_of_exponent_le hs.le (by linarith only [hb.1])))
  have hρ : 0 < 2^k * width s b := mul_pos (by positivity) hfit.small
  have hρ' : 2^k * width s b ≤ s ^ (-α) :=
    (width_upper hs hd).trans (Real.rpow_le_rpow_of_exponent_le hs.le
      (by linarith only [hb.1,hα]))
  obtain ⟨hm,hp'⟩ := htest x hx A i k _ hfit (hρ'.trans hsε)
  obtain ⟨r,hr,hrm,hrK,hf'⟩ := hm.geometric hρ hJ (by positivity)
  obtain ⟨u,hu,hum,huK,hg'⟩ := hp'.geometric hρ hJ (by positivity)
  have hden := (Real.rpow_pos_of_pos hp _).trans_le (hz x)
  obtain ⟨hc,hc'⟩ := x.costs A hs.le hΔ hΔ' hκ (width_lower hA hs hb') (hz x)
  refine ⟨r,u,1/2,_,_,hr,hu,by constructor <;> norm_num,Nat.add_le_add hrm hum,?_,
    combined_error hs.le hK hsK hρ hρ' hJ hc hc' hpay hr hu hrK huK,
    Table.marked_remainder hr hfit.small hden hf',Table.plain_remainder hu hfit.small hg'⟩
  rw [price_append]
  exact mul_le_mul hrK huK (zero_le_one.trans (price_ge hu)) hK'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
