module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Loss

/-! Choose the short length after the fixed geometry. The cubic volume reduction beats the angular count with wave amplitude equal to the inverse square of the length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Filter MeasureTheory Budget
open scoped Topology
variable {A K r d c Z : ℝ} {k₀ : ℕ} {s : Segment}

structure Ready (K A d c Z : ℝ) (k₀ : ℕ) : Prop where
  large : 2 ≤ k₀
  scale : K ≤ (2:ℝ)^k₀
  height : 8*A ≤ (2:ℝ)^k₀
  cost : portion Z k₀ * angularCost K A k₀ * (1/d) ≤ c/2

theorem ready (K A Z : ℝ) (d : ℝ) (hc : 0 < c) :
    ∀ᶠ k₀ : ℕ in atTop, Ready K A d c Z k₀ := by
  let P := Z * Normal.rate 2 1 1 (2*A) (2*K) * (1/d)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).const_mul P
  rw [mul_zero] at ht
  have hu := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop 2,hu.eventually_ge_atTop K,hu.eventually_ge_atTop (8*A),
    ht.eventually (gt_mem_nhds (half_pos hc))] with n hn hh hv h
  refine ⟨hn,hh,hv,le_trans (le_of_eq ?_) h.le⟩
  rw [inv_pow,portion,angularCost]
  unfold P
  field_simp

theorem Ready.box (h : Ready K A d c Z k₀) (hs : s.u+k₀ = s.v) :
    K*(2:ℝ)^s.u ≤ 2^s.v ∧ A*(2:ℝ)^s.u ≤ (2:ℝ)^s.v/8 := by
  rw [← hs,pow_add,mul_comm ((2:ℝ)^s.u)]
  exact ⟨mul_le_mul_of_nonneg_right h.scale (by positivity),
    by linarith only [mul_le_mul_of_nonneg_right h.height (show 0 ≤ (2:ℝ)^s.u by positivity)]⟩

theorem Ready.half (h : Ready K A d c Z k₀) (hs : s.u+k₀ = s.v) (hr : 1/2 ≤ r) :
    reserve r s ≤ 1/2 := by
  rw [reserve_of_length hs,one_div,← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hp := Nat.cast_le (α := ℝ) |>.mpr h.large
  push_cast at hp
  linarith only [mul_le_mul hr hp (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ r)]

theorem Ready.small {P Q : ℝ} (h : Ready K A d c Z k₀)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hZ : 0 < Z) (hp : 0 ≤ P) (hq : Q ≤ 1/d * P) :
    portion Z k₀ * angularCost K A k₀ * Q ≤ c/2 * P := by
  have hα := Normal.rate_pos (by norm_num : (0:ℝ) ≤ 2) zero_lt_one
    (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ 2*A) (by positivity : 0 ≤ 2*K)
  have hu := portion_pos hZ k₀
  have hn : 0 ≤ angularCost K A k₀ := by unfold angularCost; positivity
  refine (mul_le_mul_of_nonneg_left hq (mul_nonneg hu.le hn)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.cost hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
