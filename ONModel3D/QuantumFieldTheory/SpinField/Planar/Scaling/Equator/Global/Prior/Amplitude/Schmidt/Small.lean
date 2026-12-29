module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The best level for small information

The entropy bound holds at every positive level. A moment of the logarithm
controls its tail, and one choice of level gives a power of the information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open Filter Real
open scoped Topology

variable {p : ℝ}

theorem tail_moment (hp : 1 < p) {y V : ℝ} (hV : 0 < V) :
    max 0 (y - V) ≤ max 0 y ^ p * V ^ (1-p) := by
  have hn : 0 ≤ max 0 y ^ p * V ^ (1-p) :=
    mul_nonneg (rpow_nonneg (le_max_left _ _) _) (rpow_nonneg hV.le _)
  refine max_le hn ?_
  rcases le_or_gt y V with h | h
  · linarith only [h,hn]
  have hy := hV.trans h
  rw [max_eq_right hy.le]
  have hm : V ^ (p-1) ≤ y ^ (p-1) := rpow_le_rpow hV.le h.le (by linarith only [hp])
  have he : V ^ (p-1) * V ^ (1-p) = 1 := by
    rw [← rpow_add hV,show p-1+(1-p) = 0 by ring,rpow_zero]
  have hyp : y ^ p = y * y ^ (p-1) := by
    rw [← rpow_one_add' hy.le (by linarith only [hp]),add_sub_cancel]
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (rpow_nonneg hV.le (1-p))) hy.le
  rw [he] at hs
  rw [hyp,mul_assoc]
  linarith only [hs,hV]

theorem exp_power {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    exp (-x) ≤ exp (s * log s - s) * x ^ (-s) := by
  rw [rpow_def_of_pos hx,← exp_add]
  refine exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hs)) hs.le
  rw [log_div hx.ne' hs.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hs.ne',mul_one] at h
  linarith only [h]

/-- A bound at every positive level becomes a power of the information `d`.
At `d = 0` the entropy vanishes. -/
theorem small (hp : 1 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S d K : ℝ, 0 ≤ d → 0 ≤ K →
    (∀ V > 0, S ≤ 9*V*d + 17*exp (-V) + 16*(K^p * V^(1-p))) →
      S ≤ C * (1+K) * d^(1-1/p) := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hs : 0 < p-1 := by linarith only [hp]
  let A := exp ((p-1) * log (p-1) - (p-1))
  have hA : 0 < A := exp_pos _
  refine ⟨25+17*A,by positivity,fun S d K hd hK h => ?_⟩
  have hK' : 0 < 1+K := by linarith only [hK]
  have hx (x : ℝ) (hx : 0 < x) :
      S ≤ 9*((1+K)*x)*d + (16+17*A)*(1+K)*x^(1-p) := by
    have hV := mul_pos hK' hx
    have h₀ := h _ hV
    have h₁ : exp (-((1+K)*x)) ≤ A * x^(1-p) := by
      have he : exp (-((1+K)*x)) ≤ exp (-x) := exp_le_exp.mpr (by
        nlinarith only [mul_nonneg hK hx.le])
      have hq := he.trans (exp_power hs hx)
      rwa [neg_sub] at hq
    have h₂ : K^p * ((1+K)*x)^(1-p) ≤ (1+K) * x^(1-p) := by
      rw [mul_rpow hK'.le hx.le,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hx.le _)
      have hr := mul_le_mul_of_nonneg_right
        (rpow_le_rpow hK (show K ≤ 1+K by linarith only) hp₀.le) (rpow_nonneg hK'.le (1-p))
      rwa [← rpow_add hK',add_sub_cancel,rpow_one] at hr
    have h₃ : A * x^(1-p) ≤ A * (1+K) * x^(1-p) := by
      nlinarith only [mul_nonneg (mul_nonneg hA.le hK) (rpow_nonneg hx.le (1-p))]
    linarith only [h₀,h₁,h₂,h₃]
  rcases hd.eq_or_lt with rfl | hd
  · have hq : 1 - 1/p ≠ 0 := by
      have : 1/p < 1 := (div_lt_one hp₀).mpr hp
      linarith only [this]
    rw [zero_rpow hq,mul_zero]
    have ht : Tendsto (fun x : ℝ => (16+17*A)*(1+K)*x^(1-p)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hs).const_mul ((16+17*A)*(1+K))
      rwa [neg_sub,mul_zero] at this
    refine ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun x hx₀ => ?_)
    have := hx x hx₀
    rwa [mul_zero,zero_add] at this
  have hh := hx (d^(-(1/p))) (rpow_pos_of_pos hd _)
  have h₁ : (d^(-(1/p)))^(1-p) = d^(1-1/p) := by
    rw [← rpow_mul hd.le]
    congr 1
    field_simp
    ring
  have h₂ : d^(-(1/p)) * d = d^(1-1/p) := by
    nth_rewrite 2 [← rpow_one d]
    rw [← rpow_add hd]
    congr 1
    ring
  rw [h₁] at hh
  refine hh.trans (le_of_eq ?_)
  rw [show 9*((1+K)*d^(-(1/p)))*d = 9*(1+K)*(d^(-(1/p))*d) by ring,h₂]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
