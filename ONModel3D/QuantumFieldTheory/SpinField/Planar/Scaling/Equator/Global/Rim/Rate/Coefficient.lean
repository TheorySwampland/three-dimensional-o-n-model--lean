module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The relative height at the corner is quadratic. Choosing the opening
small makes the total coefficient beat the growth of a doubled square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real Filter
open scoped Topology

variable {q q₀ c C D L δ : ℝ}

theorem tip_ratio (hc : 0 < c) (hq : 0 < q) (hl : q ≤ q₀) (ht : 2*q₀ ≤ c) :
    2/c*q^2 ≤ q₀ := by
  have h : 2*q ≤ c := (mul_le_mul_of_nonneg_left hl zero_le_two).trans ht
  calc
    2/c*q^2 = (2*q/c)*q := by ring
    _ ≤ 1*q := mul_le_mul_of_nonneg_right ((div_le_one hc).mpr h) hq.le
    _ ≤ q₀ := by simpa only [one_mul] using hl

theorem tip_scale (hc : 0 < c) (r q : ℝ) : 2/c*q^2*(c*r) = 2*q^2*r := by
  field_simp

theorem tip_power (hc : 0 < c) (hq : 0 < q) (hl : q ≤ q₀) :
    (2/c*q^2)^(1/4:ℝ) ≤ (2/c)^(1/4:ℝ)*q₀^(1/4:ℝ)*q^(1/4:ℝ) := by
  rw [sq,mul_rpow (by positivity) (by positivity),mul_rpow hq.le hq.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_le_rpow hq.le hl (by norm_num)) (by positivity)) (by positivity)

/-- Coefficient of the old bound after one expansion. -/
def factor (c C L q₀ : ℝ) : ℝ :=
  (1/2:ℝ)^(1/4:ℝ) + (4*(2/c)^(1/4:ℝ) + C*L)*q₀^(1/4:ℝ)

theorem factor_nonneg (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L) (hq : 0 < q₀) :
    0 ≤ factor c C L q₀ := by
  unfold factor
  positivity

theorem cutoff (hc : 0 < c) (hδ : 0 < δ) (C L : ℝ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ δ ∧ 2*q₀ ≤ c ∧ factor c C L q₀ * (2:ℝ)^(1/5:ℝ) < 1 := by
  have h₀ : factor c C L 0 * (2:ℝ)^(1/5:ℝ) < 1 := by
    rw [factor,zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,add_zero,
      div_rpow zero_le_one zero_le_two,one_rpow,one_div,inv_mul_lt_iff₀ (by positivity),mul_one]
    exact rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have ht : ContinuousAt (fun u => factor c C L u * (2:ℝ)^(1/5:ℝ)) 0 :=
    (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_rpow_const _ _ (.inr (by norm_num))))).mul continuousAt_const
  have h : ∀ᶠ q₀ : ℝ in 𝓝[>] 0,
      0 < q₀ ∧ q₀ ≤ δ ∧ 2*q₀ ≤ c ∧ factor c C L q₀ * (2:ℝ)^(1/5:ℝ) < 1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (half_pos hc)).filter_mono nhdsWithin_le_nhds,
      ht.continuousWithinAt.eventually (eventually_lt_nhds h₀)] with q hq h₁ h₂ h₃
    exact ⟨hq,h₁.le,by linarith only [h₂],h₃⟩
  exact h.exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
