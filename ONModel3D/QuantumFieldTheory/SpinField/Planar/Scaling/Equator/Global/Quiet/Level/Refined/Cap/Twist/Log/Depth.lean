module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Depth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each depth interval the logarithmic loss depends at most
polynomially on the depth. The physical comparison parameter is
at least the corresponding power of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Filter Real
open scoped Topology

variable {k n : ℕ} {u c s : ℝ}

def loss (u : ℝ) (m : ℕ) := (1+|log u|)^m

theorem basic (hk : 0 < k) (hc : c ≤ 1/16) : c * Fan.width k 0 ≤ 1 := by
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have he : Fan.width k 0 ≤ 2*π := by
    unfold Fan.width count
    simp only [pow_zero,mul_one]
    exact div_le_self (by positivity) h₁
  have hv := mul_le_mul_of_nonneg_right hc (Fan.positive hk 0).le
  linarith only [hv,he,Real.pi_lt_four]

theorem level (hk : 0 < k) (hc : c ≤ 1/16) (h : Fan.Height k n c u) :
    u ≤ 1/(2:ℝ)^n := by
  refine h.high.trans ?_
  rw [Fan.level,← mul_assoc,div_pow,one_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (basic hk hc) (by positivity)

theorem depth (hk : 0 < k) (hc : c ≤ 1/16) (hs : 0 < |s|) (h : Fan.Height k n c |s|⁻¹) :
    (2:ℝ)^n ≤ |s| := by
  have hh := level hk hc h
  rw [one_div] at hh
  exact (inv_le_inv₀ hs (by positivity)).mp hh

theorem logarithm (hk : 0 < k) (hp : 0 < c) (hc : c ≤ 1/16) (m : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, Fan.Height k n c u →
      loss u m ≤ D * (n:ℝ)^m := by
  let b := c*Fan.width k 0/2
  have hb : 0 < b := half_pos (mul_pos hp (Fan.positive hk 0))
  have ha := Real.log_pos one_lt_two
  refine ⟨(1+|log b|+log 2)^m,by positivity,fun n hn u h => ?_⟩
  have hh : b * ((1:ℝ)/2)^n < u := by
    have he := h.low
    rw [Fan.level] at he
    unfold b
    linarith only [he]
  have hl := Real.log_le_log (by positivity) hh.le
  rw [log_mul hb.ne' (by positivity),log_pow,one_div,log_inv] at hl
  have hu := (level hk hc h).trans (one_div_le_one_div_of_le one_pos
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  rw [div_one] at hu
  have hs : u ∈ Set.Ioc (0:ℝ) 1 := ⟨(by positivity : 0 < b * (1/2:ℝ)^n).trans hh,hu⟩
  rw [loss,abs_of_nonpos (Real.log_nonpos hs.1.le hs.2),← mul_pow]
  refine pow_le_pow_left₀ (by linarith only [Real.log_nonpos hs.1.le hs.2]) ?_ m
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [hl,neg_le_abs (log b),mul_le_mul_of_nonneg_left hn'
    (show 0 ≤ 1+|log b| by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
