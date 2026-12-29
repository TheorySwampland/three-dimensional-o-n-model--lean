module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic input to every feedback step is paid by the common
power left after the logarithmic number of steps. The spatial rate
fixes the window before the weights of the distance are known. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Real (log exp)
open Recovery.Layer.Band
open Variation (window_cost)

theorem far (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ N n : ℕ,
      H * (1+(N:ℝ)+(1-log d)) ≤ n → exp (-(c*n)) ≤ d^(2*k) := by
  refine ⟨max 1 (2*k/c),le_max_left _ _,?_⟩
  intro H hH d hd hd' N n hn
  have hl : 0 ≤ -log d := neg_nonneg.mpr (Real.log_nonpos hd.le hd')
  have hH' : 0 ≤ H := zero_le_one.trans ((le_max_left _ _).trans hH)
  have hk : 2*(k:ℝ) ≤ H*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hH)
  have h₁ : H * -log d ≤ n := (mul_le_mul_of_nonneg_left
    (by linarith only [Nat.cast_nonneg (α := ℝ) N]) hH').trans hn
  have h₂ := mul_le_mul_of_nonneg_right hk hl
  have h₃ := mul_le_mul_of_nonneg_left h₁ hc.le
  rw [← Real.exp_log (pow_pos hd (2*k)),Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith only [h₂,h₃]

def error (C : ℝ) (e n : ℕ) (d : ℝ) : ℝ := 2*(1+C)*(1+(n:ℝ))^e*d^2

theorem error_nonneg {C : ℝ} (hC : 0 < C) (e n : ℕ) (d : ℝ) : 0 ≤ error C e n d := by
  unfold error
  positivity

theorem error_power {k J : ℕ} (hk : 0 < k) (hJ : 2*k ≤ J) {C d u : ℝ} (hC : 0 < C)
    (hd : 0 < d) (hd' : d ≤ 1) (e n : ℕ) (hu : u ≤ d^(2*k)) :
    C*(1+(n:ℝ))^e*(d^J+u) ≤ error C e n d^k := by
  let x := 1+(n:ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₁ : d^J+u ≤ 2*d^(2*k) :=
    (add_le_add (pow_le_pow_of_le_one hd.le hd' hJ) hu).trans_eq (two_mul _).symm
  have h₂ : 2*C ≤ (2*(1+C))^k :=
    (by linarith only [] : 2*C ≤ 2*(1+C)).trans
      (le_self_pow₀ (by linarith only [hC]) hk.ne')
  have h₃ : x^e ≤ (x^e)^k := le_self_pow₀ (one_le_pow₀ hx) hk.ne'
  calc
    _ ≤ C*x^e*(2*d^(2*k)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = (2*C)*x^e*d^(2*k) := by ring
    _ ≤ (2*(1+C))^k*(x^e)^k*d^(2*k) := mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      change _ = (2*(1+C)*x^e*d^2)^k
      rw [mul_pow (2*(1+C)*x^e),mul_pow (2*(1+C)),← pow_mul d]

theorem error_sum {C : ℝ} (hC : 0 < C) (e r : ℕ) {C₀ H : ℝ} (hC₀ : 0 < C₀) (hH : 1 ≤ H) :
    ∃ B > (0:ℝ), ∃ b : ℕ, ∀ (N s : ℕ) {t d : ℝ}, 0 ≤ t → 0 < d → d ≤ 1 →
      (s:ℝ) ≤ C₀*(H+3)*(1+(N:ℝ)+(1-log d)) → t ≤ C₀*(1-log d) →
      t*(4*error C e (Tree.combine s r) d) ≤ B*(1+(N:ℝ))^b*d^(7/4:ℝ) := by
  have hH' : 1 ≤ H+3 := by linarith only [hH]
  obtain ⟨M,hM,b,h⟩ := window_cost 1 1 e r (mul_pos hC₀ (zero_lt_one.trans_le hH'))
  refine ⟨8*(1+C)*M,by positivity,b,?_⟩
  intro N s t d ht hd hd' hs htime
  have hl : 0 ≤ 1-log d := by linarith only [Real.log_nonpos hd.le hd']
  have hh := h 0 N s (by norm_num) ht hd hd' hs (htime.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀.le hH') hl))
  let n := Tree.combine s r
  let x := (1+(n:ℝ))^e
  have hx : 1 ≤ x := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hz : x*d^2 ≤ Variation.cost 1 1 e 0 n d := by
    let z := Meet.Taylor.loss 1 (box n)*(x*d)
    have hloss : 1 ≤ Meet.Taylor.loss 1 (box n) := by
      unfold Meet.Taylor.loss
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (box n).card) (abs_nonneg (log 1))]
    have h₁ : x*d ≤ z := le_mul_of_one_le_left (by positivity) hloss
    have h₂ : x*d^2 ≤ z^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 2)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hx two_ne_zero) (sq_nonneg _)
    refine h₂.trans ?_
    change z^2 ≤ 120*z^2+12*d^(-((0:ℕ):ℝ))*z^(2*1)
    have h₃ : 0 ≤ 12*d^(-((0:ℕ):ℝ))*z^(2*1) := by positivity
    linarith only [h₃,sq_nonneg z]
  calc
    _ = 8*(1+C)*(t*(x*d^2)) := by unfold error; ring
    _ ≤ 8*(1+C)*(M*(1+(N:ℝ))^b*d^(7/4:ℝ)) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hz ht).trans hh) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
