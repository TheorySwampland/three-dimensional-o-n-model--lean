module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A true record is measured relative to radius one. The lower
bound on its price pays the sixth power of the ratio of radii
through a fixed fraction of the dyadic history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant slidingConstant_pos)
open Weak (level)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (discount)

variable {l s : ℕ} {δ ε a : ℝ}

theorem Record.weaken (h : Record l s δ) (he : ε ≤ δ) : Record l s ε := by
  refine ⟨h.pos,h.high,fun t ht hts => (h.before t ht hts).trans ?_⟩
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr h.pos
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge
    (div_pos ht' hs) ((div_le_one hs).mpr (Nat.cast_le.mpr hts)) he)
      (zero_le_one.trans h.high.le)

theorem Record.power (h : Record l s δ) (hl : 1 ≤ l) : (s:ℝ)^δ ≤ price l s := by
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr h.pos
  have ht := (price_ge hl 1).trans (h.before 1 le_rfl h.pos)
  rwa [Nat.cast_one,one_div,Real.inv_rpow hs.le,le_inv_mul_iff₀ (by positivity),mul_one] at ht

namespace Delay

theorem sixth (hδ : 0 < δ) (ha : 12*a ≤ δ)
    {j n : ℕ} (hs : 2^n ≤ s) (hs' : s < 2^(n+1))
    (hj : j ≤ n) (hd : ((n-j : ℕ) : ℝ) ≤ a * n) :
    ((s:ℝ)/↑((2:ℕ)^j))^6 ≤ 64 * (s:ℝ)^(δ/2) := by
  have hu : (s:ℝ)/↑((2:ℕ)^j) ≤ 2 * (2:ℝ)^(n-j) := by
    rw [div_le_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← pow_add,
      Nat.sub_add_cancel hj,← pow_succ']
    exact_mod_cast hs'.le
  have he : ((2:ℝ)^(n-j))^6 ≤ ((2:ℝ)^n)^(δ/2) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← pow_mul,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hd,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hl := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 2^n)
    (show (2:ℝ)^n ≤ s by exact_mod_cast hs) (half_pos hδ).le
  refine (pow_le_pow_left₀ (by positivity) hu 6).trans ?_
  rw [mul_pow,show (2:ℝ)^6 = 64 by norm_num]
  exact mul_le_mul_of_nonneg_left (he.trans hl) (by positivity)

theorem budget (hl : 1 ≤ l) (hδ : 0 < δ) (ha : 12*a ≤ δ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ s : ℕ in atTop, Record l s δ → ∀ j ≤ Nat.log 2 s,
      ((Nat.log 2 s - j : ℕ) : ℝ) ≤ a * (Nat.log 2 s : ℝ) →
      C * ((s:ℝ)/↑((2:ℕ)^j))^6 < price l s := by
  have hlim := (tendsto_rpow_atTop (half_pos hδ)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hlim.eventually_gt_atTop (C*64)] with s hs h j hj hd
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr h.pos
  have hi := sixth hδ ha (Nat.pow_log_le_self 2 (by have := h.pos; omega))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s) hj hd
  calc
    _ ≤ C * (64 * (s:ℝ)^(δ/2)) := mul_le_mul_of_nonneg_left hi hC
    _ = C * 64 * (s:ℝ)^(δ/2) := (mul_assoc _ _ _).symm
    _ < (s:ℝ)^(δ/2) * (s:ℝ)^(δ/2) := mul_lt_mul_of_pos_right hs (by positivity)
    _ = (s:ℝ)^δ := by rw [← Real.rpow_add hp,add_halves]
    _ ≤ _ := h.power hl

end Delay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
