module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error scale of the two cubic responses

The lower logarithmic bound suffices for summability, positivity of
the limiting units, and a quantitative remainder for the response.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter Real
open scoped Topology

/-- The lower logarithmic bound on the mesh fraction. The concrete
two-floor mesh appears below. -/
structure ReportScaleBound (h : ℕ → ℝ) (a δ : ℝ) : Prop where
  amplitude : 0 < a
  exponent : 0 < δ
  positive : ∀ᶠ n in atTop, 0 < h n
  lower : ∀ᶠ n : ℕ in atTop, a * (log (n : ℝ)) ^ δ ≤ log (1 / h n)

theorem stretchedError_antitone {a b δ : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    stretchedError b δ n ≤ stretchedError a δ n := by
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab (rpow_nonneg hlog _)))

namespace ReportScaleBound

variable {h : ℕ → ℝ} {a δ ε : ℝ}

theorem tendsto_log (hh : ReportScaleBound h a δ) :
    Tendsto (fun n => log (1 / h n)) atTop atTop := by
  apply tendsto_atTop_mono' _ hh.lower
  exact ((tendsto_rpow_atTop hh.exponent).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hh.amplitude

theorem tendsto_zero (hh : ReportScaleBound h a δ) : Tendsto h atTop (𝓝 0) := by
  apply ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hh.tendsto_log).congr'
  filter_upwards [hh.positive] with n hn
  simp only [Function.comp_apply, one_div, log_inv, neg_neg, exp_log hn]

theorem power_bound (hh : ReportScaleBound h a δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, h n ^ ε ≤ stretchedError (a * ε) δ n := by
  filter_upwards [hh.positive, hh.lower] with n hn hlow
  rw [one_div, log_inv] at hlow
  rw [rpow_def_of_pos hn, stretchedError, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hlow hε.le]

theorem summable_dyadic (hh : ReportScaleBound h a δ) (hε : 0 < ε) :
    Summable (fun j : ℕ => h (2 ^ j) ^ ε) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  apply (summable_stretchedError_dyadic (mul_pos hh.amplitude hε)
    hh.exponent).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hp.eventually hh.positive, hp.eventually (hh.power_bound hε)] with j hj hj'
  rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hj _)]
  exact hj'

/-- Powers of the report size are absorbed at a cost of half the error
exponent. This estimate is used at the end of the local comparison (4). -/
theorem absorb (hh : ReportScaleBound h a δ) (hε : 0 < ε) (p : ℝ) :
    ∀ᶠ n in atTop, h n ^ ε * (1 + log (1 / h n)) ^ p ≤ h n ^ (ε / 2) := by
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).comp
    (tendsto_atTop_add_const_left atTop 1 hh.tendsto_log)).mul_const (exp b)
  rw [zero_mul] at ht
  filter_upwards [hh.positive, ht.eventually_le_const zero_lt_one] with n hn hbound
  have he : (1 + log (1 / h n)) ^ p * h n ^ b ≤ 1 := by
    simp only [Function.comp_apply, mul_assoc, ← exp_add] at hbound
    rw [rpow_def_of_pos hn]
    convert hbound using 3
    rw [one_div, log_inv]
    ring
  calc
    _ = h n ^ b * ((1 + log (1 / h n)) ^ p * h n ^ b) := by
      rw [mul_left_comm _ _ (h n ^ b), ← rpow_add hn, show b + b = ε from add_halves _,
        mul_comm]
    _ ≤ h n ^ b := mul_le_of_le_one_right (rpow_nonneg hn.le _) he

theorem exists_factor_limit (hh : ReportScaleBound h a δ) (hε : 0 < ε)
    {w c : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hc : Tendsto (fun n => c n * w n) atTop (𝓝 1))
    {C : ℝ} (hC : 0 < C)
    (hstep : ∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n → |c m - c n| * w n ≤ C * h n ^ ε) :
    ∃ l : ℝ, 0 < l ∧ Tendsto w atTop (𝓝 l) ∧ Tendsto c atTop (𝓝 l⁻¹) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, |c n - l⁻¹| ≤ D * stretchedError (a * ε / 2) δ n := by
  apply exists_factor_limit_of_stretched hw hc (mul_pos hh.amplitude hε) hh.exponent hC
  filter_upwards [hstep, hh.power_bound hε] with n hn hn' m h₁ h₂
  exact (hn m h₁ h₂).trans (mul_le_mul_of_nonneg_left hn' hC.le)

end ReportScaleBound

/-- The size of the Gaussian report table in the true lattice construction,
including both integer roundings. -/
def reportSize (α : ℝ) (n : ℕ) : ℕ :=
  ⌊(⌊(log (n : ℝ)) ^ (1 / 200 : ℝ)⌋₊ : ℝ) ^ (α / 20)⌋₊

/-- The fraction of the macroscopic length used in the true lattice response. -/
def reportScale (α κ : ℝ) (n : ℕ) : ℝ := exp (-((reportSize α n : ℝ) ^ κ))

theorem reportScale_pos (α κ : ℝ) (n : ℕ) : 0 < reportScale α κ n := exp_pos _

theorem reportScale_log {α κ : ℝ} (n : ℕ) :
    log (1 / reportScale α κ n) = (reportSize α n : ℝ) ^ κ := by
  rw [reportScale, one_div, log_inv, log_exp, neg_neg]

private theorem reportSize_estimate {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ log (n : ℝ)) :
    ((1 / 2 : ℝ) ^ (α / 20) / 2) * log (n : ℝ) ^ ((1 / 200 : ℝ) * (α / 20)) ≤
      (reportSize α n : ℝ) ∧
    (reportSize α n : ℝ) ≤ log (n : ℝ) ^ ((1 / 200 : ℝ) * (α / 20)) := by
  let x := log (n : ℝ) ^ (1 / 200 : ℝ)
  let p := α / 20
  have hx : 1 ≤ x := one_le_rpow hn (by norm_num)
  have hp : 0 ≤ p := by unfold p; positivity
  have hy : 1 ≤ (⌊x⌋₊ : ℝ) ^ p :=
    one_le_rpow (by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx) hp
  rw [rpow_mul (zero_le_one.trans hn)]
  change ((1 / 2 : ℝ) ^ p / 2) * x ^ p ≤ (⌊(⌊x⌋₊ : ℝ) ^ p⌋₊ : ℝ) ∧
    (⌊(⌊x⌋₊ : ℝ) ^ p⌋₊ : ℝ) ≤ x ^ p
  have hx' : 0 ≤ x := zero_le_one.trans hx
  constructor
  · have h := rpow_le_rpow (div_nonneg hx' zero_le_two) (Nat.div_two_lt_floor hx).le hp
    rw [show x / 2 = (1 / 2) * x by ring, mul_rpow (by norm_num) hx'] at h
    linarith only [h, Nat.div_two_lt_floor hy]
  · exact (Nat.floor_le (zero_le_one.trans hy)).trans
      (rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx') hp)

/-- Integer rounding changes the logarithmic size by at most a fixed factor.
The exponent is the product of the three exponents of the construction. -/
theorem reportScale_bound {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ReportScaleBound (reportScale α κ) (((1 / 2 : ℝ) ^ (α / 20) / 2) ^ κ)
      ((1 / 200 : ℝ) * (α / 20) * κ) := by
  refine ⟨by positivity, by positivity, Eventually.of_forall (reportScale_pos _ _), ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn
  have hn' : 0 ≤ log (n : ℝ) := zero_le_one.trans hn
  rw [reportScale_log, rpow_mul hn', ← mul_rpow (by positivity) (rpow_nonneg hn' _)]
  exact rpow_le_rpow (by positivity) (reportSize_estimate hα hn).1 hκ.le

theorem reportScale_upper {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, log (1 / reportScale α κ n) ≤
      log (n : ℝ) ^ ((1 / 200 : ℝ) * (α / 20) * κ) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn
  have hn' : 0 ≤ log (n : ℝ) := zero_le_one.trans hn
  rw [reportScale_log, rpow_mul hn']
  exact rpow_le_rpow (Nat.cast_nonneg _) (reportSize_estimate hα hn).2 hκ.le

theorem summable_reportScale_dyadic {α κ ε : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hε : 0 < ε) :
    Summable (fun j : ℕ => reportScale α κ (2 ^ j) ^ ε) :=
  (reportScale_bound hα hκ).summable_dyadic hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
