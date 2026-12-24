module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Agent
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moments of real order with extended nonnegative values, and the division of an
expectation according to the displacement of a random representative. Every
displacement costs a stretched exponential, which also pays for powers of the
displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Frozen (stretched summable_stretched stretched_nonneg)
open Stiffness.Compact (Moderate Nearby)
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ} {b B : ℝ}
  {π : Ω → Site → Site} {f : Ω → ℝ}

/-- Moments of integer order bound all moments of real order. -/
theorem lintegral_rpow_le [IsProbabilityMeasure μ] (h : Moderate μ m f) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ ≤ ENNReal.ofReal (1 + m ⌈q⌉₊) := by
  have h1 (ω : Ω) : ‖f ω‖ₑ ^ q ≤ ENNReal.ofReal (1 + |f ω| ^ ⌈q⌉₊) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total |f ω| 1 with h1 | h1
    · linarith [Real.rpow_le_one (abs_nonneg (f ω)) h1 hq, pow_nonneg (abs_nonneg (f ω)) ⌈q⌉₊]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil q)
      rw [Real.rpow_natCast] at this
      linarith
  refine (lintegral_mono h1).trans ?_
  have hi : Integrable (fun ω => 1 + |f ω| ^ ⌈q⌉₊) μ := (integrable_const 1).add (h.integrable _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (integrable_const 1) (h.integrable _)]
  simpa using h.le ⌈q⌉₊

/-- The part of an expectation on an event. -/
theorem lintegral_part_le {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω, A.indicator f ω ∂μ ≤ μ A ^ (1/2 : ℝ) * (∫⁻ ω, f ω ^ (2:ℝ) ∂μ) ^ (1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := A.indicator fun _ => 1)
    (g := fun ω => f ω ^ (2:ℝ)) (measurable_const.indicator hA).aemeasurable (hf.pow_const _)
    (p := 1/2) (q := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [lintegral_indicator_const hA, one_mul] at h
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ENNReal.one_rpow, one_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  · simp [hω]

/-- The expectation as a sum over the displacements of a representative. -/
theorem lintegral_fiber (h : ∀ x y, MeasurableSet {ω | π ω x = y}) (x : Site) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∑' z, ∫⁻ ω, {ω | π ω x = x + z}.indicator f ω ∂μ := by
  rw [← lintegral_tsum fun z => hf.indicator (h x _)]
  refine lintegral_congr fun ω => ?_
  rw [tsum_eq_single (π ω x - x) fun z hz => ?_, Set.indicator_of_mem (by simp)]
  refine Set.indicator_of_notMem (fun hω => hz ?_) _
  rw [show π ω x = x + z from hω, add_sub_cancel_left]

/-- The stretched exponential as an extended nonnegative number. -/
def thin (c : ℝ) (z : Site) : ℝ≥0∞ := ENNReal.ofReal (stretched c z)

theorem thin_ne_zero (c : ℝ) (z : Site) : thin c z ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem thin_ne_top (c : ℝ) (z : Site) : thin c z ≠ ⊤ := ENNReal.ofReal_ne_top

theorem thin_rpow (c : ℝ) (z : Site) {a : ℝ} (ha : 0 ≤ a) : thin c z ^ a = thin (a * c) z := by
  rw [thin, ENNReal.ofReal_rpow_of_nonneg (stretched_nonneg _ _) ha, thin, stretched, stretched,
    ← Real.exp_mul]
  congr 2
  ring

theorem thin_mul (c d : ℝ) (z : Site) : thin c z * thin d z = thin (c + d) z := by
  rw [thin, thin, thin, ← ENNReal.ofReal_mul (stretched_nonneg _ _), stretched, stretched, stretched,
    ← Real.exp_add]
  congr 2
  ring

theorem tsum_thin_lt_top {c : ℝ} (hc : 0 < c) : ∑' z, thin c z < ⊤ :=
  (summable_stretched hc).tsum_ofReal_lt_top

/-- A stretched exponential pays for every power of the displacement. -/
theorem exists_pow_mul_thin {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ K : ℝ≥0, ∀ z : Site,
    ENNReal.ofReal (1 + ‖z‖) ^ k * thin c z ≤ K * thin (c / 2) z := by
  let M : ℝ := 2 ^ (k - 1) * (1 + (4 * k).factorial / (c / 2) ^ (4 * k))
  refine ⟨M.toNNReal, fun z => ?_⟩
  have h2 : thin c z = thin (c / 2) z * thin (c / 2) z := by rw [thin_mul, add_halves]
  rw [h2, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [thin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  let s := ‖z‖ ^ (1/4 : ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg z) _
  have h4 : s ^ 4 = ‖z‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
    norm_num
  have hd : 0 < c / 2 := half_pos hc
  have h5 : s ^ (4 * k) * Real.exp (-(c / 2 * s)) ≤ (4 * k).factorial / (c / 2) ^ (4 * k) := by
    have h := Real.pow_div_factorial_le_exp (c / 2 * s) (mul_nonneg hd.le hs) (4 * k)
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [h]
  have h6 : Real.exp (-(c / 2 * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hs))
  calc (1 + ‖z‖) ^ k * stretched (c / 2) z
      ≤ 2 ^ (k - 1) * (1 ^ k + ‖z‖ ^ k) * Real.exp (-(c / 2 * s)) :=
        mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg z) k) (Real.exp_pos _).le
    _ = 2 ^ (k - 1) * (Real.exp (-(c / 2 * s)) + s ^ (4 * k) * Real.exp (-(c / 2 * s))) := by
        rw [one_pow, ← h4, ← pow_mul]
        ring
    _ ≤ M := mul_le_mul_of_nonneg_left (add_le_add h6 h5) (by positivity)

/-- The part of an expectation on one displacement. -/
theorem lintegral_shift_le [IsProbabilityMeasure μ] (h : Nearby μ b B π) (x z : Site)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {K : ℝ≥0∞} (hK : ∫⁻ ω, f ω ^ (2:ℝ) ∂μ ≤ K) :
    ∫⁻ ω, {ω | π ω x = x + z}.indicator f ω ∂μ ≤
      ENNReal.ofReal √B * K ^ (1/2 : ℝ) * thin (b / 2) z := by
  have h1 := h.fiber x (x + z)
  rw [add_sub_cancel_left] at h1
  have h2 : μ {ω | π ω x = x + z} ^ (1/2 : ℝ) ≤ ENNReal.ofReal √B * thin (b / 2) z := by
    rw [thin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_measureReal,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num), ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal h1
  refine (lintegral_part_le (h.measurable x _) hf).trans ?_
  calc _ ≤ ENNReal.ofReal √B * thin (b / 2) z * K ^ (1/2 : ℝ) :=
        mul_le_mul' h2 (ENNReal.rpow_le_rpow hK (by norm_num))
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
