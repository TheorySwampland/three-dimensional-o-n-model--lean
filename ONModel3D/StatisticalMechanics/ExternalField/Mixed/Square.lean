module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! A covariance with the square of a bounded reading, from covariances
with the reading itself under nearby linear tilts. The exponential of the
reading is expanded to second order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang
open LayerBridge.Capacity (mean_const covariance_add covariance_scale)

variable {I : Type*} [Fintype I] {N : ℕ+} {H S Y : (I → Spin N) → ℝ}

theorem mean_tilt (hH : Continuous H) (hS : Continuous S) (Y : (I → Spin N) → ℝ) (t : ℝ) :
    mean H (fun σ => Real.exp (t * S σ) * Y σ) =
      mean H (fun σ => Real.exp (t * S σ)) * mean (fun σ => H σ + t * S σ) Y := by
  have h1 := (LeeYang.partition_pos hH).ne'
  have h2 : partition (fun σ => H σ + t * S σ) ≠ 0 :=
    (LeeYang.partition_pos (hH.add (continuous_const.mul hS))).ne'
  have h3 : (∫ σ, Real.exp (t * S σ) * Real.exp (H σ) ∂prior I N) =
      partition fun σ => H σ + t * S σ :=
    integral_congr_ae (.of_forall fun σ => by simp only [Real.exp_add, mul_comm])
  have h4 : (∫ σ, Real.exp (t * S σ) * Y σ * Real.exp (H σ) ∂prior I N) =
      ∫ σ, Y σ * Real.exp (H σ + t * S σ) ∂prior I N :=
    integral_congr_ae (.of_forall fun σ => by simp only [Real.exp_add]; ring)
  rw [mean, mean, mean, h3, h4]
  field_simp

theorem covariance_exp (hH : Continuous H) (hS : Continuous S) (Y : (I → Spin N) → ℝ) (t : ℝ) :
    covariance H (fun σ => Real.exp (t * S σ)) Y =
      mean H (fun σ => Real.exp (t * S σ)) * (mean (fun σ => H σ + t * S σ) Y - mean H Y) := by
  rw [covariance, mean_tilt hH hS]
  ring

theorem mean_change_le (hH : Continuous H) (hS : Continuous S) (hY : Continuous Y) {t δ : ℝ}
    (ht : 0 ≤ t)
    (hc : ∀ r ∈ Set.Icc 0 t, |covariance (fun σ => H σ + r * S σ) S Y| ≤ δ) :
    |mean (fun σ => H σ + t * S σ) Y - mean H Y| ≤ δ * t := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 t) (C := δ)
    (f := fun r => mean (fun σ => H σ + r * S σ) Y) (x := 0) (y := t)
    (fun r _ => (mean_deriv hH hY hS r).hasDerivWithinAt)
    (fun r hr => by rw [covariance_comm]; exact hc r hr) (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa only [Real.norm_eq_abs, zero_mul, add_zero, sub_zero, abs_of_nonneg ht] using h

theorem exp_remainder_le {x t : ℝ} (hx : |x| ≤ t) (ht : t ≤ 1) :
    |Real.exp x - (1 + x + x^2 / 2)| ≤ t^3 / 2 := by
  have h := Real.exp_bound (hx.trans ht) (n := 3) (by norm_num)
  have he : (∑ m ∈ Finset.range 3, x^m / (m.factorial : ℝ)) = 1 + x + x^2/2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [he] at h
  refine h.trans ?_
  have hp := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hq : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ) ≤ 1/2 := by
    norm_num [Nat.factorial]
  calc |x|^3 * _ ≤ t^3 * (1/2) := mul_le_mul hp hq (by positivity)
        ((pow_nonneg (abs_nonneg x) 3).trans hp)
    _ = t^3/2 := by ring

theorem square_le (hH : Continuous H) (hS : Continuous S) (hY : Continuous Y)
    (hs : ∀ σ, |S σ| ≤ 1) (hy : ∀ σ, |Y σ| ≤ 1) {t δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : ∀ r ∈ Set.Icc 0 t, |covariance (fun σ => H σ + r * S σ) S Y| ≤ δ) :
    |covariance H (fun σ => S σ^2) Y| ≤ 8 * δ / t + 4 * t := by
  let P (σ : I → Spin N) := Real.exp (t * S σ)
  let Q (σ : I → Spin N) := P σ - (1 + t * S σ + (t * S σ)^2/2)
  have hts : Continuous fun σ => t * S σ := continuous_const.mul hS
  have hP : Continuous P := hts.rexp
  have hQ : Continuous Q := hP.sub ((continuous_const.add hts).add ((hts.pow 2).div_const 2))
  have hx (σ : I → Spin N) : |t * S σ| ≤ t := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (hs σ)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hc 0 (Set.left_mem_Icc.mpr ht.le))
  have h1 : |covariance H Y P| ≤ 3 * (δ * t) := by
    rw [covariance_comm, covariance_exp hH hS, abs_mul]
    refine mul_le_mul (abs_mean_le hH hP fun σ => ?_) (mean_change_le hH hS hY ht.le hc)
      (abs_nonneg _) (by norm_num)
    rw [Real.abs_exp]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hx σ).trans ht1))).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h2 : |covariance H Y Q| ≤ t^3 := by
    have h := abs_covariance_le hH hY hQ zero_le_one hy fun σ => exp_remainder_le (hx σ) ht1
    linarith only [h]
  have h3 : |covariance H Y S| ≤ δ := by
    have h := hc 0 (Set.left_mem_Icc.mpr ht.le)
    simp only [zero_mul, add_zero] at h
    rwa [covariance_comm]
  have h4 : covariance H Y P =
      t * covariance H Y S + (t^2/2 * covariance H Y (fun σ => S σ^2) + covariance H Y Q) := by
    have h0 : covariance H Y (fun _ => (1:ℝ)) = 0 := by
      simp only [covariance, mul_one, mean_const hH, sub_self]
    have hq : Continuous fun σ => t^2/2 * S σ^2 := continuous_const.mul (hS.pow 2)
    have hr : Continuous fun σ => t^2/2 * S σ^2 + Q σ := hq.add hQ
    have hu : Continuous fun σ => t * S σ + (t^2/2 * S σ^2 + Q σ) := hts.add hr
    have he : P = fun σ => 1 + (t * S σ + (t^2/2 * S σ^2 + Q σ)) := funext fun σ => by
      simp only [Q]
      ring
    rw [he, covariance_add hH hY continuous_const hu, h0, zero_add, covariance_add hH hY hts hr,
      covariance_add hH hY hq hQ, covariance_scale, covariance_scale]
  rw [covariance_comm]
  have h5 : t^2/2 * |covariance H Y (fun σ => S σ^2)| ≤ 4 * (δ * t) + t^3 := by
    have he : t^2/2 * |covariance H Y (fun σ => S σ^2)| =
        |covariance H Y P - t * covariance H Y S - covariance H Y Q| := by
      rw [h4, show ∀ a b c : ℝ, a + (b + c) - a - c = b from fun a b c => by ring, abs_mul,
        abs_of_pos (by positivity : 0 < t^2/2)]
    have hl : |t * covariance H Y S| ≤ δ * t := by
      rw [abs_mul, abs_of_pos ht, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 ht.le
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) h2).trans ?_)
    linarith only [h1, hl]
  rw [show 8 * δ / t + 4 * t = (4 * (δ * t) + 2 * t^3) / (t^2/2) by field_simp; ring,
    le_div_iff₀ (by positivity), mul_comm]
  exact h5.trans (by linarith only [pow_pos ht 3])

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
