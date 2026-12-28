module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radius of the true stress observable

All estimates keep the ceiling on the support. A fixed multiple of the
support still fits inside every fixed positive physical fraction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter Real
open scoped Topology

/-- The radius `⌈C R h_R (1 + log (1/h_R))^p⌉` of the support cube. -/
def reportRadius (h : ℕ → ℝ) (C p : ℝ) (R : ℕ) : ℕ :=
  ⌈C * (R * h R) * (1 + log (1 / h R)) ^ p⌉₊

private theorem exp_log_lower {h : ℕ → ℝ} {δ : ℝ}
    (hδ : δ < 1) (hp : ∀ᶠ n in atTop, 0 < h n)
    (hup : ∀ᶠ n : ℕ in atTop, log (1 / h n) ≤ log (n : ℝ) ^ δ) :
    ∀ᶠ n : ℕ in atTop, exp (1 / 2 * log (n : ℝ)) ≤ n * h n := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hδ)).comp ht
  filter_upwards [hp, hup, hpow.eventually_ge_atTop 2, ht.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hn hx hy hx' hn'
  change 0 < log (n : ℝ) at hx'
  have hle := mul_le_mul_of_nonneg_right hy (rpow_nonneg hx'.le δ)
  change 2 * log (n : ℝ) ^ δ ≤ log (n : ℝ) ^ (1 - δ) * log (n : ℝ) ^ δ at hle
  rw [← rpow_add hx', sub_add_cancel, rpow_one] at hle
  rw [one_div, log_inv] at hx
  rw [← le_log_iff_exp_le (by positivity), log_mul (by positivity) hn.ne']
  linarith only [hx, hle]

theorem tendsto_reportScale_length {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * reportScale α κ n) atTop atTop := by
  apply tendsto_atTop_mono' _ (exp_log_lower hδ
    (reportScale_bound hα hκ).positive (reportScale_upper hα hκ))
  exact tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).const_mul_atTop one_half_pos)

namespace ReportScaleBound

variable {h : ℕ → ℝ} {a δ C p : ℝ}

private theorem tendsto_support_length (hh : ReportScaleBound h a δ)
    (hC : 0 < C) (hp : 0 ≤ p) (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    Tendsto (fun R : ℕ => C * (R * h R) * (1 + log (1 / h R)) ^ p) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop hC)
  filter_upwards [hh.tendsto_log.eventually_ge_atTop 0, hh.positive] with n hn hn'
  exact le_mul_of_one_le_right (by positivity) (one_le_rpow (le_add_of_nonneg_right hn) hp)

theorem tendsto_radius (hh : ReportScaleBound h a δ) (hC : 0 < C) (hp : 0 ≤ p)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    Tendsto (reportRadius h C p) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (hh.tendsto_support_length hC hp ht)

theorem radius_upper (hh : ReportScaleBound h a δ) (hC : 0 < C) (hp : 0 ≤ p)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) (K : ℕ) :
    ∀ᶠ R : ℕ in atTop, ((K * reportRadius h C p R : ℕ) : ℝ) ≤
      (K * (2 * C)) * (R * h R) * (1 + log (1 / h R)) ^ p := by
  filter_upwards [(hh.tendsto_support_length hC hp ht).eventually_ge_atTop 1] with R hR
  rw [Nat.cast_mul]
  calc
    _ ≤ (K : ℝ) * (2 * (C * (R * h R) * (1 + log (1 / h R)) ^ p)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold reportRadius
      linarith only [hR, Nat.ceil_lt_add_one (zero_le_one.trans hR)]
    _ = _ := by ring

theorem radius_fits (hh : ReportScaleBound h a δ) (hC : 0 < C) (hp : 0 ≤ p)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) (K : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ R : ℕ in atTop, K * reportRadius h C p R ≤ ⌊ρ * R⌋₊ :=
  hh.eventual_window (t := fun R => K * reportRadius h C p R) (hh.radius_upper hC hp ht K) hρ

end ReportScaleBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
