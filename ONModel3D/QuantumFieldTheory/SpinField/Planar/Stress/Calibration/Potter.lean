module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical

/-!
# A common upper bound over macroscopic and mesoscopic radii

Below unit physical length, Potter's estimate supplies any prescribed positive
loss. The remaining radii stay in a compact positive interval of ratios.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling Construction

theorem Slow.radius_power_bound {w : ℕ → ℝ} (hs : Slow w) (hw : ∀ n, 0 < w n)
    {a : ℕ → Spacing} (ha : Vanishing a) {ζ C₀ : ℝ} (hζ : 0 < ζ) (hC : 0 < C₀) :
    ∃ N : ℕ, 0 < N ∧ ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ p : ℕ, N ≤ p →
      (a k).val * p ≤ C₀ →
        ((a k).val * p) ^ ζ * w p ≤ F * w (resolution (a k)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hs.potter_lower hw hζ).and (eventually_gt_atTop 0))
  have hratio := hs 1 (2 * C₀ + 1) one_pos (by linarith) 1 one_pos
  have hround := tendsto_resolution_product ha
  refine ⟨N, (hN N le_rfl).2, max (2 ^ ζ * 2 ^ ζ) (C₀ ^ ζ * 2),
    lt_max_of_lt_left (by positivity), ?_⟩
  filter_upwards [(tendsto_resolution ha).eventually hratio,
    hround.eventually_le_const (by norm_num : (1 : ℝ) < 2),
    hround.eventually_const_le (by norm_num : (1 : ℝ) / 2 < 1)]
    with k hk hhi hlo p hNp hpc
  let n := resolution (a k)
  let b := (a k).val
  have hb : 0 < b := (a k).property
  rcases le_total p n with hpn | hnp
  · have hr := (hN p hNp).1 n hpn
    have h₂ := Real.rpow_le_rpow (show (0 : ℝ) ≤ b * n by positivity) hhi hζ.le
    calc
      _ = b ^ ζ * (w p * (p : ℝ) ^ ζ) := by
        rw [Real.mul_rpow hb.le (by positivity)]
        ring
      _ ≤ b ^ ζ * (2 ^ ζ * (w n * (n : ℝ) ^ ζ)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (2 ^ ζ * (b * n) ^ ζ) * w n := by
        rw [Real.mul_rpow hb.le (by positivity)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_max_left _ _)) (hw n).le
  · have hupper : (p : ℝ) ≤ (2 * C₀ + 1) * n := by
      apply (mul_le_mul_iff_right₀ hb).mp
      rw [mul_left_comm b]
      exact hpc.trans (by
        calc
          C₀ ≤ (2 * C₀ + 1) * (1 / 2) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity))
    have hlow : 1 * (n : ℝ) ≤ p := by rw [one_mul]; exact_mod_cast hnp
    have hw' : w p ≤ 2 * w n := by
      have hr : |w p / w n - 1| < 1 := hk p hlow hupper
      exact (div_le_iff₀ (hw n)).mp (by linarith [(abs_lt.mp hr).2])
    calc
      _ ≤ C₀ ^ ζ * (2 * w n) :=
        mul_le_mul (Real.rpow_le_rpow (mul_nonneg hb.le (by positivity)) hpc hζ.le)
          hw' (hw p).le (by positivity)
      _ = (C₀ ^ ζ * 2) * w n := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw n).le

/-- Cancellation of the measured factor at the rounded inverse mesh. -/
theorem prediction_shell_arithmetic {a p w v A F ζ X : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hw : 0 < w) (hA : 0 < A)
    (h₁ : p ^ 3 * X ≤ |-(a⁻¹) ^ 3 / w| * (A * v))
    (h₂ : (a * p) ^ ζ * v ≤ F * w) :
    X ≤ A * F * (a * p) ^ (-3 - ζ) := by
  have h₃ : (a * p) ^ 3 * X * w ≤ A * v := by
    calc
      _ = (a ^ 3 * w) * (p ^ 3 * X) := by ring
      _ ≤ (a ^ 3 * w) * (|-(a⁻¹) ^ 3 / w| * (A * v)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos hw]
        field_simp
  rw [show (-3 - ζ : ℝ) = -(3 + ζ) by ring,
    Real.rpow_neg (by positivity), Real.rpow_add (by positivity), Real.rpow_ofNat,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hw).mp
  calc
    _ = (a * p) ^ ζ * ((a * p) ^ 3 * X * w) := by ring
    _ ≤ (a * p) ^ ζ * (A * v) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = A * ((a * p) ^ ζ * v) := by ring
    _ ≤ A * (F * w) := mul_le_mul_of_nonneg_left h₂ hA.le
    _ = _ := (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
