module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Potter

/-!
# Scalar normalization on the innermost physical ball

The factor bound includes every positive width, including fixed widths
smaller than the Potter threshold. No lower bound on the number of
lattice cells in a shrinking ball is imposed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling Construction

variable {a : ℕ → Spacing} {ζ : ℝ}

/-- The small radii below a fixed threshold cost only a finite constant. -/
theorem Slow.small_radius_power {w : ℕ → ℝ} (hs : Slow w) (hw : ∀ n, 0 < w n)
    (ha : Vanishing a) (hζ : 0 < ζ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ p : ℕ, (a k).val * p ≤ 1 →
      ((a k).val * p) ^ ζ * w p ≤ F * w (resolution (a k)) := by
  obtain ⟨N, _, F, hF, hb⟩ := hs.radius_power_bound hw ha hζ one_pos
  obtain ⟨A, hA⟩ := ((Set.finite_Iic N).image w).bddAbove
  have hN := ha.mul_const (N : ℝ)
  rw [zero_mul] at hN
  refine ⟨max F (A / w N * F), lt_max_of_lt_left hF, ?_⟩
  filter_upwards [hb, hN.eventually_le_const one_pos] with k hk hkN p hp
  have hwk := hw (resolution (a k))
  rcases le_total N p with hnp | hpn
  · exact (hk p hnp hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwk.le)
  have hap : w p ≤ A := hA (Set.mem_image_of_mem w (show p ∈ Set.Iic N from hpn))
  have hpos := (hw p).trans_le hap
  have hwt := hw N
  calc
    _ ≤ ((a k).val * N) ^ ζ * A :=
      mul_le_mul (Real.rpow_le_rpow (mul_nonneg (a k).property.le (by positivity))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hpn) (a k).property.le) hζ.le)
        hap (hw p).le (Real.rpow_nonneg (mul_nonneg (a k).property.le (by positivity)) _)
    _ = A / w N * (((a k).val * N) ^ ζ * w N) := by field_simp
    _ ≤ A / w N * (F * w (resolution (a k))) :=
      mul_le_mul_of_nonneg_left (hk N le_rfl hkN) (div_pos hpos hwt).le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hwk.le

namespace Calibrated

open Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration}

/-- Factorization at the original unit `z (1/R)` for an arbitrary polarization. -/
theorem readPart_factor_component (h : Calibrated ν Δ B z D) (b : Spacing)
    (k : ℕ) (A : Tensor) (c : Part) (W : Width) :
    let R := widthRadius D k c W
    readPart Δ B z D b k A c W =
      multiplier D b c • widthFactor Δ B z D k c W • D.factor c R.val •
        template Δ B z R (component A c) := by
  obtain ⟨_, _, hcal⟩ := h
  have hw := (hcal c).1
  cases W with
  | growing R => simp only [widthRadius, readPart, widthFactor, one_smul]
  | reference =>
    simp only [widthRadius, readPart, widthFactor, inv_smul_smul₀ (hw (D.base c).val).ne']
  | calibrated R =>
    simp only [widthRadius, readPart, widthFactor, mul_inv,
      mul_smul, inv_smul_smul₀ (hw (R k).val).ne']

/-- Bound the signed scalar multiplying the original six-pair observation.
The two magnetic units at lattice width `R` are kept inside that observation. -/
theorem width_scale_bound (h : Calibrated ν Δ B z D) (c : Part)
    (ha : Vanishing a) (hζ : 0 < ζ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ W : Width,
      let R := widthRadius D k c W
      (a k).val * R.val ≤ 1 →
        |multiplier D (a k) c * widthFactor Δ B z D k c W * D.factor c R.val *
          (R.val : ℝ)⁻¹ ^ 3| ≤ F * ((a k).val * R.val) ^ (-3 - ζ) := by
  obtain ⟨A, hA, hcost⟩ := h.widthFactor_bound c
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hw, _, hs, _⟩ := hcal c
  obtain ⟨F, hF, hu⟩ := hs.small_radius_power hw ha hζ
  refine ⟨A * F, mul_pos hA hF, ?_⟩
  filter_upwards [hu] with k hk W
  intro R hr
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hwR := hw R.val
  refine prediction_shell_arithmetic (a k).property hR (hw _) hA ?_ (hk R.val hr)
  change _ ≤ |multiplier D (a k) c| * (A * D.factor c R.val)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hwR, abs_of_pos (by positivity : 0 < (R.val : ℝ)⁻¹ ^ 3)]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcost k W) hwR.le)
      (abs_nonneg (multiplier D (a k) c)))
  exact le_of_eq (by field_simp)

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
