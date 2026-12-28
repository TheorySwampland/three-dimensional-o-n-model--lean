module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Bottom
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-!
# Reading the innermost magnetic leg with a calibrated stress

The window radius and physical stencil width need only be comparable.
The estimate is uniform over all three width prescriptions and includes
a stencil of constant width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open Thermal.Dose (arm arm_nonneg)
open WallGate (Cost)

namespace SmallWindow

variable {C d ζ : ℝ} {a : ℕ → Spacing}

open ContactGrid (window)
open Shell (stencilSize stencil_nonneg)
open Calibration (widthFactor)

private theorem support_geometry {b : Spacing} {R : ℕ+} {u H : ℝ}
    (hu : b.val * (R.val : ℝ) ≤ u) (hu' : u ≤ H * (b.val * (R.val : ℝ)))
    {n : ℕ} (hn : ⌈4 * u / b.val⌉₊ ≤ n) :
    ⌈2 * u / b.val⌉₊ ≤ ⌈2 * H⌉₊ * R.val ∧ 2 * R.val ≤ n ∧
    ⌈2 * u / b.val⌉₊ ≤ n - R.val := by
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hu₀ := (mul_pos b.property hR).trans_le hu
  have hs : 4 * u ≤ (n : ℝ) * b.val :=
    (div_le_iff₀ b.property).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have hr : 2 * R.val ≤ n := by
    have hx : 2 * (R.val : ℝ) * b.val ≤ (n : ℝ) * b.val := by linarith only [hu, hs, hu₀]
    exact_mod_cast (mul_le_mul_iff_left₀ b.property).mp hx
  refine ⟨Nat.ceil_le.mpr ?_, hr, Nat.ceil_le.mpr ?_⟩
  · rw [Nat.cast_mul, div_le_iff₀ b.property]
    linarith only [hu', mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * H))
      (mul_pos b.property hR).le]
  · rw [Nat.cast_sub (by omega : R.val ≤ n), div_le_iff₀ b.property]
    linarith only [hs, hu, hu₀]

private theorem bottom_scale {R t u H F J P q v : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hu : 0 < u) (hH : 0 < H) (hF : 0 < F) (hq : 0 ≤ q)
    (hζ : 0 ≤ d + ζ) (hu' : u ≤ H * t)
    (hl : |P * R⁻¹ ^ 3| ≤ F * t ^ (-3 - ζ))
    (hp : R ^ 3 * q ≤ v * (J * t ^ (3 - d))) :
    u ^ (d + ζ) * (|P| * q) ≤ H ^ (d + ζ) * (F * (v * J)) := by
  have hf := mul_le_mul hl hp (mul_nonneg (pow_nonneg hR.le _) hq)
    (mul_nonneg hF.le (Real.rpow_nonneg ht.le _))
  have hq' : |P * R⁻¹ ^ 3| * (R ^ 3 * q) = |P| * q := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < R⁻¹ ^ 3), inv_pow]
    field_simp
  rw [hq'] at hf
  refine (mul_le_mul (Real.rpow_le_rpow hu.le hu' hζ) hf
    (mul_nonneg (abs_nonneg _) hq) (Real.rpow_nonneg (mul_pos hH ht).le _)).trans_eq ?_
  rw [Real.mul_rpow hH.le ht.le]
  have he : t ^ (d + ζ) * t ^ (-3 - ζ) * t ^ (3 - d) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, show d + ζ + (-3 - ζ) + (3 - d) = 0 by ring,
      Real.rpow_zero]
  calc
    _ = H ^ (d + ζ) * (F * (v * J)) * (t ^ (d + ζ) * t ^ (-3 - ζ) * t ^ (3 - d)) := by ring
    _ = _ := by rw [he, mul_one]

/-- Innermost conditional estimate. The spin window may coincide with
either endpoint of any bond. The width is selected after the mesh bound. -/
theorem readPart_window_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ)
    {H : ℝ} (hH : 0 < H) (A : Tensor) (c : Part) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ k in atTop, ∀ w : Width, ∀ u : ℝ, ∀ n : ℕ,
      ∀ i : Fin 2, ∀ Y ⊆ box ⌈2 * u / (a k).val⌉₊, ∀ g : Site → ℝ,
      (∀ y ∈ Y, |g y| ≤ 1) →
      (a k).val * ((widthRadius D k c w).val : ℝ) ≤ u →
      u ≤ H * ((a k).val * ((widthRadius D k c w).val : ℝ)) →
      u ≤ 1 → ⌈4 * u / (a k).val⌉₊ ≤ n →
      prediction (u ^ (d + ζ) •
        (readPart Δ B z D (a k) k A c w * window z (a k) i Y g)) n ≤ J := by
  obtain ⟨J, _, hj⟩ := template_window_prediction_local hν hS h hC hc hd hd' ⌈2 * H⌉₊
  obtain ⟨F, hF, hf⟩ := hD.width_scale_bound c ha hζ
  let L := H ^ (d + ζ) * (F * (stencilSize Δ B (component A c) * J))
  refine ⟨max 1 L, lt_max_of_lt_left one_pos, ?_⟩
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hj, hf]
    with k hk hh w u n i Y hY g hg hu hu' hu₁ hn
  let R := widthRadius D k c w
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have ht := mul_pos (a k).property hR
  have hu₀ := ht.trans_le hu
  obtain ⟨h₁, h₂, h₃⟩ := support_geometry hu hu' hn
  have hp := hk R n i Y (hY.trans (Cut.box_subset h₁)) g hg (hu.trans hu₁) h₂
    (hY.trans (Cut.box_subset h₃)) Δ B (component A c)
  let P := multiplier D (a k) c * widthFactor Δ B z D k c w * D.factor c R.val
  have he : readPart Δ B z D (a k) k A c w * window z (a k) i Y g =
      P • (template Δ B z R (component A c) * window z (a k) i Y g) := by
    rw [hD.readPart_factor_component]
    funext σ
    simp only [P, R, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]
  rw [he, prediction_smul, prediction_smul, abs_of_pos (Real.rpow_pos_of_pos hu₀ _)]
  have hb : |P * (R.val : ℝ)⁻¹ ^ 3| ≤ F * ((a k).val * (R.val : ℝ)) ^ (-3 - ζ) :=
    hh w (hu.trans hu₁)
  exact (bottom_scale hR ht hu₀ hH hF (prediction_nonneg _ _)
    (show 0 ≤ d + ζ by linarith only [hd, h.lower, hζ]) hu' hb hp).trans (le_max_right _ _)

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
