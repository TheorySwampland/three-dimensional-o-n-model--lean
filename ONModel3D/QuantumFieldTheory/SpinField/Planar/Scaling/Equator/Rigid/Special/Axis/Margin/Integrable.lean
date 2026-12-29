module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Limit
import Mathlib.Tactic.FieldSimp

/-! The joint Fourier window has integrable absolute moments of every order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory
open Critical.Rotation (EnergyPoint)
open Poisson (transform)
open scoped ContDiff

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ} {f : ℝ → ℝ}

private theorem transform_integrable_weight (hq : 0 < q) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * ‖transform f x‖) (Spectral.weight q) := by
  obtain ⟨K, hK⟩ := exists_nat_gt q
  obtain ⟨δ, hδ, B, hB, hdecay⟩ := Poisson.jets q hf hfc (K + k)
  have hcap : Spectral.weight q ≤ ENNReal.ofReal 1 • Spectral.weight q := by simp
  have hmeas := (transform_memLp hq hcap hf hfc).aestronglyMeasurable
  refine ((Spectral.tail_integrable hq hK).const_mul B).mono'
    ((continuous_id.pow k).aestronglyMeasurable.mul hmeas.norm) ?_
  filter_upwards [Spectral.positive q] with x hx
  have hbound := (hdecay 0 0 (by simp) 0 (by simpa only [abs_zero] using hδ) (Real.log x)).2.1
  rw [Poisson.jet_zero, Poisson.squeeze_zero, Real.exp_log hx] at hbound
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (norm_nonneg _))]
  calc
    _ ≤ (1 + x) ^ k * (B / (1 + x) ^ (K + k)) :=
      mul_le_mul (pow_le_pow_left₀ hx.le (le_add_of_nonneg_left zero_le_one) _) hbound
        (norm_nonneg _) (by positivity)
    _ = B * Spectral.tail K x := by
      rw [Spectral.tail, pow_add]
      field_simp

theorem smeared_integrable (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (n k : ℕ) : Integrable (fun z => z.1 ^ k * ‖smearedTransform f n z‖) σ := by
  have haxis := ((transform_integrable_weight hq hf hfc k).smul_measure
    ENNReal.ofReal_ne_top).mono_measure hcap
  rw [← hm] at haxis
  have hj := haxis.comp_measurable measurable_fst
  have hLp := joint_transform_memLp hm hq hcap hf hfc
  refine hj.norm.mono' (measurable_fst.aestronglyMeasurable.pow k |>.mul
    (smearedTransform_memLp hLp n).aestronglyMeasurable.norm) ?_
  filter_upwards with z
  change ‖z.1 ^ k * ‖smearedTransform f n z‖‖ ≤ ‖z.1 ^ k * ‖transform f z.1‖‖
  rw [norm_mul, norm_mul, norm_norm, norm_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [smearedTransform, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_spatialFactor_le n z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
