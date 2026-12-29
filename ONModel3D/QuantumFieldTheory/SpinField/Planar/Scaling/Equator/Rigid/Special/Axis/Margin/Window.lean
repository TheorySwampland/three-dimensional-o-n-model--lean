module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Energy

/-! Fourier windows and their first energy moments read from the same marginal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory
open Critical.Rotation (EnergyPoint)
open Poisson (transform)
open scoped ContDiff

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ} {g : ℝ → ℝ}

private theorem read {f : ℝ → ℝ} (hσ : σ.map Prod.fst = τ) (hf : Integrable f τ) :
    Integrable f τ ∧ Integrable (fun z => f z.1) σ ∧
      (∫ z, f z.1 ∂σ) = ∫ x, f x ∂τ := by
  rw [← hσ] at hf ⊢
  exact ⟨hf, hf.comp_measurable measurable_fst,
    (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm⟩

theorem transform_memLp (hq : 0 < q)
    (h : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : MemLp (transform g) 2 τ := by
  obtain ⟨δ, hδ, hjet⟩ := Spectral.jet_apply hq hg hc
  let X := Spectral.profile q (Poisson.jet q g 0 0) 0 0
  have hwindow : ⇑X =ᵐ[Spectral.weight q]
      transform g := by
    simpa only [X, mul_zero, zero_div, Real.exp_zero, one_smul, Poisson.squeeze_zero, one_mul]
      using hjet 0 (by simpa only [abs_zero] using hδ) 0
  exact (((memLp_congr_ae hwindow).mp (Lp.memLp X)).smul_measure ENNReal.ofReal_ne_top).mono_measure h

theorem window_square (hσ : σ.map Prod.fst = τ) (hq : 0 < q)
    (h : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun x => ‖transform g x‖ ^ 2) τ ∧
      Integrable (fun z => ‖transform g z.1‖ ^ 2) σ ∧
      (∫ z, ‖transform g z.1‖ ^ 2 ∂σ) = ∫ x, ‖transform g x‖ ^ 2 ∂τ :=
  read hσ ((transform_memLp hq h hg hc).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

theorem window_energy (hσ : σ.map Prod.fst = τ) (hq : 0 < q)
    (h : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun x => x * ‖transform g x‖ ^ 2) τ ∧
      Integrable (fun z => z.1 * ‖transform g z.1‖ ^ 2) σ ∧
      (∫ z, z.1 * ‖transform g z.1‖ ^ 2 ∂σ) = ∫ x, x * ‖transform g x‖ ^ 2 ∂τ :=
  read hσ (Spectral.energy_integrable hq hg hc h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
