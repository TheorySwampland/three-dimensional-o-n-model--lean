module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Limit

/-! Compact smooth windows are in the generator domain under the axial power bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory
open Critical.Rotation (EnergyPoint)
open Poisson (transform)
open scoped ContDiff

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ} {f : ℝ → ℝ}

theorem transform_momentum_memLp (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x : ℝ => (x : ℂ) * transform f x) 2 τ := by
  obtain ⟨δ, hδ, hjet⟩ := Spectral.jet_apply hq hf hfc
  let X := Spectral.profile q (Poisson.jet q f 0 0) 0 0
  have hwindow : ⇑X =ᵐ[Spectral.weight q] transform f := by
    simpa only [X, mul_zero, zero_div, Real.exp_zero, one_smul, Poisson.squeeze_zero, one_mul]
      using hjet 0 (by simpa only [abs_zero] using hδ) 0
  have he : (fun x : ℝ => (x : ℂ) * X x) =ᵐ[Spectral.weight q] fun x => (x : ℂ) * transform f x :=
    hwindow.mono fun x hx => congrArg ((x : ℂ) * ·) hx
  exact (((memLp_congr_ae he).mp (Spectral.jet_momentum hq hf hfc)).smul_measure
    ENNReal.ofReal_ne_top).mono_measure hcap

theorem joint_momentum_memLp (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun z => (z.1 : ℂ) * transform f z.1) 2 σ := by
  have h := transform_momentum_memLp hq hcap hf hfc
  rw [← hm] at h
  exact h.comp_of_map measurable_fst.aemeasurable

theorem smearedTransform_momentum_memLp (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (n : ℕ) : MemLp (fun z => (z.1 : ℂ) * smearedTransform f n z) 2 σ := by
  have h := joint_transform_memLp hm hq hcap hf hfc
  refine (joint_momentum_memLp hm hq hcap hf hfc).mono
    ((Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable.mul
      (smearedTransform_memLp h n).aestronglyMeasurable) ?_
  exact .of_forall fun z => by
    rw [smearedTransform, ← mul_assoc, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_spatialFactor_le n z)

theorem momentum_memLp_toLp {F : EnergyPoint → ℂ} (hF : MemLp F 2 σ)
    (h : MemLp (fun z => (z.1 : ℂ) * F z) 2 σ) :
    MemLp (fun z => (z.1 : ℂ) * hF.toLp F z) 2 σ :=
  (memLp_congr_ae (hF.coeFn_toLp.mono fun z hz => congrArg ((z.1 : ℂ) * ·) hz)).mpr h

private theorem integrable_second_moment {F : EnergyPoint → ℂ}
    (h : MemLp (fun z => (z.1 : ℂ) * F z) 2 σ) :
    Integrable (fun z => z.1 ^ 2 * ‖F z‖ ^ 2) σ := by
  refine (h.integrable_norm_pow two_ne_zero).congr (.of_forall fun z => ?_)
  change ‖(z.1 : ℂ) * F z‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem joint_second_moment (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun z => z.1 ^ 2 * ‖transform f z.1‖ ^ 2) σ ∧
      ∀ n, Integrable (fun z => z.1 ^ 2 * ‖smearedTransform f n z‖ ^ 2) σ :=
  ⟨integrable_second_moment (joint_momentum_memLp hm hq hcap hf hfc),
    fun n => integrable_second_moment (smearedTransform_momentum_memLp hm hq hcap hf hfc n)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
