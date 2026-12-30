module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Cap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Spectrum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A closed one-form of orbits which decays like the fourth inverse power of
the time has a spectrum with explicit energy bounds. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Probe (Clock)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Pair (axisPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped Topology InnerProductSpace

private theorem power_integral {D s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => D/(s+r)^4) (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), D/(s+r)^4) = D/(3*s^3) := by
  let F (r : ℝ) := -(D/3)*((s+r)^3)⁻¹
  have hd (r : ℝ) (hr : r ∈ Ici (0:ℝ)) : HasDerivAt F (D/(s+r)^4) r := by
    have hp : s+r ≠ 0 := by have : (0:ℝ) ≤ r := hr; positivity
    have h := ((((hasDerivAt_id r).const_add s).pow 3).inv (pow_ne_zero 3 hp)).const_mul (-(D/3))
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
    norm_num
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h₁ : Tendsto (fun r : ℝ => ((s+r)^3)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp (tendsto_atTop_add_const_left _ s tendsto_id)).inv_tendsto_atTop
    have h := h₁.const_mul (-(D/3))
    rwa [mul_zero] at h
  have h₀ : 0 - F 0 = D/(3*s^3) := by
    simp only [F,add_zero]
    field_simp
    ring
  rcases le_total 0 D with hD | hD
  · have hp (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : 0 ≤ D/(s+r)^4 := div_nonneg hD (by positivity)
    exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,
      (integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht).trans h₀⟩
  · have hp (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : D/(s+r)^4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hD (by positivity)
    exact ⟨integrableOn_Ioi_deriv_of_nonpos' hd hp ht,
      (integral_Ioi_of_hasDerivAt_of_nonpos' hd hp ht).trans h₀⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E} {D : ℝ}

omit [CompleteSpace E] in
theorem primitive_bound (hD : ∀ s > (0:ℝ), ‖w 0 (s,0)‖ ≤ D/s^4) {s : ℝ} (hs : 0 < s) :
    ‖primitive w (s,0)‖ ≤ D/(3*s^3) := by
  obtain ⟨hi,he⟩ := power_integral (D := D) hs
  rw [primitive,norm_neg,← he]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hD (s+r) (add_pos hs hr)

omit [CompleteSpace E] in
theorem kernel_bound (hD : ∀ s > (0:ℝ), ‖w 0 (s,0)‖ ≤ D/s^4) {r : ℝ} (hr : 0 < r) :
    kernel w (axisPoint r) ≤ (64/9*D^2) * r^(-6:ℝ) := by
  have h₁ : kernel w (axisPoint r) = ‖primitive w (r/2,0)‖^2 := by
    rw [kernel,axis_length hr.le,inner_self_eq_norm_sq_to_K]
    norm_cast
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (primitive_bound hD (half_pos hr)) 2
  have h₃ : r^(-6:ℝ) = (r^6)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_cast
  rw [h₁,h₃]
  refine h₂.trans_eq ?_
  field_simp
  ring

private theorem law_sfinite {P : QFTInfra.Foundation.Point 2 → ℝ} {σ : Measure EnergyPoint} (hσ : Law P σ) :
    SFinite σ := by
  let f (z : EnergyPoint) := ENNReal.ofReal (Real.exp (-(1*z.1)))
  have hm : Measurable f :=
    (Real.measurable_exp.comp (measurable_fst.const_mul (1:ℝ)).neg).ennreal_ofReal
  have : IsFiniteMeasure (σ.withDensity f) := isFiniteMeasure_withDensity_ofReal (hσ.integrable one_pos).2
  have he := withDensity_inv_same (μ := σ) hm (.of_forall fun z => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)
  rw [← he]
  infer_instance

omit [CompleteSpace E] in
/-- The spectrum of the one-form with its energy bounds. -/
theorem spectrum_caps (hD : ∀ s > (0:ℝ), ‖w 0 (s,0)‖ ≤ D/s^4) {σ : Measure EnergyPoint} (hσ : Law (kernel w) σ) :
    SFinite σ ∧ (∀ᵐ z ∂σ, 0 < z.1) ∧
      (∃ c : ℝ, σ.map Prod.fst ≤ ENNReal.ofReal c • Spectral.weight 6) ∧
      ∀ i, ∃ c : ℝ, (column σ i).map Prod.fst ≤ ENNReal.ofReal c • Spectral.weight 8 := by
  have hr := kernel_radial (w := w)
  have hb : ∀ r > (0:ℝ), kernel w (axisPoint r) ≤ (64/9*D^2) * r^(-(6:ℝ)) := fun r hr =>
    kernel_bound hD hr
  have h₁ := energy_cap hσ hr (by norm_num : (0:ℝ) < 6) hb
  have hp : ∀ᵐ z ∂σ, 0 < z.1 := by
    have h₂ : ∀ᵐ x ∂σ.map Prod.fst, 0 < x :=
      (Measure.absolutelyContinuous_of_le_smul h₁).ae_le (Spectral.positive 6)
    exact ae_of_ae_map measurable_fst.aemeasurable h₂
  have hf : SFinite σ := law_sfinite hσ
  refine ⟨hf,hp,⟨_,h₁⟩,fun i => ?_⟩
  have h₃ := column_cap hσ hr hp hb i
  rw [show (6:ℝ)+2 = 8 by norm_num] at h₃
  exact ⟨_,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
