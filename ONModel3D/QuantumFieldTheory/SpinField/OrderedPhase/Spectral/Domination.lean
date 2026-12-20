module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.MajorantScale
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Decay
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A single integrable majorant for the scaled spectral integrals.
Outside the frequency cell the density is zero. Each fixed frequency
eventually lies inside the cell, so the discrete decay bound also passes
to the continuous Fourier transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory QFTInfra.Foundation Critical
open scoped Topology

variable {G : Site → ℝ} {w : Point 2 → ℝ} {A : ℝ → ℝ}

private theorem eventually_spacing_le_one {R : ℕ → Scale} (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, (spacing (R n)).val ≤ 1 := by
  have ht : Tendsto (fun n => (spacing (R n)).val) atTop (𝓝 0) := vanishing_spacing hR
  exact ht.eventually (ge_mem_nhds zero_lt_one)

theorem exists_scaled_domination (h : Spectrum G w) (ha : AxialProfile w A)
    (hs : ∀ p ∉ frequencyCell, w p = 0) {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ g : Point 2 → ℝ, Integrable g ∧ ∀ᶠ n in atTop, ∀ᵐ q ∂volume,
      ‖scaledDensity w (R n) q * ‖sampledTransform (spacing (R n)) f q‖^2‖ ≤ g q := by
  obtain ⟨D,hD,hbound⟩ := exists_scaledDensity_bound ha hs
  obtain ⟨C,_,hdecay⟩ := exists_sampledTransform_decay f hf
  refine ⟨_,integrable_majorant.const_mul (D * C^2),?_⟩
  filter_upwards [eventually_spacing_le_one hR] with n hn
  filter_upwards [scaledDensity_nonneg h.nonneg (R n),hbound (R n)] with q hq hb
  by_cases hc : (R n).val⁻¹ • q ∈ frequencyCell
  · rw [Real.norm_of_nonneg (mul_nonneg hq (sq_nonneg _))]
    refine (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) (hdecay _ hn q hc) 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    simp only [div_eq_mul_inv,← inv_pow,mul_pow]
    ring
  · rw [scaledDensity_eq_zero hs (R n) hc,zero_mul,norm_zero]
    positivity

theorem exists_windowTransform_decay (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Point 2, ‖windowTransform f q‖ ≤ C / (1 + ‖q‖) := by
  obtain ⟨C,hC,hdecay⟩ := exists_sampledTransform_decay f hf
  obtain ⟨R,hR⟩ := exists_seq_tendsto (atTop : Filter Scale)
  have ha : Tendsto (fun n => (spacing (R n)).val) atTop (𝓝 0) := vanishing_spacing hR
  refine ⟨C,hC,fun q => ?_⟩
  refine le_of_tendsto (tendsto_sampledTransform (vanishing_spacing hR) f q).norm ?_
  have ht : Tendsto (fun n => ‖(spacing (R n)).val • q‖) atTop (𝓝 0) := by
    simpa only [zero_smul,norm_zero] using (ha.smul_const q).norm
  filter_upwards [eventually_spacing_le_one hR,ht.eventually (ge_mem_nhds Real.pi_pos)]
    with n hn hq
  apply hdecay _ hn
  intro i _
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans hq

theorem integrable_window_inverse_square (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q : Point 2 => ‖q‖⁻¹ ^ 2 * ‖windowTransform f q‖^2) := by
  obtain ⟨C,_,hdecay⟩ := exists_windowTransform_decay f hf
  refine (integrable_majorant.const_mul (C^2)).mono' ?_ ?_
  · have hm := (continuous_windowTransform f).measurable
    fun_prop
  filter_upwards with q
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdecay q) 2)
    (sq_nonneg _)).trans_eq ?_
  rw [div_eq_mul_inv,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
