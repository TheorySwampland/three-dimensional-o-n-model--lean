module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Loss
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The prediction error in a local graph is controlled by a fourth
moment there and a second moment in the density reference. The two spin
laws may differ, even on the conditioning wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface
open FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {μ π : ProbabilityMeasure Ω} {A D : Finset Site} {F G : Ω → ℝ}
    {a b M E : ℝ} {g : Ω → Fin 2 → ℝ}

theorem pair_bound (hf : Continuous F) (hg : Continuous G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : (∫ σ, F σ ^ 2 ∂π.toMeasure) ≤ a^2)
    (h₂ : (∫ σ, G σ ^ 2 ∂π.toMeasure) ≤ b^2) :
    |∫ σ, F σ * G σ ∂π.toMeasure| ≤ a*b := by
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp ?_
  rw [sq_abs,mul_pow]
  exact (sq_integral_mul_le hf hg).trans
    (mul_le_mul h₁ h₂ (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))

theorem resample_square (hπ : Updates β D π) (hf : Continuous F) :
    (∫ σ, wall β D F σ ^ 2 ∂π.toMeasure) ≤ ∫ σ, F σ ^ 2 ∂π.toMeasure := by
  have hi : Integrable (fun σ => F σ ^ 2) π.toMeasure :=
    (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hπ.integral hi]
  refine integral_mono (((continuous_wall β D hf).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hπ.integrable hi) fun σ => ?_
  simpa only [wall,mul_one,one_pow,integral_const,probReal_univ,one_smul] using
    sq_integral_mul_le (ρ := (updateLaw β D σ).toMeasure) hf (continuous_const (y := (1:ℝ)))

private theorem averaged (ha : 0 ≤ a) (he : 0 ≤ E) (hm : 0 ≤ M) (ham : a ≤ M)
    (hf : Continuous F) (hg : Continuous G)
    (h₁ : (∫ σ, F σ ^ 2 ∂π.toMeasure) ≤ E^2)
    (h₂ : (∫ σ, G σ ^ 2 ∂π.toMeasure) ≤ M^2) :
    (∫ σ, F σ * (2 * G σ + 4 * a) ∂π.toMeasure) ≤ 6 * E * M := by
  have hi : Integrable (fun σ => F σ * (2 * G σ)) π.toMeasure :=
    (hf.mul (continuous_const.mul hg)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable F π.toMeasure := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := (le_abs_self _).trans (pair_bound hf hg he hm h₁ h₂)
  have h' : (∫ σ, F σ ∂π.toMeasure) ≤ E := by
    have h₃ : (∫ _ : Ω, (1:ℝ) ^ 2 ∂π.toMeasure) ≤ (1:ℝ)^2 := by simp
    simpa using (le_abs_self _).trans (pair_bound hf continuous_const he zero_le_one h₁ h₃)
  simp only [mul_add]
  rw [integral_add hi (hj.mul_const _),integral_mul_const]
  simp_rw [mul_left_comm (F _) 2,integral_const_mul]
  linarith only [h,mul_le_mul_of_nonneg_right h' ha,mul_le_mul_of_nonneg_left ham he]

theorem prediction_error (hπ : Updates β D π) (hμ : ResamplesWindow β A μ)
    (hA : A ⊆ D) (hf : Continuous F) (hs : DependsOn F (A : Set Site))
    (hg : ∀ i, Continuous fun σ => g σ i)
    (hr : ∀ σ x, model β μ D A (g σ) x ∈ Set.Icc (0 : ℝ) 2)
    (hm : 0 ≤ M) (he : 0 ≤ E)
    (h₂ : (∫ σ, F σ ^ 2 ∂μ.toMeasure) ≤ M)
    (h₄ : (∫ σ, F σ ^ 4 ∂π.toMeasure) ≤ M^2)
    (hl : (∫ σ, error β μ D A g σ ^ 2 ∂π.toMeasure) ≤ E^2) :
    (∫ σ, (wall β D F σ - linear β μ D F (g σ)) ^ 2 ∂π.toMeasure) ≤ 6 * E * M := by
  have hc := continuous_error β μ D A hg
  have hd := continuous_wall β D (hf.pow 2)
  have hh : (∫ σ, wall β D (F ^ 2) σ ^ 2 ∂π.toMeasure) ≤ M^2 := by
    refine (resample_square hπ (hf.pow 2)).trans ?_
    simpa only [Pi.pow_apply,← pow_mul] using h₄
  refine le_trans ?_ (averaged (integral_nonneg fun _ => sq_nonneg _) he hm h₂ hc hd hl hh)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hc.mul ((continuous_const.mul hd).add continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun σ => ?_)
  exact wall_loss hμ hA hf hs σ (g σ) (hr σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
