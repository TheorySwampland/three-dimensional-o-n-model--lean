module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Even
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An even reading of a small box and any reading outside a larger box.
The joint mean is at most twice the product of the means, up to a power
of the scale ratio strictly above two and any power below one of the
mean of the outer reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay (turn)
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (evenLoss continuous_evenLoss)
open Thermal.Infrared.Panel.White

local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {ν : ProbabilityMeasure Ω} {A D : Finset Site} {W V : Ω → ℝ}

theorem update_outside (hV : DependsOn V (D : Set Site)ᶜ) (σ : Ω) :
    ∀ᵐ τ ∂(updateLaw β D σ).toMeasure, V τ = V σ := by
  have hc : Continuous (fillRegion D σ) := continuous_fill D σ
  have hp : ∀ᵐ τ ∂(updateLaw β D σ).toMeasure, τ ∈ Set.range (fillRegion D σ) := by
    rw [updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range (isCompact_range hc).measurableSet hc.measurable.aemeasurable
  filter_upwards [hp] with τ hτ
  obtain ⟨η,rfl⟩ := hτ
  exact hV fun x hx => by simp [fillRegion,show x ∉ D from hx]

private theorem bounded_integrable (μ : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : Measurable f)
    (h₀ : ∀ σ, 0 ≤ f σ) (h₁ : ∀ σ, f σ ≤ 1) : Integrable f μ.toMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun σ => by
    rw [Real.norm_of_nonneg (h₀ σ)]
    exact h₁ σ)

theorem even_joint (hν : IsGibbsState β ν) (hA : A ⊆ D) (hW : Measurable W)
    (h₀ : ∀ σ, 0 ≤ W σ) (h₁ : ∀ σ, W σ ≤ 1) (hdep : DependsOn W (A : Set Site))
    (hE : ∀ σ, W (turn (-1) σ) = W σ) (hV : Measurable V) (hv₀ : ∀ σ, 0 ≤ V σ)
    (hv₁ : ∀ σ, V σ ≤ 1) (hout : DependsOn V (D : Set Site)ᶜ) :
    (∫ σ, W σ * V σ ∂ν.toMeasure) ≤
      2 * (∫ σ, W σ ∂ν.toMeasure) * (∫ σ, V σ ∂ν.toMeasure) +
        2 * ∫ σ, evenLoss β ν D A σ * V σ ∂ν.toMeasure := by
  have hi : Integrable (fun σ => W σ * V σ) ν.toMeasure :=
    bounded_integrable ν (hW.mul hV) (fun σ => mul_nonneg (h₀ σ) (hv₀ σ))
      fun σ => (mul_le_mul (h₁ σ) (hv₁ σ) (hv₀ σ) zero_le_one).trans_eq (one_mul 1)
  have hiV := bounded_integrable ν hV hv₀ hv₁
  have he : Integrable (evenLoss β ν D A) ν.toMeasure :=
    (continuous_evenLoss β ν D A).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hie : Integrable (fun σ => evenLoss β ν D A σ * V σ) ν.toMeasure :=
    he.mul_bdd hV.aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (hv₀ σ)]
      exact hv₁ σ)
  rw [integral_update_of_gibbs hν D hi,mul_assoc,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add ((hiV.const_mul _).const_mul 2) (hie.const_mul 2)]
  refine integral_mono (integrable_update_of_gibbs hν D hi)
    (((hiV.const_mul _).const_mul 2).add (hie.const_mul 2)) fun σ => ?_
  have hu : (∫ τ, W τ * V τ ∂(updateLaw β D σ).toMeasure) =
      (∫ τ, W τ ∂(updateLaw β D σ).toMeasure) * V σ := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [update_outside hout σ] with τ hτ
    rw [hτ]
  have h := mul_le_mul_of_nonneg_right
    (even_update (resamplesWindow_of_gibbs hν A) hA hW h₀ h₁ hdep hE σ) (hv₀ σ)
  exact hu.trans_le (h.trans_eq (by ring))

theorem even_loss_moment : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν →
      ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
        (∫ σ, evenLoss betaChi ν (move o (box d)) (move o (box l)) σ ^ p ∂ν.toMeasure) ≤
          (C * ((l:ℝ)/d)^γ)^p := by
  obtain ⟨γ,K,hγ,hγ',hK,hf⟩ := Tower.square_first Current.bounded_twist
  have hg := zero_lt_two.trans hγ
  refine ⟨γ,hγ,hγ',fun p hp => ?_⟩
  obtain ⟨C,hC,h⟩ := Tower.center Current.bounded_twist hK hg hγ' p hp
  refine ⟨C,hC,fun ν hν o l d hl hd => ?_⟩
  have hβ := NonGaussian.Threshold.betaChi_pos.le
  let b : Thermal.Length.Band := ⟨betaChi,half_le_self hβ,le_rfl⟩
  have hν' : ν = XY.freeState b := free_unique hν (XY.freeState_free hβ)
  have hs := Tower.Scale.weaken (Tower.Scale.decay_scale hg hγ') hK
  have ht := h hs (Tower.local_square b) hl hd (hf b l d hl) o
  rw [Tower.Scale.decay_ratio hl (hl.trans hd),Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity),inv_div] at ht
  rw [hν']
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
