module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift.Score
import Mathlib.Tactic.Linarith

/-! A sign-invariant test sees the common reversal mixture as the
actual conditional law. Resampling the larger cube then gives the
joint and independent integral identities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface
open Relay Relay.Angle

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D V : Finset Site} {β : ℝ}

theorem sign_integral (hi : Invariant β μ C) (hr : ResamplesWindow β C μ)
    (hc : C ⊆ D) {φ : ℝ → ℝ} (hf : ContinuousOn φ (Set.Ioi 0))
    (τ : SpinConfiguration 2) :
    (∫ y, φ (signAverage β μ D C τ y) * signAverage β μ D C τ y ∂base μ C) =
      ∫ σ, score β μ D C φ σ τ ∂(updateLaw β D τ).toMeasure := by
  let F (y) := φ (signAverage β μ D C τ y)
  have hF : Continuous F := hf.comp_continuous
    (continuous_curry τ (joint_signAverage β μ D C)) fun _ => signAverage_pos _ _ _ _ _ _
  have hc' (η) : Integrable (fun y => F y * channel β μ D C η y) (base μ C) :=
    (hF.fun_mul (continuous_channel _ _ _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₁ : (∫ y, F y * channel β μ D C (turn (-1) τ) y ∂base μ C) =
      ∫ σ, F (read C σ) ∂(updateLaw β D τ).toMeasure := by
    have h₂ : Continuous (fun σ => F (read C σ)) := hF.comp (continuous_read C)
    rw [integral_channel hr hc _ hF,turn_rotate,← rotate_updateLaw,rotateLaw,
      ProbabilityMeasure.toMeasure_map,integral_map
        (rotateConfig (XY.spinMul (-1))).measurable.aemeasurable
        h₂.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => by
      simpa only [turn_rotate,score,F] using left hi D φ σ τ)
  change (∫ y, F y * ((channel β μ D C τ y + channel β μ D C (turn (-1) τ) y)/2)
      ∂base μ C) = ∫ σ, F (read C σ) ∂(updateLaw β D τ).toMeasure
  simp only [← mul_div_assoc,mul_add,integral_div,integral_add (hc' _) (hc' _),
    h₁,integral_channel hr hc τ hF]
  linarith

theorem diagonal {F : Pair} (h : Test C (neighborhood D \ D) F)
    (hu : Updates β D μ) : (∫ σ, F σ σ ∂μ.toMeasure) =
      ∫ τ, ∫ σ, F σ τ ∂(updateLaw β D τ).toMeasure ∂μ.toMeasure := by
  have h₁ : Continuous (fun σ => F σ σ) :=
    h.continuous.comp (continuous_id.prodMk continuous_id)
  rw [hu.integral (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have h₂ : Continuous (fun σ => F σ τ) := continuous_curry τ (h.continuous.comp continuous_swap)
  simp only [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill D τ).measurable.aemeasurable h₁.aestronglyMeasurable,
    integral_map (continuous_fill D τ).measurable.aemeasurable h₂.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact h.right (fillRegion D τ y) (fun x hx =>
    dite_eq_right (Finset.mem_sdiff.mp hx).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift
