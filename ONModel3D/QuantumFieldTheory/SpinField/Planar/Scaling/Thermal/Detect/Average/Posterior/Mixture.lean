module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Posterior.Site
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Jensen's inequality for the neighbour likelihood mixed over the
posterior, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Channel

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Channel

variable {β : ℝ}

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

variable (ν : State) (i : Site)

variable (β) in
def mixture (μ : Measure Channel.Field) (σ : Channel.Field) : ℝ :=
  Real.log (∫ τ, Real.exp (logRatio β ν i σ τ) ∂μ)

theorem continuous_ratio_right (σ : Channel.Field) : Continuous (logRatio β ν i σ) := by
  have h : Continuous fun τ : Channel.Field => (σ, τ) := continuous_const.prodMk continuous_id
  have hc := ((continuous_logRatio (β := β)) ν i).comp h
  simpa only [Function.comp_def] using hc

theorem jensen (μ : Measure Channel.Field) [IsProbabilityMeasure μ] (σ : Channel.Field) :
    (∫ τ, logRatio β ν i σ τ ∂μ) ≤ mixture β ν i μ σ := by
  have hf := (continuous_ratio_right (β := β)) ν i σ
  have hg := convexOn_exp.map_integral_le (μ := μ) (f := logRatio β ν i σ)
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all μ (fun _ => Set.mem_univ _))
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hg)

/-- A bound on the loss with a single posterior. A common estimate
of both spins suffices, whether or not it takes values on the sphere. -/
theorem compare (μ : Measure Channel.Field) [IsProbabilityMeasure μ] (σ : Channel.Field)
    (e : Channel.Field → ℝ) (he : Integrable e μ)
    (hd : ∀ τ, ‖(σ i).val - (τ i).val‖ ≤ e σ + e τ) :
    logRatio β ν i σ σ - mixture β ν i μ σ ≤
      12 * |β| * (e σ + ∫ τ, e τ ∂μ) + (∫ τ, marginalLog β ν i τ ∂μ) -
        marginalLog β ν i σ := by
  have hc := ((continuous_marginalLog (β := β)) ν i).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hf := (continuous_ratio_right (β := β)) ν i σ
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have h₁ : Integrable (fun τ => 12 * |β| * (e σ + e τ)) μ :=
    ((integrable_const _).add he).const_mul _
  have h₂ : Integrable (fun τ => 12 * |β| * (e σ + e τ) + marginalLog β ν i τ) μ :=
    h₁.add hc
  have hm : (∫ τ, logRatio β ν i σ σ - logRatio β ν i σ τ ∂μ) ≤
      ∫ τ, 12 * |β| * (e σ + e τ) + marginalLog β ν i τ - marginalLog β ν i σ ∂μ := by
    apply integral_mono ((integrable_const _).sub hi) (h₂.sub (integrable_const _))
    intro τ
    have hk := ((local_bound (β := β)) i σ τ).trans (mul_le_mul_of_nonneg_left (hd τ) (by positivity))
    simp only [Pi.sub_apply, logRatio]
    linarith only [hk]
  rw [integral_sub (integrable_const _) hi, integral_sub h₂ (integrable_const _),
    integral_add h₁ hc, integral_const_mul,
    integral_add (integrable_const _) he] at hm
  simp only [integral_const, probReal_univ, one_smul] at hm
  exact (sub_le_sub_left (jensen ν i μ σ) _).trans hm

theorem mixture_bounded :
    ∃ B : ℝ, ∀ (μ : Measure Channel.Field) [IsProbabilityMeasure μ] (σ : Channel.Field),
      ‖mixture β ν i μ σ‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_logRatio ν i).continuousOn
  refine ⟨B, fun μ _ σ => ?_⟩
  have hf := (continuous_ratio_right (β := β)) ν i σ
  have hb (τ : Channel.Field) : |logRatio β ν i σ τ| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB (σ, τ) (Set.mem_univ _)
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have he := hf.rexp.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hl := integral_mono (integrable_const (μ := μ) (-B)) hi
    (fun τ => (abs_le.mp (hb τ)).1)
  have hm := integral_mono he (integrable_const (μ := μ) (Real.exp B))
    (fun τ => Real.exp_le_exp.mpr (abs_le.mp (hb τ)).2)
  simp only [integral_const, probReal_univ, one_smul] at hl hm
  have hg := integral_mono (integrable_const (μ := μ) (Real.exp (-B))) he
    (fun τ => Real.exp_le_exp.mpr (abs_le.mp (hb τ)).1)
  simp only [integral_const, probReal_univ, one_smul] at hg
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hl.trans (jensen ν i μ σ),
    (Real.log_le_log ((Real.exp_pos _).trans_le hg) hm).trans_eq (Real.log_exp B)⟩

theorem continuous_diagonal : Continuous fun σ : Channel.Field => logRatio β ν i σ σ := by
  have h : Continuous fun σ : Channel.Field => (σ, σ) := continuous_id.prodMk continuous_id
  have hc := ((continuous_logRatio (β := β)) ν i).comp h
  simpa only [Function.comp_def] using hc

theorem diagonal :
    (∫ σ, logRatio β ν i σ σ ∂ν.toMeasure) =
      Displacement.Report.Layer.marginalEntropy β ν {i} - Displacement.Report.Layer.E β ν {i} := by
  have h : Continuous fun σ : Channel.Field => (σ, σ) := continuous_id.prodMk continuous_id
  have hc : Continuous fun σ : Channel.Field => localLog β i σ σ := by
    simpa only [Function.comp_def] using (continuous_localLog i).comp h
  unfold logRatio
  rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_marginalLog ν i).integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold localLog marginalLog Displacement.Report.Layer.marginalEntropy Displacement.Report.Layer.E Displacement.Report.Layer.density
  ring

variable {ν}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Channel
end
