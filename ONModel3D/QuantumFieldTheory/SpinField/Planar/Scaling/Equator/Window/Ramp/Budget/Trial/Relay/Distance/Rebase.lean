module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Projection
import Mathlib.Tactic.FieldSimp

/-! Use one and the same reference for the prediction and the local
mean of its conditional density. Replacing this reference is exact
at each spin pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open LayerBridge.Exterior (continuous_read)

/-- Radon density of the true inner marginal in the fixed reference. -/
def density (β : ℝ) (ν μ : ProbabilityMeasure (SpinConfiguration 2))
    (C : Finset Site) (y : Pattern 2 C) :=
  windowDensity 2 C (β, μ) y / windowDensity 2 C (β, ν) y

theorem density_pos (β : ℝ) (ν μ : ProbabilityMeasure (SpinConfiguration 2))
    (C : Finset Site) (y : Pattern 2 C) : 0 < density β ν μ C y :=
  div_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)

theorem continuous_density (β : ℝ) (ν μ : ProbabilityMeasure (SpinConfiguration 2))
    (C : Finset Site) : Continuous (density β ν μ C) :=
  (windowDensity _ _ (β, μ)).continuous.div (windowDensity _ _ (β, ν)).continuous
    (fun _ => (windowDensity_pos _ _ _).ne')

theorem change_base (hν : ResamplesWindow β C ν) (hμ : ResamplesWindow β C μ)
    {F : Pattern 2 C → ℝ} (hF : Continuous F) :
    (∫ y, F y ∂base μ C) = ∫ y, density β ν μ C y * F y ∂base ν C := by
  have hg : Continuous fun y => density β ν μ C y * F y := (continuous_density β ν μ C).mul hF
  rw [base, base, integral_map (continuous_read _).measurable.aemeasurable
    hF.aestronglyMeasurable, integral_map (continuous_read _).measurable.aemeasurable
    hg.aestronglyMeasurable]
  refine (integral_window hμ hF.measurable).trans ((Eq.trans ?_
    (integral_window hν hg.measurable).symm))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ = density β ν μ C y * F y * _
  rw [density, mul_comm (_ / _) (F y), mul_assoc, div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne']

theorem sign_change (β : ℝ) (ν μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    density β ν μ C y * signAverage β μ D C σ y = signAverage β ν D C σ y := by
  simp only [density, signAverage, channel, LayerBridge.Exterior.ratio]
  have hν := (windowDensity_pos β ν y).ne'
  have hμ := (windowDensity_pos β μ y).ne'
  field_simp

theorem change_score (i : Distance) (hν : ResamplesWindow β C ν)
    (hμ : ResamplesWindow β C μ) (D : Finset Site) (σ : SpinConfiguration 2) :
    i.score β μ D C σ =
      ∫ y, i.gap (signAverage β ν D C σ y) (density β ν μ C y) ∂base ν C := by
  have hc : Continuous (signAverage β μ D C σ) := continuous_curry σ (joint_signAverage _ _ _ _)
  rw [score, change_base hν hμ (i.continuous_gap hc continuous_const)]
  simp only [← i.gap_mul (density_pos _ _ _ _ _).le, sign_change, mul_one]

theorem sign_mean (hi : Invariant β μ C) (hu : Updates β D μ)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (y : Pattern 2 C) :
    (∫ σ, signAverage β ν D C σ y ∂μ.toMeasure) = density β ν μ C y := by
  have he (σ) := (sign_change β ν μ D C σ y).symm
  have ht (x : Pattern 2 C) : Integrable (fun τ => channel β μ D C τ x) μ.toMeasure :=
    (continuous_curry x ((LayerBridge.Exterior.continuous_ratio β D C μ).comp
      continuous_swap)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he, integral_const_mul]
  simp only [signAverage, Collar.rotated_channel hi, integral_div, integral_add (ht _) (ht _),
    channel_average hu]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
