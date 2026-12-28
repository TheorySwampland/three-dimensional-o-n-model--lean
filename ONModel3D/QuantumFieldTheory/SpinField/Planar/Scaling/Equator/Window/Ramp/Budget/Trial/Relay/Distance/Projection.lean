module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Score

/-! Both distances contract under an intermediate update. The
reference used for centering stays fixed as the update region changes. -/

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

theorem sign_tower (hi : Invariant β ν C) (hs : S ⊆ D)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    (∫ τ, signAverage β ν S C τ y ∂(updateLaw β D σ).toMeasure) =
      signAverage β ν D C σ y := by
  have ht (x : Pattern 2 C) : Integrable (fun τ => channel β ν S C τ x)
      (updateLaw β D σ).toMeasure :=
    (continuous_curry x ((LayerBridge.Exterior.continuous_ratio β S C ν).comp
      continuous_swap)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [signAverage, Collar.rotated_channel hi, integral_div, integral_add (ht _) (ht _),
    Collar.channel_tower β ν hs]

theorem gap_average {Z Y : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace Z]
    [SecondCountableTopology Y] [SecondCountableTopology Z] (i : Distance)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (π : Measure Y) [IsFiniteMeasure π]
    {f : Z → Y → ℝ} (hf : Continuous f.uncurry) (hp : ∀ z y, 0 ≤ f z y) :
    (∫ y, i.gap (∫ z, f z y ∂ρ) 1 ∂π) ≤ ∫ z, ∫ y, i.gap (f z y) 1 ∂π ∂ρ := by
  let u (z : Z) (y : Y) := i.gap (f z y) 1
  have hu : Continuous u.uncurry := i.continuous_gap hf continuous_const
  have hi : Integrable u.uncurry (ρ.prod π) :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  change _ ≤ ∫ z, ∫ y, u z y ∂π ∂ρ
  rw [integral_integral_swap hi]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => i.gap_nonneg _ _) hi.integral_prod_right
  exact ae_of_all _ fun y => i.mean ρ (continuous_curry y (hf.comp continuous_swap))
    (fun z => hp z y)

theorem score_compare (i : Distance) (hi : Invariant β ν C) (hs : S ⊆ D)
    (σ : SpinConfiguration 2) :
    i.score β ν D C σ ≤ ∫ τ, i.score β ν S C τ ∂(updateLaw β D σ).toMeasure := by
  simpa only [score, sign_tower hi hs] using i.gap_average
    (updateLaw β D σ).toMeasure (base ν C) (joint_signAverage β ν S C)
    (fun z y => (signAverage_pos _ _ _ _ _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
