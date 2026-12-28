module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Variation

/-! The two local distance readings are positive, bounded and
continuous. Their dependence on the configuration is confined to
the first exterior layer of the larger box. -/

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

/-- Read one of the two distances for a conditional window after
averaging over the common sign. -/
def score (i : Distance) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) :=
  ∫ y, i.gap (signAverage β ν D C σ y) 1 ∂base ν C

theorem score_variation (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) : variation.score β ν D C = Collar.variation β ν D C := rfl

theorem score_square (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) : square.score β ν D C = evenLoss β ν D C := rfl

theorem continuous_score (i : Distance) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) : Continuous (i.score β ν D C) := by
  cases i
  · exact Collar.continuous_variation _ _ _ _
  exact continuous_evenLoss _ _ _ _

theorem score_nonneg (i : Distance) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) :
    0 ≤ i.score β ν D C σ := integral_nonneg fun _ => i.gap_nonneg _ _

theorem score_upper (i : Distance) (hν : ResamplesWindow β C ν) (h : C ⊆ D)
    (σ : SpinConfiguration 2) : i.score β ν D C σ ≤ 2 := by
  have hk : Continuous (signAverage β ν D C σ) :=
    continuous_curry σ (joint_signAverage _ _ _ _)
  have hi := hk.integrable_of_hasCompactSupport (μ := base ν C) (.of_compactSpace _)
  have hu := i.continuous_gap hk (continuous_const (y := (1 : ℝ)))
  have ht := integral_mono (hu.integrable_of_hasCompactSupport (μ := base ν C) (.of_compactSpace _))
    (hi.add (integrable_const 1)) (fun y => i.gap_le (signAverage_pos _ _ _ _ _ _).le zero_le_one)
  simp only [Pi.add_apply] at ht
  rw [integral_add hi (integrable_const _), Collar.sign_mass hν h, integral_const,
    probReal_univ, one_smul, one_add_one_eq_two] at ht
  exact ht

theorem sign_boundary (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (he : ∀ x ∈ neighborhood D \ D, σ x = τ x) :
    signAverage β ν D C σ = signAverage β ν D C τ := by
  funext y
  have ht : ∀ x ∈ neighborhood D \ D, turn (-1) σ x = turn (-1) τ x := by
    intro x hx
    simp only [turn, he x hx]
  rw [signAverage, signAverage, channel_on_boundary β ν h he, channel_on_boundary β ν h ht]

theorem score_boundary (i : Distance) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (he : ∀ x ∈ neighborhood D \ D, σ x = τ x) :
    i.score β ν D C σ = i.score β ν D C τ := by
  simp only [score, sign_boundary β ν h he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
