module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Profile
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Definition

/-! The statements used by summable/loss.md (3). The first three are the
consequences of a nonvanishing infrared amplitude in plateau/drift.md, at all
large radii. The last one is the upper half of the third line of
summable/loss.md (3), which rests on arrival/ratio.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Filter MeasureTheory
open Duration (windowed two)
open scoped Topology

variable {N : ℕ+}

/-- The infrared amplitude has a positive limit along all radii, plateau/drift.md. -/
def Amplitude (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A)

/-- The Newton limit along all radii, plateau/drift.md. -/
def Newtonian (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  Tensor.IsNewtonian i j ν fun n => n

/-- The Wick property along all radii, plateau/drift.md. -/
def Wick (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  Tensor.IsWick i j ν fun n => n

/-- On a late interval on which the second charge halves, the two ordinary bridges from
the smooth source to the Laplace window at the far end miss a fixed part of the product
of the two single bridges, arrival/ratio.md (1). The page gives the limit of the ratio
of the two sides without `θ`, which is the limit of `u b / u a`, hence any `θ > 1 / 2`. -/
def Arrival (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∀ᶠ a : ℕ in atTop, ∀ b, a < b → relative i j ν b ≤ relative i j ν a / 2 →
    windowed i j ν {seed (2 ^ a / 1000), seed (2 ^ a / 1000)} {wave b, wave b} / 2 ≤
      θ * two i j ν (seed (2 ^ a / 1000)) (wave b) ^ 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end
