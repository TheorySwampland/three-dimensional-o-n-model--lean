module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Gaussian readings on a finite table. The scale parameter is the standard deviation,
so the heat time in `centerstep/heat.md` is its square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]

/-- A table of independent standard normal variables. -/
abbrev noise (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Density of the reading at `z`, given the exact table `x`. -/
def pdf (σ : ℝ) (x z : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (x i) (σ ^ 2).toNNReal (z i)

/-- Read a table-valued function with independent additive Gaussian noise. -/
def read (W : Ω → ι → ℝ) (σ : ℝ) (ωg : Ω × (ι → ℝ)) : ι → ℝ :=
  W ωg.1 + σ • ωg.2

/-- Law of the Gaussian reading. -/
def observed (μ : Measure Ω) (W : Ω → ι → ℝ) (σ : ℝ) : Measure (ι → ℝ) :=
  (μ.prod (noise ι)).map (read W σ)

/-- Density of the Gaussian reading at positive scale. -/
def density (μ : Measure Ω) (W : Ω → ι → ℝ) (σ : ℝ) (z : ι → ℝ) : ℝ :=
  ∫ ω, pdf σ (W ω) z ∂μ

/-- Posterior law of the original sample after a Gaussian reading. -/
def post (μ : Measure Ω) (W : Ω → ι → ℝ) (σ : ℝ) (z : ι → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (pdf σ (W ω) z / density μ W σ z))

/-- Logarithmic slope of the convolved law, written as a posterior expectation. -/
def score (μ : Measure (ι → ℝ)) (σ : ℝ) (z : ι → ℝ) : ι → ℝ := fun i =>
  ∫ x, (x i - z i) / σ ^ 2 ∂post μ id σ z

/-- Coordinate derivatives of a density in the box. This includes the one-sided
derivatives at the endpoints used when integrating by parts. -/
structure LogSlope [DecidableEq ι] (d : ι → ℝ) (p : (ι → ℝ) → ℝ)
    (S : (ι → ℝ) → ι → ℝ) : Prop where
  cont : ContinuousOn S (Icc 0 d)
  deriv : ∀ x ∈ Icc 0 d, ∀ i : ι, HasDerivWithinAt
    (fun t => p (Function.update x i t)) (p x * S x i) (Icc 0 (d i)) (x i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
