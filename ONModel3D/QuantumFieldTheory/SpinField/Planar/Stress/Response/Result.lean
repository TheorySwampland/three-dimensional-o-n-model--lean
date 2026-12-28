module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rate

/-! # The two constant units and positive-distance prediction rates

The microscopic Ward estimate is expressed entirely on the given lattice.
The magnetic pair is passed to its limit using the same normalization as in
the original stress tensor. The final bounds concern only the coefficient
of the response and the prediction at a fixed macroscopic distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology
open NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {Q : Response.Microscopic}

/-- Both estimates have the same stretched-exponential decay for this
response. The constants in the second may depend on the distance ratio. -/
def Response.Rate (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (p : Part) (Y : ℕ → Observable) (l : ℝ) : Prop :=
  ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
    (∃ E : ℝ, 0 < E ∧ ∀ᶠ n in atTop,
      |responseCoefficient D p Y n - l⁻¹| ≤ E * stretchedError a δ n) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop,
      prediction (Y n + ((n : ℝ) ^ 3 / l) • template Δ B z (D.base p) (polarization p))
        ⌊ρ * n⌋₊ ≤ E * stretchedError a δ n

/-- Read the positive constants and the prediction rates from one true
microscopic tensor. No convergence rate is asserted for the measured factors. -/
theorem IsLatticeStressTensor.constant_of_microscopic
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ)
    (hw : WallComparison ν) (hs : SpinPrediction z)
    (hcomp : ∀ p, ∃ ε C : ℝ, 0 < ε ∧ FiniteComparison ν Δ p ε C ∧ MeterBound ν Δ p ε)
    (hp : ∀ p, PredictionComparison (Admissible p))
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hy : ∀ p, TrueResponse p (Response.projection Q p))
    (hv : Response.MicroscopicWard ν S z Q) :
    ∃ l, HasConstantNormalization ν S z Δ B G T D l ∧
      ∀ p, Tendsto (responseCoefficient D p (Response.projection Q p)) atTop (𝓝 (l p)⁻¹) ∧
        Response.Rate Δ B z D p (Response.projection Q p) (l p) := by
  have hward := hv.trueWard hν hS hl.convergence h.continuum.insertion h.continuum.ward hc
    (fun p => (hy p).integrable)
  have ht := Response.tendsto_true hν hS h.continuum hl.normalized
    (one_half_pos.trans hl.lower) h.calibrated (h.limits _ Response.mesh_vanishing).1
    (Response.threeBox hν hw hs) hcomp hp hy hward
  choose ε C hε hf hm using hcomp
  choose l hpos hlim hr using fun p =>
    (hy p).limit_and_rate h.calibrated (hε p) (hf p) (hm p) (hp p) (ht p)
  exact ⟨l, h.constant_of_tendsto hS hpos hlim, hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
