module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Transfer

/-! Constant normalization from centered cell measurements on the given
lattice. The cell field and the two measured factors use the prescribed
positive magnetic unit throughout. -/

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

/-- Both constants and the prediction rates follow from the unprojected
cell-averaged Ward formula and the comparison estimates. -/
theorem IsLatticeStressTensor.constant_of_cell
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ)
    (hw : WallComparison ν) (hs : SpinPrediction z)
    (hcomp : ∀ p, ∃ ε C : ℝ, 0 < ε ∧ FiniteComparison ν Δ p ε C ∧ MeterBound ν Δ p ε)
    (hp : ∀ p, PredictionComparison (Admissible p))
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hy : ∀ p, TrueResponse p (Response.projection Q p))
    (hv : Response.Cell.WardLimit ν z Q) :
    ∃ l, HasConstantNormalization ν S z Δ B G T D l ∧
      ∀ p, Tendsto (responseCoefficient D p (Response.projection Q p)) atTop (𝓝 (l p)⁻¹) ∧
        Response.Rate Δ B z D p (Response.projection Q p) (l p) := by
  have hr (p : Part) : Response.Small p (Response.residual Δ B z D p
      (Response.projection Q p) (responseCoefficient D p (Response.projection Q p))) := by
    obtain ⟨_, _, hε, hf, hm⟩ := hcomp p
    exact (hy p).small h.calibrated hε hf hm (hp p)
  have hv' := hv.microscopic hν hS hl.convergence h.continuum hl.normalized
    (one_half_pos.trans hl.lower) (h.limits _ Response.mesh_vanishing).1 hc
    (fun p => (hy p).integrable) h.calibrated (Response.threeBox hν hw hs) hr
  exact h.constant_of_microscopic hν hS hl hw hs hcomp hp hc hy hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
