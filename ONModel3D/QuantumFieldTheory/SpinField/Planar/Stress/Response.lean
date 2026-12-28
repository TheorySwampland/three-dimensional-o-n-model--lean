module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Result

/-! # Constant calibration from true microscopic stresses

The first detector is a remote curl with strictly positive diagonal response.
The second translates only the first magnetic window. The proof retains the
observed factors, their asymptotic coefficients and the original tensor data.
The model inputs are the finite-box comparison, positive-distance prediction
bound, change-of-scale estimates and the microscopic Ward limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {Y : Part → ℕ → Observable}

/-- The reference comparison is valid for both types with their own
positive exponents. The same calibration supplies the coefficient map. -/
theorem Response.replaced_of_true (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hc : Calibrated ν Δ B z D)
    (hbox : Response.ThreeBox ν z)
    (hcomp : ∀ p, ∃ ε C : ℝ, 0 < ε ∧ FiniteComparison ν Δ p ε C ∧ MeterBound ν Δ p ε)
    (hp : ∀ p, PredictionComparison (Admissible p)) (hy : ∀ p, TrueResponse p (Y p)) :
    Response.Replaced ν S Δ B z D (fun p => responseCoefficient D p (Y p))
      (Response.latticeReading ν z Y) := by
  apply Response.replaced_of_small hν hS hc hbox
  intro p
  obtain ⟨_, _, hε, hf, hm⟩ := hcomp p
  exact (hy p).small hc hε hf hm (hp p)

/-- Equation (6) follows without a preliminary lower bound or any prescribed
rate for the measured factors. The reference limit only uses separated words. -/
theorem Response.tendsto_true (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ht : IsConformalStressTensor μ K Δ B G T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ) (hc : Calibrated ν Δ B z D)
    (hsep : Separated ν Δ B z D (correlations G) Response.mesh)
    (hbox : Response.ThreeBox ν z)
    (hcomp : ∀ p, ∃ ε C : ℝ, 0 < ε ∧ FiniteComparison ν Δ p ε C ∧ MeterBound ν Δ p ε)
    (hp : ∀ p, PredictionComparison (Admissible p)) (hy : ∀ p, TrueResponse p (Y p))
    (hw : Response.TrueWard μ Δ (Response.latticeReading ν z Y)) (p : Part) :
    Tendsto (fun n => responseCoefficient D p (Y p) n * D.factor p n) atTop (𝓝 1) :=
  Response.tendsto_products hS ht hm hΔ hsep hw
    (Response.replaced_of_true hν hS hc hbox hcomp hp hy) p

/-- Constant normalization preserves every allowed width, finite difference
and overlapping single-insertion test of the given lattice realization. -/
theorem IsLatticeStressTensor.constant_of_true_response
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ)
    (hbox : Response.ThreeBox ν z)
    (hcomp : ∀ p, ∃ ε C : ℝ, 0 < ε ∧ FiniteComparison ν Δ p ε C ∧ MeterBound ν Δ p ε)
    (hp : ∀ p, PredictionComparison (Admissible p)) (hy : ∀ p, TrueResponse p (Y p))
    (hw : Response.TrueWard μ Δ (Response.latticeReading ν z Y)) :
    ∃ l, HasConstantNormalization ν S z Δ B G T D l ∧
      ∀ p, Tendsto (responseCoefficient D p (Y p)) atTop (𝓝 (l p)⁻¹) := by
  have hr := Response.replaced_of_true hν hS h.calibrated hbox hcomp hp hy
  choose ε C hε hf hb using hcomp
  choose e hstep he using fun p => (hy p).step h.calibrated (hε p) (hf p) (hb p) (hp p)
  exact h.constant_of_response hS hm hΔ hw hr hstep he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
