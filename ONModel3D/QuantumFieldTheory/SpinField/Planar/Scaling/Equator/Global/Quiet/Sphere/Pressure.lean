module

public import Mathlib.Probability.Moments.Tilted

/-! For a source with all real exponential moments, the logarithm
of the partition function differentiates to the tilted mean and
then to the tilted variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {α : Type*} [MeasurableSpace α]

def pressure (μ : Measure α) (X : α → ℝ) (T : ℝ) : ℝ :=
  Real.log (∫ ω, Real.exp (T * X ω) ∂μ)

variable {μ : Measure α} {X : α → ℝ}

private theorem exp_interior (h : ∀ T : ℝ, Integrable (fun ω => Real.exp (T * X ω)) μ)
    (T : ℝ) : T ∈ interior (integrableExpSet X μ) := by
  have he : integrableExpSet X μ = univ := eq_univ_of_forall h
  rw [he, interior_univ]
  exact mem_univ _

theorem partition_pos [IsProbabilityMeasure μ]
    (h : ∀ T : ℝ, Integrable (fun ω => Real.exp (T * X ω)) μ) (T : ℝ) :
    0 < ∫ ω, Real.exp (T * X ω) ∂μ :=
  mgf_pos (h T)

theorem pressure_deriv [IsProbabilityMeasure μ]
    (h : ∀ T : ℝ, Integrable (fun ω => Real.exp (T * X ω)) μ) (T : ℝ) :
    HasDerivAt (pressure μ X)
      ((∫ ω, X ω * Real.exp (T * X ω) ∂μ) / (∫ ω, Real.exp (T * X ω) ∂μ)) T :=
  (hasDerivAt_mgf (exp_interior h T)).log (partition_pos h T).ne'

theorem pressure_second (h : ∀ T : ℝ, Integrable (fun ω => Real.exp (T * X ω)) μ) (T : ℝ) :
    HasDerivAt (deriv (pressure μ X)) (Var[X; μ.tilted (fun ω => T * X ω)]) T := by
  have ht := exp_interior h T
  change HasDerivAt (deriv (cgf X μ)) _ T
  rw [variance_tilted_mul ht, iteratedDeriv_succ, iteratedDeriv_one]
  exact (analyticAt_cgf ht).deriv.differentiableAt.hasDerivAt

theorem pressure_second_integral
    (h : ∀ T : ℝ, Integrable (fun ω => Real.exp (T * X ω)) μ) (T : ℝ) :
    iteratedDeriv 2 (pressure μ X) T =
      (∫ ω, (X ω - deriv (pressure μ X) T) ^ 2 * Real.exp (T * X ω) ∂μ) /
        (∫ ω, Real.exp (T * X ω) ∂μ) :=
  iteratedDeriv_two_cgf_eq_integral (exp_interior h T)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
