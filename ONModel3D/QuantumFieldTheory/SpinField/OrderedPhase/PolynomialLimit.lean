module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.PolynomialControl
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.VectorLimit

/-! The joint polynomial long-wave limit in embedding/polynomial.md for
a sphere-valued encoding. The image is only used for stationary infrared
control, spatial symmetries, mixing and reflection positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open PolynomialField
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N M : ℕ+} {β : ℝ} {Q : Spin N → Spin M}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_gaussian_limit_imageLaw (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hQ : ∀ j : Fin M, IsPolynomial (fun s => (Q s).val j)) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace M)) (μ : FieldLaw M),
      CommonAmplitude (imageLaw Q ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => (imageLaw Q ν).map
        (fluctuation (magnetization (imageLaw Q ν)) r)) μ := by
  obtain ⟨δ,hδ,h⟩ := exists_infraredControl_imageLaw hβ hQ
  have hc : Continuous Q := continuous_induced_rng.mpr
    (continuous_of_coordinates (Q := fun s => (Q s).val) hQ)
  exact exists_gaussian_limit_of_infrared (h ν he) hδ (reflectionPositive_imageLaw hc hr)

def polynomialField (Q : Spin N → Spin M) (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : Scale) : SpinConfiguration N → Field M :=
  fluctuation (magnetization (imageLaw Q ν)) r ∘ imageConfig Q

theorem continuous_polynomialField (hQ : Continuous Q)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (r : Scale) :
    Continuous (polynomialField Q ν r) :=
  (continuous_fluctuation _ r).comp (continuous_imageConfig hQ)

theorem map_polynomialField (hQ : Continuous Q) (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : Scale) : ν.map (polynomialField Q ν r) =
      (imageLaw Q ν).map (fluctuation (magnetization (imageLaw Q ν)) r) := by
  apply Subtype.ext
  simp only [polynomialField,imageLaw]
  exact (Measure.map_map (continuous_fluctuation _ _).measurable
    (continuous_imageConfig hQ).measurable).symm

theorem exists_polynomial_limit_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) (hQ : ∀ j : Fin M, IsPolynomial (fun s => (Q s).val j)) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace M)) (μ : FieldLaw M),
      CommonAmplitude (imageLaw Q ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (polynomialField Q ν r)) μ := by
  have hc : Continuous Q := continuous_induced_rng.mpr
    (continuous_of_coordinates (Q := fun s => (Q s).val) hQ)
  simp_rw [map_polynomialField hc]
  exact exists_gaussian_limit_imageLaw he hβ (reflectionPositive_of_four_le hN hβ he) hQ

theorem exists_encoded_limit_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace (width N))) (μ : FieldLaw (width N)),
      CommonAmplitude (imageLaw (encode N) ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (polynomialField (encode N) ν r)) μ :=
  exists_polynomial_limit_of_four_le hN hβ he (polynomial_encode N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
