module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.PolynomialLimit

/-! For every N ≥ 2 the classification supplies the maximality needed for the
Gaussian limit, the axial amplitude and the longitudinal criterion. The same
argument covers a joint spherical encoding through degree four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

section
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {e : Spin N} (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)

include hN hβ he

theorem reflectionPositive_of_two_le : IsReflectionPositiveState ν.toMeasure :=
  reflectionPositive_of_maximal hβ he.2.1 he.1 (ergodic_length_of_two_le hN hβ he)

theorem exists_gaussian_limit_of_two_le :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N),
      CommonAmplitude ν A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ :=
  exists_gaussian_limit_of_maximal hβ he.2.1 he.1 (ergodic_length_of_two_le hN hβ he)

theorem exists_axialAmplitude_of_two_le (hmag : magnetization ν = m • e.val) :
    ∃ α ℓ : ℝ, β * α ∈ Set.Icc (m^2) 1 ∧ β * ℓ ∈ Set.Icc 0 1 ∧ AxialAmplitude ν e α ℓ :=
  exists_axialAmplitude_of_maximal hβ he.2.1 he.1 (ergodic_length_of_two_le hN hβ he)
    hN hmag

theorem goldstone_iff_longitudinal_of_two_le (hp : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    (∃ (a : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < a ∧ m^2 ≤ β*a ∧ β*a ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e a μ) ↔
      LongitudinalZero ν e :=
  goldstone_iff_longitudinal_of_maximal hβ he.2.1 he.1 (ergodic_length_of_two_le hN hβ he)
    hN hp hmag

end

open PolynomialField

variable {N M : ℕ+} {β : ℝ} {Q : Spin N → Spin M}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_polynomial_limit_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) (hQ : ∀ j : Fin M, IsPolynomial (fun s => (Q s).val j)) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace M)) (μ : FieldLaw M),
      CommonAmplitude (imageLaw Q ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (polynomialField Q ν r)) μ := by
  have hc : Continuous Q := continuous_induced_rng.mpr
    (continuous_of_coordinates (Q := fun s => (Q s).val) hQ)
  simp_rw [map_polynomialField hc]
  exact exists_gaussian_limit_imageLaw he hβ (reflectionPositive_of_two_le hN hβ he) hQ

theorem exists_encoded_limit_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace (width N))) (μ : FieldLaw (width N)),
      CommonAmplitude (imageLaw (encode N) ν) A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (polynomialField (encode N) ν r)) μ :=
  exists_polynomial_limit_of_two_le hN hβ he (polynomial_encode N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
