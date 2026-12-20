module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.HeatFrequency
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.HeatPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.HeatWave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WindowPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.HarmonicReflection

/-! Three-dimensional heat inversion with angular Lebesgue frequency.
The factor (2π)³ returns the coefficient of the spatial Newton kernel.
No mass at the diagonal is omitted in the two applications of Fubini. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

open Real

theorem integral_inverse_square_window (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ q : Point 2, (1 / (∑ i, (q i)^2)) * ‖windowTransform f q‖^2) =
      (2 * π)^3 * newtonPair f f := by
  rw [integral_heat_frequency f hf,newtonPair,← integral_heat_pair f f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [integral_window_pair (integrable_heat ht)]
  apply integral_congr_ae
  filter_upwards with p
  rw [integral_heat_wave ht]
  rfl

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {a : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ → Scale} {u : Point 2 → ℝ}

theorem ContinuumSpectrum.newton_square (h : ContinuumSpectrum μ b a u)
    (hr : RotationalVariance μ b) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure) =
      (a * (2 * π)^3) * newtonPair f f := by
  rw [h.variance_radial hr f hf,integral_inverse_square_window f hf,mul_assoc]

theorem ContinuumSpectrum.newton_pair (h : ContinuumSpectrum μ b a u)
    (hr : RotationalVariance μ b)
    (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ ω, ω (directionTest b f) * ω (directionTest b g) ∂μ.toMeasure) =
      (a * (2 * π)^3) * newtonPair f g :=
  newton_pair_of_square hi b _ (h.newton_square hr) f g hf hg

theorem exists_newton_coefficient (hr : IsReflectionPositiveState ν.toMeasure) (b : SpinSpace N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
      HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ →
      RotationalVariance μ b → ∀ f g : RealTest, HasCompactSupport (⇑f) →
        HasCompactSupport (⇑g) →
        (∫ ω, ω (directionTest b f) * ω (directionTest b g) ∂μ.toMeasure) =
          c * newtonPair f g := by
  obtain ⟨a,ha,hw⟩ := exists_common_bound hr b
  refine ⟨a * (2 * π)^3,by positivity,?_⟩
  intro R μ hR hl hrot
  obtain ⟨u,h⟩ := hw hR hl
  exact h.newton_pair hrot (fun n g => (hl.2 n g).1)

theorem laplace_mul_prod_zero (hr : IsReflectionPositiveState ν.toMeasure)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (hrot : RotationalVariance μ b) (i : Fin 3) {n : ℕ}
    (f : RealTest) (g : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, 0 ≤ x i → f x = 0)
    (hG : ∀ j (x : Point 2), x i ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace f)) * (∏ j, ω (g j)) ∂μ.toMeasure) = 0 := by
  obtain ⟨c,_,hc⟩ := exists_newton_coefficient hr b
  exact integral_laplace_mul_prod_zero hr hl i b c (hc hR hl hrot) f g hf hg hF hG

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
