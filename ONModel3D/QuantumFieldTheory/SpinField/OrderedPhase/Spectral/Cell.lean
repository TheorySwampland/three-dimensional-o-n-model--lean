module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.BochnerBasic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CellSpectrum

/-! The angular density includes the factor `(2π)⁻³` and vanishes outside
the frequency cell. Its real Fourier coefficients determine the second
moment of each finite weighted sum of scalar readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter QFTInfra.Foundation UnitAddTorus Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

structure Spectrum (G : Site → ℝ) (w : Point 2 → ℝ) : Prop where
  integrable : Integrable w
  nonneg : 0 ≤ᵐ[volume] w
  coefficient : ∀ z, G z = ∫ p, w p * (planeWave p (latticePoint 1 z)).re

variable {G : Site → ℝ} {w : Point 2 → ℝ} {ρ : ProbabilityMeasure FrequencyTorus}

theorem Represents.spectrum (h : Represents G ρ) (ha : ρ.toMeasure ≪ frequencyHaar) :
    Spectrum G (cellDensity ρ) := by
  refine ⟨integrable_cellDensity ha,Eventually.of_forall (cellDensity_nonneg ρ),fun z => ?_⟩
  have he := integral_cellDensity ha (Complex.continuous_re.comp (mFourier z).continuous).measurable
  have hi := (mFourier z).continuous.integrable_of_hasCompactSupport
    (μ := ρ.toMeasure) (.of_compactSpace _)
  simp only [Function.comp_apply,mFourier_toFrequency] at he
  rw [he]
  exact ((Complex.reCLM.integral_comp_comm hi).trans
    ((congrArg Complex.re (h z)).trans (Complex.ofReal_re _))).symm

namespace Spectrum

theorem integrable_coefficient (h : Spectrum G w) (z : Site) :
    Integrable (fun p => w p * (planeWave p (latticePoint 1 z)).re) := by
  apply h.integrable.mono'
  · exact h.integrable.aestronglyMeasurable.mul
      (Complex.continuous_re.comp (continuous_planeWave_left _)).aestronglyMeasurable
  filter_upwards [h.nonneg] with p hp
  rw [norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
  exact mul_le_of_le_one_right hp ((Complex.abs_re_le_norm _).trans_eq (norm_planeWave _ _))

private theorem weighted_eq (S : Finset Site) (c : Site → ℝ) (p : Point 2) :
    w p * ‖frequencyPolynomial S c p‖^2 =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * (w p * (planeWave p (latticePoint 1 (y-x))).re) := by
  simp only [norm_frequencyPolynomial_sq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem integrable_polynomial (h : Spectrum G w) (S : Finset Site) (c : Site → ℝ) :
    Integrable (fun p => w p * ‖frequencyPolynomial S c p‖^2) := by
  simp only [weighted_eq]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (h.integrable_coefficient (y-x)).const_mul (c x * c y)

theorem parseval (h : Spectrum G w) (S : Finset Site) (c : Site → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, c x * c y * G (y-x)) =
      ∫ p, w p * ‖frequencyPolynomial S c p‖^2 := by
  have hi (x y : Site) := (h.integrable_coefficient (y-x)).const_mul (c x * c y)
  simp only [weighted_eq]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_const_mul,h.coefficient]

theorem integral_sq_sum {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A : C(Spin N,ℝ)} (h : Spectrum (corr ν A) w) (ht : IsTranslationInvariant ν)
    (S : Finset Site) (c : Site → ℝ) :
    (∫ σ, (∑ x ∈ S, c x * A (σ x))^2 ∂ν.toMeasure) =
      ∫ p, w p * ‖frequencyPolynomial S c p‖^2 :=
  (integral_sq_sum_eq_corr ht A S c).trans (h.parseval S c)

end Spectrum
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
