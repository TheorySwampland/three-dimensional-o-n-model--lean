module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Density

/-! A local nonnegative price integrable in the comparison volume is integrable
in the original state with the same change-of-volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Relay.Collar (Dominates)
open scoped ENNReal

variable {ν μ : Channel.State} {U V J W P : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

theorem law_le (X : ℝ) (hM : 0 ≤ M)
    (hν : ResamplesWindow betaChi U ν) (hμ : ResamplesWindow betaChi U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) {f : Magnetic.Sample → ℝ≥0∞}
    (hf : Measurable f) (ho : Magnetic.On U D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) ≤
      ENNReal.ofReal M * ∫⁻ p, f p ∂Magnetic.law μ X A := by
  rw [Magnetic.full X hν hd ha hf ho,Magnetic.full X hμ hd ha hf ho,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  have he := ENNReal.ofReal_le_ofReal (weight_le hν hμ hv h X D A p)
  rw [ENNReal.ofReal_mul hM] at he
  rw [mul_left_comm]
  exact mul_le_mul_right he (f p)

theorem mean_le (X : ℝ) (hM : 0 ≤ M)
    (hν : ResamplesWindow betaChi U ν) (hμ : ResamplesWindow betaChi U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) {f : Magnetic.Sample → ℝ}
    (hf : Measurable f) (ho : Magnetic.On U D A f) (hp : ∀ p, 0 ≤ f p)
    (hi : Integrable f (Magnetic.law μ X A)) :
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) ≤ M * ∫ p, f p ∂Magnetic.law μ X A := by
  have hh := law_le X hM hν hμ hv h hd ha hf.ennreal_ofReal
    (fun p q h₁ h₂ h₃ => congrArg ENNReal.ofReal (ho p q h₁ h₂ h₃))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ← ENNReal.ofReal_mul hM] at hh
  have hi' : Integrable f (Magnetic.law ν X A) :=
    ⟨hf.aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hp)] at hh
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg hp))).mp hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
end
