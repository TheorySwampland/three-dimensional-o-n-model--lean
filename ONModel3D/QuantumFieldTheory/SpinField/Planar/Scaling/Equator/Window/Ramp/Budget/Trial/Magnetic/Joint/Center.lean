module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Residual

/-! # Integrated error of the two clipped report tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open Signs Signs.Tail

variable (μ : Channel.State) (X : ℝ) (D : Finset White.Tag) (A : Finset Tag)
    (p : Output)

def centeredValue (g : Channel.Field → ℝ) : ℝ :=
  (∫ σ, g σ * likelihood X D A σ p ∂μ.toMeasure) - ∫ σ, g σ ∂μ.toMeasure

theorem residual_integral {g f : Channel.Field → ℝ} (hg : Continuous g) (hf : Continuous f) :
    centeredValue μ X D A p g - raw μ X D A f (∫ σ, f σ ∂μ.toMeasure) p =
      ∫ σ, residual X D A σ p g f ∂μ.toMeasure := by
  have hk : Integrable (fun σ => g σ * likelihood X D A σ p) μ.toMeasure :=
    (hg.mul (continuous_likelihood ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr : Integrable (fun σ => f σ * signedValue X D A σ p) μ.toMeasure :=
    (hf.mul (signed_continuous ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi := hg.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  have hj := hf.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  have ha : Integrable (fun σ => g σ * likelihood X D A σ p - g σ) μ.toMeasure := hk.sub hi
  have hb : Integrable (fun σ => f σ * signedValue X D A σ p - f σ) μ.toMeasure := hr.sub hj
  simp only [residual]
  rw [integral_sub ha hb,integral_sub hk hi,integral_sub hr hj]
  simp only [centeredValue,raw,signedValue,mul_assoc]

theorem error_le {g f : Channel.Field → ℝ} (hg : Continuous g) (hf : Continuous f)
    {L : Finset Tag} {q : ℕ}
    (ht : ∀ σ, |residual X D A σ p g f| ≤ cost X D A L q σ p) :
    |centeredValue μ X D A p g - raw μ X D A f (∫ σ, f σ ∂μ.toMeasure) p| ≤
      fee μ X D A L q p := by
  rw [residual_integral μ X D A p hg hf]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((continuous_cost ..).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ ht)

theorem center_old {q : ℕ} (hq : 2 ≤ q) :
    |centeredValue μ X D A p (fun _ => 1) - raw μ X D A (fun _ => 1) 1 p| ≤
      fee μ X D A A q p := by
  simpa only [integral_const,probReal_univ,one_smul] using error_le μ X D A p
    continuous_const continuous_const (fun σ => old_error X D A σ p hq)

theorem center_trial {q : ℕ} {j : Tag} (hj : j ∉ A) (hq : 2 ≤ q) (i : Fin 2) :
    |centeredValue μ X D A p (Tail.clipped j i) -
      raw μ X D A (leg j i) (∫ σ, leg j i σ ∂μ.toMeasure) p| ≤
        fee μ X D A (insert j A) q p :=
  error_le μ X D A p (continuous_clipped j i) (continuous_leg j i)
    fun σ => trial_error X D A σ p hj hq i

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
