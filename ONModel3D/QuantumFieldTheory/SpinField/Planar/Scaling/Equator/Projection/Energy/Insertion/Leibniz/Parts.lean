module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Leibniz.Jet
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Compact support is preserved by directional differentiation and
allows moving each derivative onto the real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open QFTInfra.Foundation MeasureTheory
open scoped ContDiff

theorem jet_compact {n : ℕ} (y : Config 2 n) {g : Config 2 n → ℝ}
    (hc : HasCompactSupport g) (j : ℕ) : HasCompactSupport (jet y j g) := by
  induction j with
  | zero => exact hc
  | succ j ih => exact ih.fderiv_apply ℝ y

theorem jet_parts {n : ℕ} (y : Config 2 n) {g : Config 2 n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ)
    {F : Config 2 n → ℂ} (hF : ContDiff ℝ 1 F) :
    (∫ x, fderiv ℝ F x y * (jet y j g x : ℂ)) =
      -(∫ x, F x * (jet y (j+1) g x : ℂ)) := by
  have hj := jet_smooth y hg j
  have hj' := jet_smooth y hg (j+1)
  have hF' := (hF.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := y))
  have h₁ : Integrable (fun x => jet y (j+1) g x • F x) :=
    (hj'.continuous.smul hF.continuous).integrable_of_hasCompactSupport
      (jet_compact y hc (j+1)).smul_right
  have h₂ : Integrable (fun x => jet y j g x • fderiv ℝ F x y) :=
    (hj.continuous.smul hF').integrable_of_hasCompactSupport (jet_compact y hc j).smul_right
  have h₃ : Integrable (fun x => jet y j g x • F x) :=
    (hj.continuous.smul hF.continuous).integrable_of_hasCompactSupport
      (jet_compact y hc j).smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := jet y j g) (g := F) (v := y) h₁ h₂ h₃
    (fun x _ => hj.differentiable (by simp) x) (fun x _ => hF.differentiable one_ne_zero x)
  change (∫ x, jet y j g x • fderiv ℝ F x y) = -(∫ x, jet y (j+1) g x • F x) at h
  simpa only [Complex.real_smul, mul_comm] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
