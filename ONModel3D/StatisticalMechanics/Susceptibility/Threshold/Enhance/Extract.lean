module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Series

/-! Expand an added local interaction against a centered outer cosine.
Each current term is a nonnegative multiple of one covariance in the
original graph. A single prescribed term therefore gives a lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open MeasureTheory PhaseDiagram PhaseDiagram.XY
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Separation (interaction expansion)
open XY.Current (direction monomial rate)

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]
  (q : E → Charge I) (A : E → ℝ) (p : Charge I)

private def centered : C(I → Circle,ℝ) →L[ℝ] ℝ :=
  ReflectionKernel.functional (product I)
    ((Separation.character p - XY.fourier q A p • (1 : C(I → Circle,ℝ))) * interaction q A)
    (ContinuousMap.id _)

private theorem centered_apply (F : C(I → Circle,ℝ)) :
    centered q A p F =
      (∫ x, re (p x) * F x * angleWeight q A 1 x ∂product I) -
      XY.fourier q A p * ∫ x, F x * angleWeight q A 1 x ∂product I := by
  have h (G : C(I → Circle,ℝ)) :
      Integrable (fun x => G x * angleWeight q A 1 x) (product I) :=
    (G.continuous.mul (continuous_angleWeight q A 1)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi : Integrable (fun x => re (p x) * F x * angleWeight q A 1 x) (product I) :=
    h (Separation.character p * F)
  rw [← integral_const_mul,← integral_sub hi ((h F).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  change (re (p x) - XY.fourier q A p * 1) * angleWeight q A 1 x * F x = _
  ring

private theorem centered_character (u : Charge I) :
    centered q A p (Separation.character u) / XY.partition q A 1 =
      mark (XY.fourier q A) p u := by
  rw [centered_apply,sub_div,mul_div_assoc,mark,← Current.fourier_product]
  rfl

variable {A} (r : J → Charge I) {B : E → ℝ} {b : J → ℝ}

private theorem centered_interaction
    (he : ∀ x, angleWeight q A 1 x * angleWeight r b 1 x = angleWeight q B 1 x) :
    centered q A p (interaction r b) / XY.partition q A 1 =
      XY.partition q B 1 / XY.partition q A 1 * (XY.fourier q B p - XY.fourier q A p) := by
  have hr (x) : interaction r b x * angleWeight q A 1 x = angleWeight q B 1 x :=
    (mul_comm _ _).trans (he x)
  rw [centered_apply]
  simp only [mul_assoc (re (p _)),hr]
  change (coefficient q B p - XY.fourier q A p * XY.partition q B 1) / _ = _
  rw [show XY.fourier q B p = coefficient q B p / XY.partition q B 1 from rfl]
  have hz := (XY.partition_pos q B 1).ne'
  field_simp

theorem extract (ha : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j)
    (he : ∀ x, angleWeight q A 1 x * angleWeight r b 1 x = angleWeight q B 1 x)
    (m : Current.Arrow J → ℕ) :
    Current.weight (rate b) m * mark (XY.fourier q A) p (monomial (direction r) m) ≤
      XY.partition q B 1 / XY.partition q A 1 * (XY.fourier q B p - XY.fourier q A p) := by
  have h1 : Separation.character (1 : Charge I) = 1 := by ext; simp [Separation.character,re]
  have hs := (expansion r b 1 (centered q A p)).div_const (XY.partition q A 1)
  simp only [h1,one_mul,mul_div_assoc,centered_character,centered_interaction q p r he] at hs
  exact le_hasSum hs m fun k _ => mul_nonneg
    (Current.weight_nonneg (Current.rate_nonneg hb) _) (mark_nonneg _ ha _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
