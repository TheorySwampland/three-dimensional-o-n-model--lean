module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Projection
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Quartic

/-! A fourth-moment estimate on the unscaled Gibbs projection gives
both moments required for the normalized magnetic forecast. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Mesh

local notation "Ω" => SpinConfiguration 2

theorem forecast_bound (d : Length.Band) (s : Spacing) {W : Ω → ℝ} (hw : Continuous W) {D : ℝ}
    (h : (∫ σ, (Contact.project d (Forecast.domain s) W σ)^4
      ∂(XY.freeState d).toMeasure) ≤ (s.val^3 * D)^4) :
    let V := fun σ => (s.val^3)⁻¹ * W σ
    (∫ σ, (Forecast.prediction d s V σ)^2 ∂(XY.freeState d).toMeasure) ≤ D^2 ∧
      (∫ σ, (Forecast.prediction d s V σ)^4 ∂(XY.freeState d).toMeasure) ≤ D^4 := by
  intro V
  let μ := (XY.freeState d).toMeasure
  let F := Forecast.prediction d s V
  have hscale (σ : Ω) : F σ = (s.val^3)⁻¹ * Contact.project d (Forecast.domain s) W σ := by
    simp only [F,Forecast.prediction,Contact.project,V,integral_const_mul]
  have h₄ : (∫ σ, (F σ)^4 ∂μ) ≤ D^4 := calc
    _ = ((s.val^3)⁻¹)^4 * (∫ σ, (Contact.project d (Forecast.domain s) W σ)^4 ∂μ) := by
      simp only [hscale,mul_pow,integral_const_mul]
    _ ≤ ((s.val^3)⁻¹)^4 * (s.val^3 * D)^4 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = D^4 := by
      rw [← mul_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 s.property.ne'),one_mul]
  refine ⟨?_,h₄⟩
  have hF : Continuous F :=
    Contact.project_continuous d (Forecast.domain s) (continuous_const.mul hw)
  have hi : Integrable (fun σ => (F σ)^2) μ :=
    (hF.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => ((F σ)^2)^2) μ :=
    ((hF.pow 2).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (sq_le_sq₀ (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg D)).mp
  calc
    _ ≤ ∫ σ, ((F σ)^2)^2 ∂μ := Grid.sq_average_le hi hj
    _ = ∫ σ, (F σ)^4 ∂μ := by simp only [← pow_mul,show (2:ℕ)*2 = 4 from rfl]
    _ ≤ D^4 := h₄
    _ = (D^2)^2 := by ring

theorem forecast_bound_lpNorm (d : Length.Band) (s : Spacing) {W : Ω → ℝ}
    (hw : Continuous W) {D : ℝ}
    (h : lpNorm (Contact.project d (Forecast.domain s) W) 4 (XY.freeState d).toMeasure
      ≤ s.val^3 * D) :
    let V := fun σ => (s.val^3)⁻¹ * W σ
    (∫ σ, (Forecast.prediction d s V σ)^2 ∂(XY.freeState d).toMeasure) ≤ D^2 ∧
      (∫ σ, (Forecast.prediction d s V σ)^4 ∂(XY.freeState d).toMeasure) ≤ D^4 := by
  apply forecast_bound d s hw
  rw [← StatisticalMechanics.Cylinder.Blocks.fourth _
    (Contact.project_continuous d (Forecast.domain s) hw)]
  exact pow_le_pow_left₀ lpNorm_nonneg h 4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
