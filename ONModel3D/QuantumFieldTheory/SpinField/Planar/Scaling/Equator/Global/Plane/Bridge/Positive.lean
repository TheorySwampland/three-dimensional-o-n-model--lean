module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Positive.Gram
import MaximalCorrelation.Covariance
import Mathlib.Tactic.Ring

/-! Cauchy–Schwarz on each event observed at the time-zero plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open StatisticalMechanics StatisticalMechanics.Stiffness.Markov
open CenterPlane
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

private theorem mean (n : ℕ) (F : C(SpinConfiguration 2, ℝ))
    (hd : DependsOn (⇑F) (lower 0 0))
    {E : Set (SpinConfiguration 2)} (he : MeasurableSet[observed 2 (level 0 0)] E) :
    (∫ σ in E, F σ ∂(sample n).toMeasure) ^ 2 ≤
      (sample n).toMeasure.real E *
      (∫ σ in E, F (reindex (mirror 0 0) σ) * F σ ∂(sample n).toMeasure) := by
  let μ := (sample n).toMeasure
  let A := reflected 0 F
  let H := μ[⇑F | observed 2 (level 0 0)]
  let B := gram (sample n) 0 A A
  have hH : Integrable H (μ.restrict E) := integrable_condExp.integrableOn
  have hB : Integrable B (μ.restrict E) := integrable_condExp.integrableOn
  have h₁ : (∫ σ in E, H σ ∂μ) = ∫ σ in E, F σ ∂μ :=
    setIntegral_condExp (observed_le 2 _) (F.continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)) he
  have h₂ : (∫ σ in E, B σ ∂μ) = ∫ σ in E, F (reindex (mirror 0 0) σ) * F σ ∂μ := by
    refine (setIntegral_condExp (observed_le 2 (plane 0))
      ((A * reflected 0 A).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _) (μ := μ)) he).trans ?_
    dsimp only [A]
    rw [reflected_reflected]
    rfl
  apply sq_le_of_quadratic
  intro t
  have hu : 0 ≤ ∫ σ in E, B σ + 2 * t * H σ + t ^ 2 ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae ((quadratic n hd).mono fun _ h => h t))
  erw [integral_add (hB.add (hH.const_mul _)) (integrable_const _),
    integral_add hB (hH.const_mul _), integral_const_mul, setIntegral_const,
    smul_eq_mul, h₁, h₂] at hu
  refine hu.trans_eq ?_
  dsimp only [μ]
  ring

theorem positive (n : ℕ) {F : SpinConfiguration 2 → ℝ}
    (hc : Continuous F) (hd : DependsOn F (lower 0 0))
    {E : Set (SpinConfiguration 2)} (he : MeasurableSet[observed 2 (level 0 0)] E) :
    (∫ σ in E, F σ ∂(sample n).toMeasure) ≤
      Real.sqrt ((sample n).toMeasure.real E) *
      Real.sqrt (∫ σ in E, F (reindex (mirror 0 0) σ) * F σ ∂(sample n).toMeasure) := by
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact Real.le_sqrt_of_sq_le (mean n ⟨F,hc⟩ hd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
