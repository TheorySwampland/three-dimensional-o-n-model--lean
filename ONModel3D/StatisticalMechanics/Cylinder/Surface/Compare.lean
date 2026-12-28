module

public import ONModel3D.StatisticalMechanics.Cylinder.Surface.Outside

/-! The local field costs one exponential factor in the numerator and one in the normalizing integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw)
open Real (exp)
open scoped Classical

variable {N : ℕ+} {β h κ : ℝ} {π : ProbabilityMeasure (SpinConfiguration N)}
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {R : ℕ} {Λ : Finset Site}

theorem compare (β : ℝ) (hh : 0 ≤ h) (p : Site →+ T) (Λ : Finset Site)
    {F : PeriodicConfig N T → ℝ} (hc : Continuous F) (hn : ∀ σ, 0 ≤ F σ) :
    (∫ σ, F σ ∂Ghost.law N β p h) ≤
      exp (2 * (h * Λ.card)) * ∫ σ, F σ ∂(outside N β p Λ h).toMeasure := by
  let μ := (torusLaw N β p).toMeasure
  let X (σ : PeriodicConfig N T) := exp (h * total 0 σ)
  let Y (σ : PeriodicConfig N T) := exp (source p Λ h σ)
  let K := exp (h * Λ.card)
  have hK : 0 < K := Real.exp_pos _
  have hX : Continuous X := ((Activation.continuous_total 0 T).const_mul h).rexp
  have hY : Continuous Y := (continuous_source N p Λ h).rexp
  have iY : Integrable Y μ := hY.integrable_of_hasCompactSupport (.of_compactSpace _)
  have iX : Integrable X μ := hX.integrable_of_hasCompactSupport (.of_compactSpace _)
  have iFX : Integrable (fun σ => F σ * X σ) μ :=
    (hc.mul hX).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iFY : Integrable (fun σ => F σ * Y σ) μ :=
    (hc.mul hY).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpx : 0 < ∫ σ, X σ ∂μ := Activation.fieldFactor_pos β p 0 h
  have hpy : 0 < ∫ σ, Y σ ∂μ := integral_exp_pos (f := source p Λ h) iY
  have hfy : 0 ≤ ∫ σ, F σ * Y σ ∂μ :=
    integral_nonneg fun σ => mul_nonneg (hn σ) (Real.exp_pos _).le

  have h₁ : (∫ σ, F σ * X σ ∂μ) ≤ K * ∫ σ, F σ * Y σ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono iFX (iFY.const_mul K) fun σ => ?_
    rw [mul_left_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (hn σ)
    unfold X K Y
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add]
    exact (abs_le.mp (source_error hh p Λ σ)).2
  have h₂ : (∫ σ, Y σ ∂μ) ≤ K * ∫ σ, X σ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono iY (iX.const_mul K) fun σ => ?_
    unfold X K Y
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [(abs_le.mp (source_error hh p Λ σ)).1]
  rw [Ghost.law, Activation.integral_fieldLaw, integral_outside, two_mul, Real.exp_add,
    ← mul_div_assoc]
  change (∫ σ, F σ * X σ ∂μ) / (∫ σ, X σ ∂μ) ≤
    (K * K * ∫ σ, F σ * Y σ ∂μ) / (∫ σ, Y σ ∂μ)
  rw [div_le_div_iff₀ hpx hpy]
  refine (mul_le_mul h₁ h₂ hpy.le (mul_nonneg hK.le hfy)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface
end
