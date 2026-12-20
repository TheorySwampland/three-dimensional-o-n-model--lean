module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WardTilt
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PlaneTurn
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The same infinitesimal rotation sends the z coordinate to v and
the v coordinate to minus z. Both tests use the same tilted law and
the same score, with no sign assumption on either coefficient list. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open Critical.Charge (axisSum continuous_axisSum)

variable {N : ℕ+} {T : Type} [Fintype T]

theorem two_ward (μ : ProbabilityMeasure (T → Spin N)) {v z : Fin N} (hzv : z ≠ v)
    (hinv : ∀ t (F : (T → Spin N) → ℝ),
      (∫ η, F (planeTurn z v t η) ∂μ.toMeasure) = ∫ η, F η ∂μ.toMeasure)
    (h b : T → ℝ) (s : ℝ) :
    let ρ := μ.toMeasure.tilted (fun η => axisSum v h η + s * axisSum z b η)
    (∫ η, axisSum v h η ∂ρ) = variance (axisSum z h) ρ -
      s * covariance (axisSum z h) (axisSum v b) ρ ∧
    (-(∫ η, axisSum z b η ∂ρ)) = covariance (axisSum v b) (axisSum z h) ρ -
      s * variance (axisSum v b) ρ := by
  let E (η : T → Spin N) := axisSum v h η + s * axisSum z b η
  let D := axisSum z h - s • axisSum v b
  have hE : Continuous E := (continuous_axisSum v h).add ((continuous_axisSum z b).const_mul s)
  have hD : Continuous D := (continuous_axisSum z h).sub ((continuous_axisSum v b).const_smul s)
  have hdE (t : ℝ) (η : T → Spin N) :
      HasDerivAt (fun r => E (planeTurn z v r η)) (-D (planeTurn z v t η)) t := by
    refine ((hasDerivAt_axisSum_second hzv h t η).add
      ((hasDerivAt_axisSum_first hzv b t η).const_mul s)).congr_deriv ?_
    unfold D
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_sub, sub_eq_add_neg, add_comm]
  have h₁ := integral_tilted_ward μ (continuous_planeTurn z v T) (planeTurn_zero z v) hinv
    (continuous_axisSum z h) (continuous_axisSum v h) hE hD
    (hasDerivAt_axisSum_first hzv h) hdE
  have h₂ := integral_tilted_ward μ (continuous_planeTurn z v T) (planeTurn_zero z v) hinv
    (continuous_axisSum v b) (continuous_axisSum z b).neg hE hD
    (hasDerivAt_axisSum_second hzv b) hdE
  have : IsProbabilityMeasure (μ.toMeasure.tilted E) :=
    isProbabilityMeasure_tilted (hE.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hz : MemLp (axisSum z h) 2 (μ.toMeasure.tilted E) :=
    (continuous_axisSum z h).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hv : MemLp (axisSum v b) 2 (μ.toMeasure.tilted E) :=
    (continuous_axisSum v b).memLp_of_hasCompactSupport (.of_compactSpace _)
  unfold D at h₁ h₂
  rw [covariance_sub_right hz hz (hv.const_smul s), covariance_smul_right,
    covariance_self hz.aemeasurable] at h₁
  rw [covariance_sub_right hv hz (hv.const_smul s), covariance_smul_right,
    covariance_self hv.aemeasurable] at h₂
  simp only [Pi.neg_apply, integral_neg] at h₂
  exact ⟨h₁, h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
