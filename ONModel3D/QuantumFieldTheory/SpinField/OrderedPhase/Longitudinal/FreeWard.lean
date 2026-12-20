module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PlaneTurn
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WardTilt
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Rotation through a spare coordinate evaluates its second moment
under two signed fields. With only the first field present, rotation of
two other coordinates forces the second reading to have mean zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open Critical.Charge (axisSum continuous_axisSum)

variable {N : ℕ+} {T : Type} [Fintype T]

theorem axisSum_planeTurn_other {p q k : Fin N} (hkp : k ≠ p) (hkq : k ≠ q)
    (h : T → ℝ) (t : ℝ) (η : T → Spin N) :
    axisSum k h (planeTurn p q t η) = axisSum k h η := by
  simp only [axisSum,planeTurn_other hkp hkq]

variable (μ : ProbabilityMeasure (T → Spin N)) {i v z : Fin N}

theorem integral_free_axis_sq (hiv : i ≠ v) (hiz : i ≠ z) (hvz : v ≠ z)
    (hinv : ∀ t (F : (T → Spin N) → ℝ),
      (∫ η, F (planeTurn i v t η) ∂μ.toMeasure) = ∫ η, F η ∂μ.toMeasure)
    (h b : T → ℝ) (s : ℝ) :
    let ρ := μ.toMeasure.tilted (fun η => axisSum v h η + s * axisSum z b η)
    (∫ η, (axisSum i h η)^2 ∂ρ) = ∫ η, axisSum v h η ∂ρ := by
  let E (η : T → Spin N) := axisSum v h η + s * axisSum z b η
  have hc : Continuous E := (continuous_axisSum v h).add ((continuous_axisSum z b).const_mul s)
  have hd (t : ℝ) (η : T → Spin N) :
      HasDerivAt (fun r => E (planeTurn i v r η)) (-axisSum i h (planeTurn i v t η)) t := by
    simp only [E,axisSum_planeTurn_other hiz.symm hvz.symm]
    exact (hasDerivAt_axisSum_second hiv h t η).add_const _
  have h₀ := integral_tilted_score_zero μ (continuous_planeTurn i v T) (planeTurn_zero i v)
    hinv hc (continuous_axisSum i h) hd
  have hw := integral_tilted_ward μ (continuous_planeTurn i v T) (planeTurn_zero i v)
    hinv (continuous_axisSum i h) (continuous_axisSum v h) hc (continuous_axisSum i h)
    (hasDerivAt_axisSum_first hiv h) hd
  have : IsProbabilityMeasure (μ.toMeasure.tilted E) :=
    isProbabilityMeasure_tilted (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hi : MemLp (axisSum i h) 2 (μ.toMeasure.tilted E) :=
    (continuous_axisSum i h).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [covariance_eq_sub hi hi,h₀,mul_zero,sub_zero] at hw
  simpa only [sq,Pi.mul_apply] using hw.symm

theorem integral_free_axis_zero (hiv : i ≠ v) (hiz : i ≠ z) (hvz : v ≠ z)
    (hinv : ∀ t (F : (T → Spin N) → ℝ),
      (∫ η, F (planeTurn i z t η) ∂μ.toMeasure) = ∫ η, F η ∂μ.toMeasure)
    (h b : T → ℝ) :
    (∫ η, axisSum z b η ∂μ.toMeasure.tilted (axisSum v h)) = 0 := by
  refine (integral_tilted_ward μ (continuous_planeTurn i z T) (planeTurn_zero i z)
    hinv (continuous_axisSum i b) (continuous_axisSum z b) (continuous_axisSum v h)
    (D := 0) continuous_zero (hasDerivAt_axisSum_first hiz b) ?_).trans covariance_zero_right
  intro t η
  simp only [axisSum_planeTurn_other hiv.symm hvz,Pi.zero_apply,neg_zero]
  exact hasDerivAt_const t _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
