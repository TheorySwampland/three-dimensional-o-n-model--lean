module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Cauchy
import Mathlib.Tactic

/-! A second moment for the density gives a variational bound at
logarithmic cost. We apply Cauchy to the exponential of the half test,
then use the affine lower bound on the exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ρ F U : X → ℝ} {B D : ℝ}

theorem Tilt.half (ht : Tilt μ ρ B) (hm : Measurable F) (hf : Moment μ F D) :
    Moment (μ.withDensity (fun x => ENNReal.ofReal (ρ x)))
      (fun x => F x / 2) ((B + D) / 2) := by
  have he (x : X) : Real.exp (F x / 2) ^ 2 = Real.exp (F x) := by
    rw [Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
  have hi : Integrable (fun x => Real.exp (F x / 2) ^ 2) μ := by
    simp only [he]
    exact hf.integrable
  obtain ⟨hi',h⟩ := ht.square (f := fun x => Real.exp (F x / 2))
    (hm.div_const _).exp hi
  refine Moment.of_integral hi' ?_
  simp only [he, Real.abs_exp] at h
  rw [Real.exp_half, Real.exp_add, Real.sqrt_mul (Real.exp_pos _).le]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf.integral_le)
    (Real.sqrt_nonneg _))

theorem expectation [IsProbabilityMeasure μ] (h : Moment μ F B)
    (hi : Integrable U μ) (hle : U ≤ᵐ[μ] F) : (∫ x, U x ∂μ) ≤ B := by
  have h1 := Real.exp_pos B
  have h2 := h.integrable.div_const (Real.exp B)
  have h3 : Integrable (fun x => U x - B + 1) μ := (hi.sub' (integrable_const B)).add (integrable_const 1)
  have h4 := integral_mono_ae h3 h2 (hle.mono fun x hx => by
    change U x - B + 1 ≤ Real.exp (F x) / Real.exp B
    rw [← Real.exp_sub]
    exact (add_le_add_left (sub_le_sub_right hx _) _).trans (Real.add_one_le_exp _))
  rw [integral_add (hi.sub' (integrable_const B)) (integrable_const _),
    integral_sub hi (integrable_const _), integral_div] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  linarith only [h4, (div_le_one h1).mpr h.integral_le]

theorem Tilt.variation (ht : Tilt μ ρ B) (hm : Measurable F) (hf : Moment μ F D)
    (hi : Integrable U (μ.withDensity fun x => ENNReal.ofReal (ρ x)))
    (hle : U ≤ᵐ[μ.withDensity fun x => ENNReal.ofReal (ρ x)] F) :
    (∫ x, U x ∂μ.withDensity fun x => ENNReal.ofReal (ρ x)) ≤ B + D := by
  have := ht.probability
  have h := expectation (ht.half hm hf) (hi.div_const 2)
    (hle.mono fun x hx => div_le_div_of_nonneg_right hx zero_le_two)
  rw [integral_div] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
