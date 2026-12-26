module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Boost
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Moving one unit of external charge along a strengthened edge.
Monotonicity bounds both terms of the derivative by their values before
the perturbation. Either orientation may be kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open MeasureTheory PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] (χ : E → XY.Charge V) {A B : E → ℝ}
variable [DecidableEq E]

theorem tangent (hA : ∀ i, 0 ≤ A i) (e : E) (p : XY.Charge V) {x : ℝ} (hx : 0 ≤ x) :
    XY.coefficient χ A p +
      (XY.coefficient χ A (p / χ e) + XY.coefficient χ A (p * χ e)) * (x / 2) ≤
        XY.coefficient χ (boost A e x) p := by
  rcases hx.eq_or_lt with he | he
  · rw [← he, boost_zero, zero_div, mul_zero, add_zero]
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope
    (fun t => XY.coefficient χ (boost A e t) p)
    (fun t => (XY.coefficient χ (boost A e t) (p / χ e) +
      XY.coefficient χ (boost A e t) (p * χ e)) / 2) he
    (fun t _ => (coefficient_deriv χ A e p t).continuousAt.continuousWithinAt)
    (fun t _ => coefficient_deriv χ A e p t)
  rw [sub_zero, boost_zero, eq_div_iff he.ne'] at ht'
  have h₁ := Large.Lift.coefficient_mono χ hA (le_boost A e ht.1.le) (p / χ e)
  have h₂ := Large.Lift.coefficient_mono χ hA (le_boost A e ht.1.le) (p * χ e)
  linarith only [ht', mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hx]

theorem step (hA : ∀ i, 0 ≤ A i) (e : E) (b : Bool) (p : XY.Charge V)
    {x : ℝ} (hx : 0 ≤ x) :
    XY.coefficient χ A p * (x / 2) ≤
      XY.coefficient χ (boost A e x) (p * (if b then χ e else (χ e)⁻¹)) := by
  let q := p * (if b then χ e else (χ e)⁻¹)
  refine le_trans ?_ (tangent χ hA e q hx)
  refine le_trans ?_ (le_add_of_nonneg_left (XY.coefficient_nonneg χ hA q))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  cases b
  · have he : q * χ e = p := by simp [q]
    rw [he]
    exact le_add_of_nonneg_left (XY.coefficient_nonneg χ hA _)
  · have he : q / χ e = p := by simp [q]
    rw [he]
    exact le_add_of_nonneg_right (XY.coefficient_nonneg χ hA _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
