module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Small
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The product of a weight with a moment of order q and a bounded quantity with
a small mean is small in the mean of every order below q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Retain (stretch)

theorem stretch_rpow (c s r : ℝ) : stretch c s ^ r = stretch (c * r) s := by
  rw [stretch, stretch, ← Real.exp_mul]
  exact congrArg _ (by ring)

/-- Hölder's inequality for a weight and a bounded small quantity. -/
theorem lintegral_product_le {A : Type*} [MeasurableSpace A] {μ : Measure A} {D m : A → ℝ}
    (hD : Measurable D) (hm : Measurable m) (hD0 : ∀ ω, 0 ≤ D ω) (hm0 : ∀ ω, 0 ≤ m ω)
    {B M ε p q : ℝ} (hB : ∀ ω, m ω ≤ B) (hB0 : 0 ≤ B) (hp : 1 ≤ p) (hq : p < q) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (h1 : ∫⁻ ω, ENNReal.ofReal (D ω ^ q) ∂μ ≤ ENNReal.ofReal M)
    (h2 : ∫⁻ ω, ENNReal.ofReal (m ω) ∂μ ≤ ENNReal.ofReal ε) :
    ∫⁻ ω, ENNReal.ofReal ((D ω * m ω) ^ p) ∂μ ≤ ENNReal.ofReal
      (M ^ (p / q) * (B ^ (p * q / (q - p) - 1) * ε) ^ (1 - p / q)) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := hp0.trans hq
  have hqp : 0 < q - p := sub_pos.mpr hq
  have hc : (q / p).HolderConjugate (q / (q - p)) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hp0).mpr hq, ?_⟩
    field_simp
    ring
  have hs : 1 ≤ p * q / (q - p) := by
    rw [le_div_iff₀ hqp]
    nlinarith only [mul_le_mul_of_nonneg_right hp hq0.le, hp0]
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (hD.pow_const p).ennreal_ofReal.aemeasurable (hm.pow_const p).ennreal_ofReal.aemeasurable
  have e1 (ω) : ENNReal.ofReal ((D ω * m ω) ^ p) =
      ((fun ω => ENNReal.ofReal (D ω ^ p)) * fun ω => ENNReal.ofReal (m ω ^ p)) ω := by
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hD0 ω) p),
      Real.mul_rpow (hD0 ω) (hm0 ω)]
  have e2 (ω) : ENNReal.ofReal (D ω ^ p) ^ (q / p) = ENNReal.ofReal (D ω ^ q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hD0 ω) p) (by positivity),
      ← Real.rpow_mul (hD0 ω), mul_div_cancel₀ q hp0.ne']
  have e3 (ω) : ENNReal.ofReal (m ω ^ p) ^ (q / (q - p)) ≤
      ENNReal.ofReal (B ^ (p * q / (q - p) - 1)) * ENNReal.ofReal (m ω) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hm0 ω) p) (by positivity),
      ← Real.rpow_mul (hm0 ω), ← mul_div_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e4 := Real.rpow_add_one' (hm0 ω) (y := p * q / (q - p) - 1)
      (by rw [sub_add_cancel]; linarith only [hs])
    rw [sub_add_cancel] at e4
    rw [e4]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hm0 ω) (hB ω) (sub_nonneg.mpr hs)) (hm0 ω)
  simp only [e1]
  refine h3.trans ?_
  have i1 : 1 / (q / p) = p / q := one_div_div q p
  have i2 : 1 / (q / (q - p)) = 1 - p / q := by
    rw [one_div_div, sub_div, div_self hq0.ne']
  have hr : 0 ≤ 1 - p / q := by
    rw [← i2]
    positivity
  rw [i1, i2, ENNReal.ofReal_mul (Real.rpow_nonneg hM _),
    ← ENNReal.ofReal_rpow_of_nonneg hM (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hB0 _) hε) hr]
  refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by positivity)) (ENNReal.rpow_le_rpow ?_ hr)
  · simp only [e2]
    exact h1
  · refine (lintegral_mono e3).trans ?_
    rw [lintegral_const_mul _ hm.ennreal_ofReal, ENNReal.ofReal_mul (Real.rpow_nonneg hB0 _)]
    exact mul_le_mul_of_nonneg_left h2 zero_le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
