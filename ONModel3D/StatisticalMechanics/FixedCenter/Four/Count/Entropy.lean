module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Projection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A nonnegative test bounded by an exponential test is integrable under the entropy hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open MeasureTheory Filter
open Five.Change (Moment)

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure ν]
  {D C L R : ℝ} {g f : Ω → ℝ}

theorem entropy_bound (hD : Shift.Entropy ν μ D) (hM : Moment μ g C) (hL : 0 < L)
    (hi : Integrable f ν) (h : ∀ᵐ x ∂ν, f x ≤ 2 / L * (g x + R)) :
    (∫ x, f x ∂ν) ≤ 2 / L * (C + D + R) := by
  have h₁ := (hi.const_mul (L/2)).sub' (integrable_const (C + R))
  have h₂ := hD (Word.normalize_moment hM) h₁ (by
    filter_upwards [h] with x hx
    rw [div_mul_eq_mul_div, le_div_iff₀ hL] at hx
    linarith only [hx])
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h₂
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith only [h₂]

theorem entropy (hD : Shift.Entropy ν μ D) (hM : Moment μ g C) (hL : 0 < L)
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (h : ∀ᵐ x ∂ν, f x ≤ 2 / L * (g x + R)) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ 2 / L * (C + D + R) := by
  let A (n : ℝ) := {x | f x ≤ n}
  have ha : AECover ν atTop A :=
    ⟨ae_of_all _ fun x => eventually_ge_atTop (f x),
      fun n => measurableSet_le hm measurable_const⟩
  have hi (n) : IntegrableOn f (A n) ν := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) hm.aestronglyMeasurable n ?_
    filter_upwards [ae_restrict_mem (ha.measurableSet n)] with x hx
    rw [Real.norm_of_nonneg (hn _)]
    exact hx
  have hf : Integrable f ν := by
    refine ha.integrable_of_integral_bounded_of_nonneg_ae (2 / L * (C + D + R))
      hi (ae_of_all _ hn) (Eventually.of_forall fun n => ?_)
    rw [← integral_indicator (ha.measurableSet n)]
    refine entropy_bound hD hM hL ((integrable_indicator_iff (ha.measurableSet n)).mpr (hi n)) ?_
    filter_upwards [h] with x hx
    refine le_trans ?_ hx
    rw [Set.indicator_apply]
    split <;> [exact le_rfl; exact hn _]
  exact ⟨hf, entropy_bound hD hM hL hf h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
