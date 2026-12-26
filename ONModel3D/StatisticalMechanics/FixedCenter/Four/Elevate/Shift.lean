module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Radial
import Mathlib.Tactic

/-! The ordinary radial measure of a complex coordinate has increasing
density. Pushing it outwards by translation costs nothing, and a
second translation of the small radii gives at most two preimages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

variable {δ ε : ℝ}

theorem radial_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂radial) = ∫⁻ r, ENNReal.ofReal (2 * Real.pi * r) * f r := by
  rw [Normal.radial, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  refine setLIntegral_eq_of_support_subset fun r hr => ?_
  by_contra h
  have hr' := le_of_not_gt (show ¬0 < r from h)
  have hw := ENNReal.ofReal_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi) hr')
  exact hr (by simp [hw])

theorem lintegral_shift (hδ : 0 ≤ δ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f (r + δ) ∂radial) ≤ ∫⁻ r, f r ∂radial := by
  have hh : Measurable fun r => f (r + δ) := hf.comp (measurable_id.add_const δ)
  rw [radial_integral hh, radial_integral hf]
  refine le_trans ?_ (lintegral_add_right_eq_self
    (μ := volume) (fun r => ENNReal.ofReal (2 * Real.pi * r) * f r) δ).le
  exact lintegral_mono fun r => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hδ) (by positivity))) _

theorem map_shift (hδ : 0 ≤ δ) : radial.map (fun r => r + δ) ≤ radial := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) (show Measurable fun r : ℝ => r + δ by fun_prop)]
  exact lintegral_shift hδ (measurable_one.indicator hA)

/-- Increase every radius by `δ` and those below `ε` by a further `ε`. -/
def leaf (δ ε r : ℝ) := r + δ + if r < ε then ε else 0

theorem measurable_leaf (δ ε : ℝ) : Measurable (leaf δ ε) :=
  (measurable_id.add_const δ).add
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem map_leaf (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : radial.map (leaf δ ε) ≤ (2 : ℝ≥0∞) • radial := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have h (s : ℝ) (hs : 0 ≤ s) : radial ((fun r => r + s) ⁻¹' A) ≤ radial A := by
    rw [← Measure.map_apply (show Measurable fun r : ℝ => r + s by fun_prop) hA]
    exact map_shift hs A
  have he : leaf δ ε ⁻¹' A ⊆ (fun r => r + δ) ⁻¹' A ∪ (fun r => r + (δ + ε)) ⁻¹' A := by
    intro r hr
    by_cases hr' : r < ε
    · exact Or.inr (by simpa only [Set.mem_preimage, leaf, ite_eq_left hr', add_assoc] using hr)
    exact Or.inl (by simpa only [Set.mem_preimage, leaf, ite_eq_right hr', add_zero] using hr)
  rw [Measure.map_apply (measurable_leaf δ ε) hA, smul_apply, smul_eq_mul, two_mul]
  exact (measure_mono he).trans ((measure_union_le _ _).trans
    (add_le_add (h δ hδ) (h _ (add_nonneg hδ hε))))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
