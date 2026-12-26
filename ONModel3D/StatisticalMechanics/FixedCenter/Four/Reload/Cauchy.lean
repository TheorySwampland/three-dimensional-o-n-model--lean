module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Joint
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
import Mathlib.Tactic

/-! Changing by a normalized density with bounded second moment
transfers square-integrable errors to integrable errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ρ f : X → ℝ} {A B : ℝ}

theorem of_lintegral_le (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hA : 0 ≤ A)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal A) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ A := by
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hA, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]

theorem Tilt.square (ht : Tilt μ ρ B) (hm : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) :
    let ν := μ.withDensity fun x => ENNReal.ofReal (ρ x)
    Integrable f ν ∧ (∫ x, |f x| ∂ν) ≤
      Real.sqrt (Real.exp B) * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hr := (memLp_two_iff_integrable_sq ht.measurable.aestronglyMeasurable).mpr ht.sq_integrable
  have hf := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have h := Stiffness.Compact.integral_mul_le hr hf
  have he (x : X) : |ρ x * f x| = ρ x * |f x| := by rw [abs_mul, abs_of_nonneg (ht.nonneg x)]
  dsimp only
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' ht.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (ht.nonneg _), smul_eq_mul]
    exact hr.integrable_mul hf
  rw [integral_withDensity_eq_integral_toReal_smul ht.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ht.nonneg _), smul_eq_mul, ← he]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.sq_le) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
