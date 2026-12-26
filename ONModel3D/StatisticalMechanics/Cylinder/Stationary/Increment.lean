module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Correlation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean squared displacement of a scalar observable is at most linear in the separation time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem integral_fst (β : ℝ) (hm : 0 < m) {f : Layer N L → ℝ} (hf : Measurable f) :
    (∫ z, f z.1 ∂pair N L β m) = ∫ x, f x ∂law N L β := by
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, map_fst N L β hm]

theorem integral_snd (β : ℝ) (hm : 0 < m) {f : Layer N L → ℝ} (hf : Measurable f) :
    (∫ z, f z.2 ∂pair N L β m) = ∫ x, f x ∂law N L β := by
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, map_snd N L β hm]

theorem increment (β : ℝ) (hm : 0 < m) (f : C(Layer N L, ℝ)) :
    (∫ z, (f z.1 - f z.2)^2 ∂pair N L β m) = 2 * (moment β f 0 - moment β f m) := by
  have := pair_probability N L β hm
  have hf : Continuous (fun x => f x ^ 2) := f.continuous.pow 2
  have h₀ : Integrable (fun z => f z.1 ^ 2) (pair N L β m) :=
    Charge.integrable_of_continuous _ (hf.comp continuous_fst)
  have h₁ : Integrable (fun z => f z.2 ^ 2) (pair N L β m) :=
    Charge.integrable_of_continuous _ (hf.comp continuous_snd)
  have h₂ : Integrable (fun z => f z.1 * f z.2) (pair N L β m) :=
    Charge.integrable_of_continuous _ ((f.continuous.comp continuous_fst).mul
      (f.continuous.comp continuous_snd))
  have he (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2*(x*y) := by ring
  simp only [he]
  rw [integral_sub (h₀.fun_add h₁) (h₂.const_mul _), integral_add h₀ h₁, integral_const_mul,
    integral_fst β hm hf.measurable, integral_snd β hm hf.measurable, moment_zero,
    moment_pair β hm]
  ring

theorem increment_le (hβ : 0 ≤ β) (hm : 0 < m) (f : C(Layer N L, ℝ)) :
    (∫ z, (f z.1 - f z.2)^2 ∂pair N L β m) ≤
      (m:ℝ) * ∫ z, (f z.1 - f z.2)^2 ∂pair N L β 1 := by
  rw [increment β hm, increment β Nat.one_pos]
  linarith only [moment_step hβ f m]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
