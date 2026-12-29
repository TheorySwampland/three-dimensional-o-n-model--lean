module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Integrating a weighted coordinate against its conditional law
preserves joint measurability and the pointwise unit bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

theorem kernel_left_measurable (μ : Kernel C A) [IsSFiniteKernel μ] (r : C → A → ℝ)
    (hr : Measurable (fun z : C × A => r z.1 z.2)) {f : C × A × B → ℂ} (hf : Measurable f) :
    Measurable (fun z : C × A × B =>
      (r z.1 z.2.1 : ℂ) * ∫ a, (r z.1 a : ℂ) * f (z.1, a, z.2.2) ∂μ z.1) := by
  let F (z : (C × B) × A) := (r z.1.1 z.2 : ℂ) * f (z.1.1, z.2, z.1.2)
  have hF : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp
      (hr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have havg : Measurable (fun z : C × B => ∫ a, F (z, a) ∂μ z.1) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := μ.prodMkRight B)).measurable
  exact (Complex.continuous_ofReal.measurable.comp
    (hr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
    (havg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace B] in
theorem kernel_left_le (μ : Kernel C A) [IsMarkovKernel μ] (r : C → A → ℝ)
    (hr : ∀ c a, ‖(r c a : ℂ)‖ ≤ 1) {f : C × A × B → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (z : C × A × B) :
    ‖(r z.1 z.2.1 : ℂ) * ∫ a, (r z.1 a : ℂ) * f (z.1, a, z.2.2) ∂μ z.1‖ ≤ 1 := by
  have hbound (a : A) : ‖(r z.1 a : ℂ) * f (z.1, a, z.2.2)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hr _ _)).trans (hf _)
  have hI : ‖∫ a, (r z.1 a : ℂ) * f (z.1, a, z.2.2) ∂μ z.1‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ z.1) (Filter.Eventually.of_forall hbound))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hr _ _)).trans hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
