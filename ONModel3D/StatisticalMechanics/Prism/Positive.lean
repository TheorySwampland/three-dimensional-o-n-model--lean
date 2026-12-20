module

public import ONModel3D.StatisticalMechanics.Prism.Kernel
import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! Positivity of the interlayer quadratic form in center.md, lines 3 and
20–27, and prism/layer.md, lines 31–47. The series estimate is the one
used for reflection, applied to a single weighted integral. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory PhaseDiagram

variable {S : Finset Site} {N : ℕ+} {β : ℝ}

private theorem integral_kernel_eq_both (β : ℝ) (f : C(Pattern N S, ℝ)) :
    (∫ x, f x * (∫ y, kernel N S β x y * f y ∂reference N S) ∂reference N S) =
      DotKernel.both (ReflectionKernel.functional (reference N S) f
        (ContinuousMap.id (Pattern N S))) (DotKernel.exponential β (coordinate N S)) := by
  simp_rw [mul_comm (kernel N S β _ _) (f _)]
  rfl

theorem kernel_nonneg (hβ : 0 ≤ β) (f : C(Pattern N S, ℝ)) :
    0 ≤ ∫ x, f x * (∫ y, kernel N S β x y * f y ∂reference N S) ∂reference N S := by
  rw [integral_kernel_eq_both]
  exact ReflectionKernel.nonneg hβ _ _

theorem kernel_strict_pos (hβ : 0 < β) {f : C(Pattern N S, ℝ)} (hf : f ≠ 0) :
    0 < ∫ x, f x * (∫ y, kernel N S β x y * f y ∂reference N S) ∂reference N S := by
  refine (kernel_nonneg hβ.le f).lt_of_ne fun hz => hf ?_
  rw [integral_kernel_eq_both] at hz
  have hL := (DotKernel.annihilatesPowers_of_exp hβ hz.symm).eq_zero (coordinate_separates N S)
  have hsq : (∫ x, f x * f x ∂reference N S) = 0 := DFunLike.congr_fun hL f
  have : (reference N S).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥S => sphereLaw N)
  ext x
  change f x = 0
  by_contra hn
  have hc := f.continuous.mul f.continuous
  exact (integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => mul_self_nonneg _) (mul_ne_zero hn hn)).ne' hsq

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
