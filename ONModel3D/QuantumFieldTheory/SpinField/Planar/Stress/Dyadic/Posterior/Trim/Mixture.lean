module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Control
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Clipping under a disintegrated prior. Both the score and its
posterior law may change on null sets of a conditional measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

variable {U E : Type} [MeasurableSpace U] [MeasurableSpace E]
    {μ : Measure U} {ρ : Measure E} {X Y : U → ℝ} {R Q : U → Measure ℝ}
    {A : ℝ}

theorem ClipControl.congr (h : ClipControl μ X R A)
    (hy : Measurable Y) (hq : Measurable Q) (hp : ∀ x, IsProbabilityMeasure (Q x))
    (he : X =ᵐ[μ] Y) (hl : R =ᵐ[μ] Q) : ClipControl μ Y Q A := by
  refine ⟨hy, hq, hp, fun r hr => ?_⟩
  have hu : (fun x => |X x - clipMean R r x|) =ᵐ[μ]
      (fun x => |Y x - clipMean Q r x|) := by
    filter_upwards [he, hl] with x hx hk
    rw [hx, clipMean, clipMean, hk]
  obtain ⟨hi, ha⟩ := h.error r hr
  exact ⟨hi.congr hu, (integral_congr_ae hu.symm).trans_le ha⟩

theorem ClipControl.compose [IsProbabilityMeasure ρ]
    (κ : Kernel E U) [IsMarkovKernel κ] {F : E → ℝ} (hF : Integrable F ρ)
    (h : ∀ z, ClipControl (κ z) X R (F z)) :
    ClipControl (κ ∘ₘ ρ) X R (∫ z, F z ∂ρ) := by
  obtain ⟨z, hz⟩ := (show ∀ᵐ z ∂ρ, ClipControl (κ z) X R (F z) from .of_forall h).exists
  refine ⟨hz.measurable, hz.law, hz.probability, fun r hr => ?_⟩
  let D (x : U) := |X x - clipMean R r x|
  have hd : Measurable D := continuous_abs.measurable.comp
    (hz.measurable.sub (hz.clipped hr.le).1)
  have hn (x) : 0 ≤ D x := abs_nonneg _
  have hu (y : E) : Integrable D (κ y) := ((h y).error r hr).1
  have hv (y : E) : (∫ x, D x ∂κ y) ≤ F y / r := ((h y).error r hr).2
  have hi : Integrable (fun y => ∫ x, D x ∂κ y) ρ :=
    (hF.div_const _).mono_nonneg (hd.stronglyMeasurable.integral_kernel
      (κ := κ)).aestronglyMeasurable
      (.of_forall fun _ => integral_nonneg hn) (.of_forall hv)
  have hj : Integrable D (κ ∘ₘ ρ) := by
    refine (Measure.integrable_comp_iff hd.aestronglyMeasurable).mpr ⟨.of_forall hu, ?_⟩
    simpa only [Real.norm_of_nonneg (hn _)] using hi
  refine ⟨hj, ?_⟩
  change (∫ x, D x ∂(κ ∘ₘ ρ)) ≤ _
  rw [Measure.comp_eq_comp_const_apply] at hj ⊢
  rw [Kernel.integral_comp hj, Kernel.const_apply, ← integral_div]
  exact integral_mono hi (hF.div_const _) hv

theorem preserved_prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hκ : κ ∘ₘ ρ = ρ) :
    (κ ×ₖ Kernel.const E μ) ∘ₘ ρ = ρ.prod μ := by
  rw [Measure.comp_eq_comp_const_apply] at hκ ⊢
  rw [Kernel.prod_const_comp, Kernel.prod_apply, Kernel.const_apply, hκ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
