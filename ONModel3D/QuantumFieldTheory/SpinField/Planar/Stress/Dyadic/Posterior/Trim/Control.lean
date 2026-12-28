module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Law

/-! Averaged comparison using the posterior one-dimensional laws.
The clipping radius is common to both reports and may depend on the
mesh parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter

variable {U E : Type} [MeasurableSpace U] [MeasurableSpace E]
    {μ : Measure U} {ρ : Measure E} {X Y : U → ℝ} {R Q : U → Measure ℝ}
    {A B r : ℝ}

def clipMean (R : U → Measure ℝ) (r : ℝ) (x : U) : ℝ :=
  ∫ z, Trim.clip r z ∂R x

/-- The input law, the posterior mean and its score distribution. -/
structure ClipControl (μ : Measure U) (X : U → ℝ) (R : U → Measure ℝ) (A : ℝ) : Prop where
  measurable : Measurable X
  law : Measurable R
  probability : ∀ x, IsProbabilityMeasure (R x)
  error : ∀ r : ℝ, 0 < r →
    Integrable (fun x => |X x - clipMean R r x|) μ ∧
      (∫ x, |X x - clipMean R r x| ∂μ) ≤ A / r

namespace ClipControl

theorem clipped (h : ClipControl μ X R A) (hr : 0 ≤ r) :
    Gap.Report.Test (clipMean R r) r := by
  let κ : Kernel U ℝ := ⟨R, h.law⟩
  have hκ : IsMarkovKernel κ := ⟨h.probability⟩
  have hp := (clip_test hr).1.stronglyMeasurable.integral_kernel (κ := κ)
  have hf (x) : IsProbabilityMeasure (R x) := h.probability x
  exact ⟨hp.measurable, fun x => (clip_test hr).mean (R x)⟩

theorem integrable [IsFiniteMeasure μ] (h : ClipControl μ X R A) : Integrable X μ := by
  have hc := h.clipped zero_le_one
  have hi := (h.error 1 one_pos).1.add (hc.integrable μ).abs
  refine hi.mono' h.measurable.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  simpa only [sub_zero, Pi.add_apply] using abs_sub_le (X x) (clipMean R 1 x) 0

theorem comap (h : ClipControl μ X R A) {f : E → U} (hf : MeasurePreserving f ρ μ) :
    ClipControl ρ (X ∘ f) (R ∘ f) A where
  measurable := h.measurable.comp hf.measurable
  law := h.law.comp hf.measurable
  probability x := h.probability (f x)
  error r hr := by
    obtain ⟨hi, he⟩ := h.error r hr
    refine ⟨hf.integrable_comp_of_integrable hi, ?_⟩
    have ht := integral_map hf.aemeasurable (f := fun x => |X x - clipMean R r x|)
      (by rw [hf.map_eq]; exact hi.1)
    rw [hf.map_eq] at ht
    exact ht.symm.trans_le he

theorem variation (hx : ClipControl μ X R A) (hy : ClipControl μ Y Q B) :
    Gap.Report.Test (fun x => tvDist (R x) (Q x)) 2 := by
  let κ : Kernel U ℝ := ⟨R, hx.law⟩
  let η : Kernel U ℝ := ⟨Q, hy.law⟩
  have hκ : IsMarkovKernel κ := ⟨hx.probability⟩
  have hη : IsMarkovKernel η := ⟨hy.probability⟩
  exact Gap.Report.variation_test κ η

theorem compare [IsFiniteMeasure μ] (hx : ClipControl μ X R A) (hy : ClipControl μ Y Q B)
    (hr : 0 < r) :
    (∫ x, |X x - Y x| ∂μ) ≤
      r * (∫ x, tvDist (R x) (Q x) ∂μ) + (A + B) / r := by
  obtain ⟨hi, ha⟩ := hx.error r hr
  obtain ⟨hj, hb⟩ := hy.error r hr
  have hv := ((hx.variation hy).integrable μ).const_mul r
  refine (integral_mono (hx.integrable.sub hy.integrable).abs (hv.add (hi.add hj)) ?_).trans ?_
  · intro x
    have hR := hx.probability x
    have hQ := hy.probability x
    have ht : |clipMean R r x - clipMean Q r x| ≤ r * tvDist (R x) (Q x) :=
      (clip_test hr.le).variation
    have hs := abs_sub_le (X x) (clipMean R r x) (Y x)
    have hs' := abs_sub_le (clipMean R r x) (clipMean Q r x) (Y x)
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [abs_sub_comm (Y x)]
    linarith only [ht, hs, hs']
  · rw [integral_add' hv (hi.add hj), integral_add' hi hj, integral_const_mul, add_div]
    exact add_le_add_right (add_le_add ha hb) _

end ClipControl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
