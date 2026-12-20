module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.IntegralOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Recover pointwise order at a weak limit by testing every measurable
set. The comparison can start at a different index at each point.
Only the limit of the comparison functions has to be integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {v l : ℕ → X → ℝ} {u f : X → ℝ} {C : ℝ}

theorem tendsto_setIntegral_of_weak_limit
    (hw : ∀ g : X → ℝ, MemLp g 2 μ →
      Tendsto (fun n => ∫ x, v n x * g x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ)))
    {s : Set X} (hs : MeasurableSet s) :
    Tendsto (fun n => ∫ x in s, v n x ∂μ) atTop (𝓝 (∫ x in s, u x ∂μ)) := by
  have hi : MemLp (s.indicator fun _ => (1 : ℝ)) 2 μ :=
    (memLp_const _).indicator hs.nullMeasurableSet
  simpa only [← Set.indicator_mul_right,mul_one,integral_indicator hs] using hw _ hi

theorem ae_le_of_weak_limit (hm : ∀ n, AEStronglyMeasurable (v n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ C) (hu : MemLp u 2 μ)
    (hw : ∀ g : X → ℝ, MemLp g 2 μ →
      Tendsto (fun n => ∫ x, v n x * g x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ)))
    (hf : Integrable f μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => l n x) atTop (𝓝 (f x)))
    (hle : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, l n x ≤ v n x) : f ≤ᵐ[μ] u := by
  refine ae_le_of_forall_setIntegral_le hf (hu.integrable (by norm_num)) fun s hs _ => ?_
  exact integral_le_of_eventually_le_tendsto (u := v) (l := l)
    (fun n => (Integrable.of_bound (hm n) C (hb n)).integrableOn) (integrable_const C)
    hf.integrableOn (Eventually.of_forall fun n => ae_restrict_of_ae (hb n))
    (tendsto_setIntegral_of_weak_limit hw hs) (ae_restrict_of_ae hl) (ae_restrict_of_ae hle)

theorem ae_ge_of_weak_limit (hm : ∀ n, AEStronglyMeasurable (v n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ C) (hu : MemLp u 2 μ)
    (hw : ∀ g : X → ℝ, MemLp g 2 μ →
      Tendsto (fun n => ∫ x, v n x * g x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ)))
    (hf : Integrable f μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => l n x) atTop (𝓝 (f x)))
    (hle : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, v n x ≤ l n x) : u ≤ᵐ[μ] f := by
  refine ae_le_of_forall_setIntegral_le (hu.integrable (by norm_num)) hf fun s hs _ => ?_
  exact le_integral_of_eventually_le_tendsto (u := v) (l := l)
    (fun n => (Integrable.of_bound (hm n) C (hb n)).integrableOn) (integrable_const C)
    hf.integrableOn (Eventually.of_forall fun n => ae_restrict_of_ae (hb n))
    (tendsto_setIntegral_of_weak_limit hw hs) (ae_restrict_of_ae hl) (ae_restrict_of_ae hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
