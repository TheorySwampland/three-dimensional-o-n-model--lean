module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Approx

/-! The common labels also control the error in the original full event law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open MeasureTheory
open scoped Classical

variable {Ω K : Type*} [m : MeasurableSpace Ω] [Fintype K]
  {m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m} [IsFiniteMeasure μ]

theorem label_family_of_le (h : m₁ ⊔ m₂ ≤ m) {f : K → Ω → ℝ}
    (hm : ∀ k, Measurable[m₁ ⊔ m₂] (f k)) (hf : ∀ k, Integrable (f k) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Label m₁) (b : Label m₂) (g : K → Fin a.size × Fin b.size → ℝ),
      (∑ k, ∫ x, |f k x - g k (a.read x,b.read x)| ∂μ) < ε := by
  have htrim (k : K) : Integrable (f k) (μ.trim h) :=
    Integrable.trim (m0 := m) (μ' := μ) h (hf k) (hm k).stronglyMeasurable
  obtain ⟨a,b,g,hg⟩ := label_family (m₁ := m₁) (m₂ := m₂) (μ := μ.trim h) (f := f)
    hm htrim hε
  refine ⟨a,b,g,?_⟩
  have hs (k : K) : Measurable[m₁ ⊔ m₂] (fun x => |f k x - g k (a.read x,b.read x)|) :=
    continuous_abs.measurable.comp ((hm k).sub (a.measurable_eval b (g k)))
  have he (k : K) : (∫ x, |f k x - g k (a.read x,b.read x)| ∂μ) =
      ∫ x, |f k x - g k (a.read x,b.read x)| ∂μ.trim h :=
    integral_trim h (hs k).stronglyMeasurable
  simpa only [he] using hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
