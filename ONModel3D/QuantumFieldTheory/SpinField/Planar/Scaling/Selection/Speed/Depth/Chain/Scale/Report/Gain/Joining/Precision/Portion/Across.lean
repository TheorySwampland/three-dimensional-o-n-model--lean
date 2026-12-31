module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Report

/-! Predict inward and outward at their respective boundaries.
The discrepancy depends only on the two boundaries and the report
between them, so it may be retained in both predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {X : Ω → U} {Z : Ω → V} {H T M : Ω → ℝ}
    {f : U → ℝ} {g : V → ℝ}

theorem pair (hf : Forecast μ m X T f) (hg : Forecast μ n Z H g)
    (hx : Measurable[n] X) (hh : Measurable[m] H)
    (ht : Integrable T μ) (hH : Integrable H μ) (hi : Integrable (H*T) μ)
    (hu : UnitTest M) (hm : Measurable[m] M) (hn : Measurable[n] M) :
    Integrable (M*((f ∘ X)*(g ∘ Z))) μ ∧
    value μ (M*((f ∘ X)*(g ∘ Z))) = value μ (H*M*T) := by
  have h₁ : Integrable (H*M*T) μ := by
    rw [mul_comm H M,mul_assoc]
    exact hu.integrable_mul hi
  obtain ⟨hi₁,he₁⟩ := hf.pair ht (hh.mul hm) h₁
  rw [mul_assoc,mul_comm H] at hi₁
  obtain ⟨hi₂,he₂⟩ := hg.pair hH (hn.mul (hf.measurable.comp hx)) hi₁
  rw [mul_assoc,mul_comm H] at he₁
  rw [← mul_assoc]
  exact ⟨hi₂,he₂.trans he₁⟩

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Y : Ω → ι} {κ : ℝ}

omit m₀ in
private theorem visible_aux {B : Ω → U × V} (hy : Measurable[m] Y) (hb : Measurable[m] B)
    (E : ι → U × V → ℝ) (he : ∀ i, Measurable (E i)) :
    Measurable[m] (fun ω => E (Y ω) (B ω)) := by
  have h : Measurable (Function.uncurry E) := measurable_from_prod_countable_right he
  exact h.comp (hy.prodMk hb)

omit [IsFiniteMeasure μ] in
private theorem visible {B : Ω → U × V} (hy : Measurable[m] Y) (hb : Measurable[m] B) :
    Measurable[m] (loss μ Y B) :=
  visible_aux hy hb (fun i => fraction (part μ Y B i) (separate (part μ Y B i)))
    (fun i => (fraction_test (part μ Y B i) (separate (part μ Y B i))).measurable)

theorem across (h₁ : Barrier μ m X T) (h₂ : Barrier μ n Z H)
    (hm : m ≤ m₀) (hn : n ≤ m₀) (hx : Measurable[n] X) (hh : Measurable[m] H)
    (hy : Measurable[m] Y) (hy' : Measurable[n] Y)
    (hb : Measurable[m] (fun ω => (X ω,Z ω))) (hb' : Measurable[n] (fun ω => (X ω,Z ω)))
    (ht₀ : 0 ≤ᵐ[μ] T) (hh₀ : 0 ≤ᵐ[μ] H)
    (ht : Integrable T μ) (hH : Integrable H μ) (hi : Integrable (H*T) μ)
    (hk : 0 < κ) (hl : ∀ i, κ ≤ (part μ Y (fun ω => (X ω,Z ω)) i).real Set.univ) :
    value μ (H*T) ≤ κ⁻¹ * value μ T * value μ H +
      value μ (H*loss μ Y (fun ω => (X ω,Z ω))*T) := by
  obtain ⟨f,hf⟩ := h₁.forecast hm ht₀
  obtain ⟨g,hg⟩ := h₂.forecast hn hh₀
  have ho : UnitTest (1 : Ω → ℝ) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  have he := pair hf hg hx hh ht hH hi ho measurable_const measurable_const
  rw [one_mul,mul_one] at he
  have hy₀ := hy.mono hm le_rfl
  have hb₀ := hb.mono hm le_rfl
  have hr := pair hf hg hx hh ht hH hi (loss_test (μ := μ) hy₀ hb₀)
    (visible hy hb) (visible hy' hb')
  have h₃ : value μ ((f ∘ X) * (g ∘ Z)) ≤
      κ⁻¹ * value μ (f ∘ X) * value μ (g ∘ Z) +
      value μ (loss μ Y (fun ω => (X ω,Z ω)) * ((f ∘ X) * (g ∘ Z))) :=
    report (μ := μ) hb₀ hf.measurable hg.measurable hf.nonneg hg.nonneg hf.mean.1 hg.mean.1
      he.1 hy₀ hk hl
  exact he.2.symm.trans_le (h₃.trans_eq (congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (congrArg (κ⁻¹ * ·) hf.mean.2) hg.mean.2) hr.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
