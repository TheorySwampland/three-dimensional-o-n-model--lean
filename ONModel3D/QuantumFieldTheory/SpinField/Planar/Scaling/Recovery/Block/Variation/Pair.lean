module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.One

/-! The two orders of taking finite averages produce the same table of
joint probabilities divided by marginal masses. The sum of the two
one-sided errors controls the simultaneous replacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Ω × Ω → ℝ}
    {I J : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J] {u : Ω → I} {v : Ω → J}

theorem table_eq (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hv : Measurable[mB] v) :
    table μ u v = project μ u (project μ v (K ∘ Prod.swap) ∘ Prod.swap) := by
  funext q
  have hc := measurable_cell (m := mA) hu (u q.1)
  have hd := measurable_cell (m := mB) hv (v q.2)
  simp only [table,project,average,Function.comp_apply,Prod.swap]
  rw [integral_div,div_div,mul_comm,
    ← setIntegral_prod K h.integrable.integrableOn,rectangle ha hb h hc hd]

omit [IsFiniteMeasure μ] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem table_swap (μ : Measure Ω) (u : Ω → I) (v : Ω → J) :
    table μ v u ∘ Prod.swap = table μ u v := by
  funext q
  simp only [table,Function.comp_apply,Prod.swap]
  rw [Set.inter_comm,mul_comm]

theorem commute (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hv : Measurable[mB] v) :
    (project μ v (project μ u K ∘ Prod.swap)) ∘ Prod.swap =
      project μ u (project μ v (K ∘ Prod.swap) ∘ Prod.swap) := by
  rw [← table_eq ha hb h hu hv,← table_swap μ u v,table_eq hb ha (swapped h) hv hu]
  rfl

variable [Fintype I] [Fintype J]

theorem both (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hv : Measurable[mB] v) :
    (∫ q, |K q - table μ u v q| ∂μ.prod μ) ≤
      (∫ q, |K q - project μ u K q| ∂μ.prod μ) +
      ∫ q, |(K ∘ Prod.swap) q - project μ v (K ∘ Prod.swap) q| ∂μ.prod μ := by
  have hm := hu.mono ha le_rfl
  have hn := hv.mono hb le_rfl
  have hr := (integrable_project hn h.integrable.swap).swap
  rw [table_eq ha hb h hu hv]
  refine (error_triangle h.integrable (integrable_project hm h.integrable)
    (integrable_project hm hr)).trans (add_le_add le_rfl ?_)
  refine (project_contract hm h.integrable hr).trans ?_
  exact (integral_prod_swap (μ := μ) (ν := μ)
    (fun q => |(K ∘ Prod.swap) q - project μ v (K ∘ Prod.swap) q|)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
