module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Project

/-! Read each letter of the second record as an integral of the
joint density, conditionally on the entire first observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Ω × Ω → ℝ}

theorem swapped (h : Joint μ mA mB K) : Joint μ mB mA (K ∘ Prod.swap) where
  measurable := h.measurable.comp measurable_swap
  integrable := h.integrable.swap
  nonneg _ := h.nonneg _
  test F hf hv := by
    refine (h.test (F ∘ Prod.swap) (hf.comp measurable_swap) (fun _ => hv _)).trans ?_
    exact (integral_prod_swap (μ := μ) (ν := μ) (fun q => K q * F q.swap)).symm

omit [IsFiniteMeasure μ] in
theorem rectangle (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    {C D : Set Ω} (hc : MeasurableSet[mA] C) (hd : MeasurableSet[mB] D) :
    (∫ q in C ×ˢ D, K q ∂μ.prod μ) = μ.real (C ∩ D) := by
  have hdiag : (∫ x, flag (C ×ˢ D) (x,x) ∂μ) = μ.real (C ∩ D) :=
    integral_indicator_one ((ha _ hc).inter (hb _ hd))
  rw [← hdiag,h.test _ (measurable_flag (m := mA.prod mB) (hc.prod hd)) (flag_mem _),
    ← integral_indicator ((ha _ hc).prod (hb _ hd))]
  refine integral_congr_ae (.of_forall fun q => ?_)
  by_cases hq : q ∈ C ×ˢ D <;> simp [flag,hq]

theorem section_cond (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    {D : Set Ω} (hd : MeasurableSet[mB] D) :
    (fun x => ∫ y in D, K (x,y) ∂μ) =ᵐ[μ] μ[flag D | mA] := by
  have ht : Integrable (fun x => ∫ y in D, K (x,y) ∂μ) μ :=
    (integrable_strip h.integrable.swap D).integral_prod_right
  have hh : Measurable[mA.prod m] K :=
    h.measurable.mono (MeasurableSpace.prod_mono le_rfl hb) le_rfl
  have hm : StronglyMeasurable[mA] (fun x => ∫ y in D, K (x,y) ∂μ) :=
    @StronglyMeasurable.integral_prod_right' Ω Ω ℝ mA m (μ.restrict D) _ _ _ K hh.stronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq ha (integrable_flag μ (hb _ hd))
    (fun _ _ _ => ht.integrableOn) ?_ hm.aestronglyMeasurable
  intro C hc _
  rw [← setIntegral_prod K h.integrable.integrableOn,rectangle ha hb h hc hd,flag,
    integral_indicator_const (1:ℝ) (hb _ hd),smul_eq_mul,mul_one,
    measureReal_restrict_apply (hb _ hd),Set.inter_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
