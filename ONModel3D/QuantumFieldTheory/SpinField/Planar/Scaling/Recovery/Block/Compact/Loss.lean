module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Finite

/-! # Absolute error after restricting the two observable fields -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [IsProbabilityMeasure μ]

theorem Row.ae {f g : Ω → ℝ} (ha : mA ≤ m)
    (hu : Row μ mA f g) (hf : Integrable f μ) :
    g =ᵐ[μ] μ[f | mA] :=
  ae_eq_condExp_of_forall_setIntegral_eq ha hf
    (fun _ _ _ => hu.integrable.integrableOn) (fun _ hs _ => hu.on_set _ hs)
    hu.measurable.aestronglyMeasurable

theorem Joint.loss (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hd : Represents μ mA mB D) (hi : Integrable D (μ.prod μ))
    {F G : Ω × Ω → ℝ} (hf : Integrable F (μ.prod μ))
    (hg : Row (μ.prod μ) (mA.prod mB) F G) :
    (∫ q, |K q - G q| ∂μ.prod μ) ≤ ∫ q, |D q - F q| ∂μ.prod μ := by
  have hK := h.project ha hb hi hd
  have hG := hg.ae (MeasurableSpace.prod_mono ha hb) hf
  refine Eq.trans_le (integral_congr_ae ?_)
    (integral_abs_condExp_le (μ := μ.prod μ) (m := mA.prod mB) (D-F))
  filter_upwards [hK,hG,condExp_sub hi hf (mA.prod mB)] with q hk he hq
  rw [hk,he,hq,Pi.sub_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
