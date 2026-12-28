module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Projection

/-! The explicit first-record average is a version of the conditional
density. Its three-halves moment is bounded by the original moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Joint Moment)

variable {Ω I : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {K F : Ω × Ω → ℝ} {C : ℝ}

omit m [Fintype I] [MeasurableSingletonClass I] in
theorem cell_constant (hf : Measurable[(MeasurableSpace.comap u inferInstance).prod mB] F)
    (x z y : Ω) (h : u x = u z) : F (x,y) = F (z,y) := by
  have hx : Measurable[MeasurableSpace.comap u inferInstance] (fun a => F (a,y)) :=
    hf.comp measurable_prodMk_right
  obtain ⟨T,_,ht⟩ := hx (measurableSet_singleton (F (z,y)))
  change x ∈ (fun a => F (a,y)) ⁻¹' {F (z,y)}
  rw [← ht,Set.mem_preimage,h,← Set.mem_preimage,ht]
  rfl

theorem project_joint (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) :
    Joint μ (MeasurableSpace.comap u inferInstance) mB (project μ u K) where
  measurable := measurable_project μ ha h.measurable
  integrable := integrable_project (hu.mono ha le_rfl) h.integrable
  nonneg q := div_nonneg (integral_nonneg fun _ => h.nonneg _) measureReal_nonneg
  test F hf hv := by
    have hm := hf.mono (MeasurableSpace.prod_mono hu.comap_le le_rfl) le_rfl
    have ht := hm.mono (MeasurableSpace.prod_mono ha hb) le_rfl
    have hr (q) : |F q| ≤ 1 := (abs_of_nonneg (hv q).1).trans_le (hv q).2
    rw [h.test _ hm hv,← integral_project_swap (hu.mono ha le_rfl) h.integrable ht hr]
    have he := project_same (μ := μ) (hu.mono ha le_rfl) (cell_constant hf)
    exact integral_congr_ae (he.mono fun q hq => congrArg (K q * ·) hq.symm)

theorem project_cond (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) :
    project μ u K =ᵐ[μ.prod μ] (μ.prod μ)[K |
      (MeasurableSpace.comap u inferInstance).prod mB] := by
  refine (project_joint ha hb h hu).project (hu.comap_le.trans ha) hb h.integrable ?_
  exact fun F hf hv => h.test F (hf.mono (MeasurableSpace.prod_mono hu.comap_le le_rfl) le_rfl) hv

theorem project_moment (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hc : Moment μ K C) :
    Moment μ (project μ u K) C :=
  hc.project h.nonneg (project_joint ha hb h hu).nonneg (project_cond ha hb h hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
