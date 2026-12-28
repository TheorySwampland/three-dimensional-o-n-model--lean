module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Conditional

/-! The two finite tables retain the original three-halves moment bound
uniformly in their alphabet sizes, including cells of zero mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Joint Moment)

variable {Ω I : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {K : Ω × Ω → ℝ} {C : ℝ}
    {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {v : Ω → J}

theorem table_joint (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hv : Measurable[mB] v) :
    Joint μ (MeasurableSpace.comap u inferInstance) (MeasurableSpace.comap v inferInstance)
      (table μ u v) := by
  rw [table_eq ha hb h hu hv]
  exact project_joint ha (hv.comap_le.trans hb) (swapped (project_joint hb ha (swapped h) hv)) hu

theorem table_cond (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hv : Measurable[mB] v) :
    table μ u v =ᵐ[μ.prod μ] (μ.prod μ)[K |
      (MeasurableSpace.comap u inferInstance).prod (MeasurableSpace.comap v inferInstance)] := by
  refine (table_joint ha hb h hu hv).project (hu.comap_le.trans ha) (hv.comap_le.trans hb)
    h.integrable ?_
  exact fun F hf hv' => h.test F
    (hf.mono (MeasurableSpace.prod_mono hu.comap_le hv.comap_le) le_rfl) hv'

theorem table_moment (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable[mA] u) (hv : Measurable[mB] v) (hc : Moment μ K C) :
    Moment μ (table μ u v) C :=
  hc.project h.nonneg (table_joint ha hb h hu hv).nonneg (table_cond ha hb h hu hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
