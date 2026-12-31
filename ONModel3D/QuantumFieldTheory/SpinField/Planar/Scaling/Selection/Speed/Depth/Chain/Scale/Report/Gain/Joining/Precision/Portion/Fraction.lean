module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Interpolate
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The positive discrepancy of the coupled law from the product
law, even on singular fibres. Both densities use their common sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure Ω} {X F : Ω → ℝ}

def fraction (μ ν : Measure Ω) (ω : Ω) :=
  let a := (μ.rnDeriv (μ+ν) ω).toReal
  let b := (ν.rnDeriv (μ+ν) ω).toReal
  max (a-b) 0 / a

theorem fraction_test (μ ν : Measure Ω) : UnitTest (fraction μ ν) := by
  have ha := (Measure.measurable_rnDeriv μ (μ+ν)).ennreal_toReal
  have hb := (Measure.measurable_rnDeriv ν (μ+ν)).ennreal_toReal
  refine ⟨(((ha.sub hb).max measurable_const).div ha),fun _ =>
    div_nonneg (le_max_right _ _) ENNReal.toReal_nonneg,fun _ => ?_⟩
  exact div_le_one_of_le₀ (max_le (sub_le_self _ ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private theorem payment (μ ν : Measure Ω) (ω : Ω) :
    (μ.rnDeriv (μ+ν) ω).toReal * fraction μ ν ω =
      max ((μ.rnDeriv (μ+ν) ω).toReal - (ν.rnDeriv (μ+ν) ω).toReal) 0 := by
  unfold fraction
  dsimp only
  by_cases h : (μ.rnDeriv (μ+ν) ω).toReal = 0
  · rw [h,zero_mul,max_eq_right (sub_nonpos.mpr ENNReal.toReal_nonneg)]
  exact mul_div_cancel₀ _ h

theorem UnitTest.integrable_mul (hx : UnitTest X) (hf : Integrable F μ) :
    Integrable (X*F) μ := by
  refine hf.mono (hx.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun ω => ?_)
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hx.nonneg ω)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hx.upper ω)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem compare (hf : Integrable F μ) (hg : Integrable F ν) (hF : ∀ ω, 0 ≤ F ω) :
    value μ F ≤ value ν F + value μ (fraction μ ν * F) := by
  have hu : μ ≪ μ+ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hv : ν ≪ μ+ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hr := (fraction_test μ ν).integrable_mul hf
  unfold value
  rw [← integral_toReal_rnDeriv_mul hu,← integral_toReal_rnDeriv_mul hv,
    ← integral_toReal_rnDeriv_mul hu (f := fraction μ ν * F),
    ← integral_add ((integrable_toReal_rnDeriv_mul_iff hv).mpr hg)
      ((integrable_toReal_rnDeriv_mul_iff hu).mpr hr)]
  refine integral_mono ((integrable_toReal_rnDeriv_mul_iff hu).mpr hf)
    (((integrable_toReal_rnDeriv_mul_iff hv).mpr hg).add
      ((integrable_toReal_rnDeriv_mul_iff hu).mpr hr)) fun ω => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc,payment,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hF ω)
  exact sub_le_iff_le_add'.mp (le_max_left ((μ.rnDeriv (μ+ν) ω).toReal - (ν.rnDeriv (μ+ν) ω).toReal) 0)

theorem exact_on (hf : Integrable F μ) (hg : Integrable F ν)
    (hs : ∀ ω, F ω ≠ 0 → 0 < fraction μ ν ω) :
    value μ (fraction μ ν * F) = value μ F - value ν F := by
  have hu : μ ≪ μ+ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hv : ν ≪ μ+ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  unfold value
  rw [← integral_toReal_rnDeriv_mul hu,← integral_toReal_rnDeriv_mul hu (f := F),
    ← integral_toReal_rnDeriv_mul hv,← integral_sub
      ((integrable_toReal_rnDeriv_mul_iff hu).mpr hf) ((integrable_toReal_rnDeriv_mul_iff hv).mpr hg)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc,payment,← sub_mul]
  by_cases he : F ω = 0
  · rw [he,mul_zero,mul_zero]
  by_cases h : (μ.rnDeriv (μ+ν) ω).toReal ≤ (ν.rnDeriv (μ+ν) ω).toReal
  · have ht := hs ω he
    unfold fraction at ht
    dsimp only at ht
    rw [max_eq_right (sub_nonpos.mpr h),zero_div] at ht
    exact (lt_irrefl _ ht).elim
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
