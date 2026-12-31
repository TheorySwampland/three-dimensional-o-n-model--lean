module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Test

/-! Estimate the change of a product probability using one reading at a
time. The estimate also applies to bounded continuous comparison functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference
local notation "Check" => Stress.Fixed.Gap.Report.Test
open scoped Classical Topology BoundedContinuousFunction

namespace Reading

variable {X : Type} [MeasurableSpace X] {I : Type}

private theorem bounded (S : Finset I) {f : I → ℝ} (h : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ S, f i| ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (h i)

private theorem telescope (S : Finset I) {f g : I → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [prod_insert h,prod_insert h,sum_insert h]
    refine (abs_sub_le _ (g i * ∏ j ∈ S, f j) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bounded _ hf)
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih

theorem deviation [Fintype I] (μ : ProbabilityMeasure X) {f g : I → X → ℝ}
    (hf : ∀ i, Check (f i) 1) (hg : ∀ i, Check (g i) 1) :
    |(∫ x, ∏ i, f i x ∂μ.toMeasure) - ∫ x, ∏ i, g i x ∂μ.toMeasure| ≤
      ∑ i, ∫ x, |f i x - g i x| ∂μ.toMeasure := by
  have hi {a : I → X → ℝ} (ha : ∀ i, Check (a i) 1) :
      Integrable (fun x => ∏ i, a i x) μ.toMeasure :=
    Stress.Fixed.Gap.Report.Test.integrable (A := 1)
      ⟨Finset.measurable_fun_prod _ fun i _ => (ha i).1,
        fun x => bounded _ (fun i => (ha i).2 x)⟩ _
  have hs (i : I) : Integrable (fun x => |f i x - g i x|) μ.toMeasure :=
    (((hf i).integrable _).sub ((hg i).integrable _)).abs
  rw [← integral_sub (hi hf) (hi hg),← integral_finsetSum _ (fun i _ => hs i)]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hi hf).sub (hi hg)).abs
    (integrable_finsetSum _ (fun i _ => hs i))
    (fun x => telescope _ (fun i => (hf i).2 x) (fun i => (hg i).2 x)))

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
