module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Fraction

/-! From a two-sample inequality for all subtests to an inequality
for the uncharged part of the actual discrepancy. The maximizing
subtest is measurable even when the two laws are singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A H : Ω → ℝ} {c : ℝ}

theorem cut (ha : UnitTest A) (hh : ∀ ω, 0 ≤ H ω) (hm : Measurable H)
    (hp : Integrable H μ) (hq : Integrable H ν)
    (h : ∀ F : Ω → ℝ, Measurable F → (∀ ω, 0 ≤ F ω) → (∀ ω, F ω ≤ H ω) →
      value μ F - value ν F ≤ value μ (A*F) + c) :
    (∫ ω, max (fraction μ ν ω - A ω) 0 * H ω ∂μ) ≤ c := by
  let D := {ω | A ω < fraction μ ν ω}
  have hd : MeasurableSet D := measurableSet_lt ha.measurable (fraction_test μ ν).measurable
  let F := D.indicator H
  have hF (ω) : 0 ≤ F ω ∧ F ω ≤ H ω := by
    by_cases he : ω ∈ D
    · rw [show F ω = H ω from Set.indicator_of_mem he H]
      exact ⟨hh ω,le_rfl⟩
    rw [show F ω = 0 from Set.indicator_of_notMem he H]
    exact ⟨le_rfl,hh ω⟩
  have hs : ∀ ω, F ω ≠ 0 → 0 < fraction μ ν ω := by
    intro ω hw
    have he : ω ∈ D := by
      by_contra he
      exact hw (Set.indicator_of_notMem he H)
    exact (ha.nonneg ω).trans_lt he
  have hi : Integrable F μ := hp.indicator hd
  have hj : Integrable F ν := hq.indicator hd
  have he (ω) : max (fraction μ ν ω - A ω) 0 * H ω =
      (fraction μ ν * F) ω - (A * F) ω := by
    rw [Pi.mul_apply,Pi.mul_apply,← sub_mul]
    by_cases hw : ω ∈ D
    · rw [show F ω = H ω from Set.indicator_of_mem hw H,max_eq_left (sub_nonneg.mpr
        (le_of_lt (show A ω < fraction μ ν ω from hw)))]
    rw [show F ω = 0 from Set.indicator_of_notMem hw H,max_eq_right
      (sub_nonpos.mpr (le_of_not_gt (show ¬ A ω < fraction μ ν ω from hw))),mul_zero,zero_mul]
  simp_rw [he]
  rw [integral_sub ((fraction_test μ ν).integrable_mul hi) (ha.integrable_mul hi)]
  change value μ (fraction μ ν * F) - value μ (A*F) ≤ c
  rw [exact_on hi hj hs,sub_le_iff_le_add']
  exact h F (hm.indicator hd) (fun ω => (hF ω).1) (fun ω => (hF ω).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
