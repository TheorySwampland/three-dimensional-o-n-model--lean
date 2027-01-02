module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Read.Finite

/-! Convergence on a fixed finite alphabet controls all tests into the unit interval, including tests chosen after the sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw



open Finset Filter MeasureTheory
open scoped Classical Topology

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {X : ℕ → Type} [∀ k, MeasurableSpace (X k)] {μ : ∀ k, Measure (X k)}
    [∀ k, IsFiniteMeasure (μ k)] {Z : ∀ k, X k → Y} {E : (Y → ℝ) → ℝ} {ε : ℝ}

theorem all_tests (h : ∀ k, Measurable (Z k))
    (hc : ∀ f, Tendsto (fun k => ∫ x, f (Z k x) ∂μ k) atTop (𝓝 (E f)))
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ f : Y → ℝ, (∀ y, f y ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, f (Z k x) ∂μ k) - E f| ≤ ε := by
  let a (k : ℕ) (y : Y) := ∫ x, mark y (Z k x) ∂μ k
  have ha (y : Y) : Tendsto (fun k => a k y) atTop (𝓝 (E (mark y))) := hc (mark y)
  have he (f : Y → ℝ) : E f = ∑ y, E (mark y) * f y := by
    refine tendsto_nhds_unique (hc f) ?_
    simp_rw [fun k => resolve (h k) f]
    exact tendsto_finsetSum _ fun y _ => (ha y).mul_const _
  have hh : Tendsto (fun k => ∑ y, |a k y - E (mark y)|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,sum_const_zero] using
      tendsto_finsetSum (univ : Finset Y) (fun y _ => ((ha y).sub_const (E (mark y))).abs)
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with k hk f hf
  rw [resolve (h k) f,he f,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hk.le)
  intro y _
  rw [← sub_mul,abs_mul,abs_of_nonneg (hf y).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf y).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
