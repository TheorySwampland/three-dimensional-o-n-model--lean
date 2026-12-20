module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic.Ring

/-! A fixed continuous cylinder test detects the total variation of
the two window laws, center-plane/record.md, lines 70–79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : X → ℝ} {C : ℝ}

private theorem test_le_of_ge (h : Q ≤ P) (hf : Integrable f P) (hb : ∀ x, ‖f x‖ ≤ C) :
    |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ C * tvDist P Q := by
  rw [tvDist_of_ge h, ← Measure.sub_add_cancel_of_le h,
    integral_add_measure (hf.mono_measure Measure.sub_le) (hf.mono_measure h),
    measureReal_add_apply, add_sub_cancel_right, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ hb)

private theorem test_le_tvDist (hp : Integrable f P) (hq : Integrable f Q) (hb : ∀ x, ‖f x‖ ≤ C) :
    |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ C * tvDist P Q := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  rw [← integral_add_compl hs.measurableSet hp, ← integral_add_compl hs.measurableSet hq,
    add_sub_add_comm, ← tvDist_restrict_add_compl hs.measurableSet, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ (test_le_of_ge hs.ge_on_compl hp.restrict hb))
  rw [abs_sub_comm, tvDist_comm]
  exact test_le_of_ge hs.le_on hq.restrict hb

theorem test_le_tv {N : ℕ+} (D : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N,ℝ)) (hd : DependsOn (⇑F) (D : Set Site)) :
    |(∫ σ, F σ ∂μ.toMeasure) - ∫ σ, F σ ∂ν.toMeasure| ≤ 2 * ‖F‖ * windowTV D μ ν := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  let G (η : Pattern N D) := F (fillRegion D ω η)
  have hc : Continuous G := F.continuous.comp (continuous_fill D ω)
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable G (ρ.toMeasure.map (read D)) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ η, G η ∂ρ.toMeasure.map (read D)) = ∫ σ, F σ ∂ρ.toMeasure := by
    rw [integral_map (continuous_read D).measurable.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => hd fun x hx => by
      simp [fillRegion, read, show x ∈ D from hx])
  rw [← he μ, ← he ν, windowTV]
  exact (test_le_tvDist (hi μ) (hi ν) (fun η => F.norm_coe_le_norm (fillRegion D ω η))).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
