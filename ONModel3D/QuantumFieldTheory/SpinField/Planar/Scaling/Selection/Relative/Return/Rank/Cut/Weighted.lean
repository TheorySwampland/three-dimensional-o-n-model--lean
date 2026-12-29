module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Cutting one test slot uses a comparison of the weighted observed
law and its free marginal. The other slots remain arbitrary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Filter MeasureTheory

theorem bounded_weighted_tests {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure Ω} [IsFiniteMeasure ν]
    {r : Ω → X} (hr : Measurable r) {w : Ω → ℝ} (hw : Measurable w)
    (hi : Integrable w μ) (hw₀ : ∀ ω, 0 ≤ w ω) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ ω, w ω * f (r ω) ∂μ) ≤ C * ∫ ω, f (r ω) ∂ν)
    {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ} (hfM : ∀ x, f x ≤ M) :
    (∫ ω, w ω * f (r ω) ∂μ) ≤ C * ∫ ω, f (r ω) ∂ν := by
  let μw := μ.withDensity (fun ω => ENNReal.ofReal (w ω))
  let μr := μw.map r
  let νr := ν.map r
  have hμw : IsFiniteMeasure μw := isFiniteMeasure_withDensity_ofReal hi.2
  have hμr : IsFiniteMeasure μr := Measure.isFiniteMeasure_map μw r
  have hνr : IsFiniteMeasure νr := Measure.isFiniteMeasure_map ν r
  have hμ (g : X → ℝ) (hg : Measurable g) :
      (∫ x, g x ∂μr) = ∫ ω, w ω * g (r ω) ∂μ := by
    rw [integral_map hr.aemeasurable hg.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (by simp) (fun ω => g (r ω))]
    exact integral_congr_ae (.of_forall fun ω => by
      change (ENNReal.ofReal (w ω)).toReal • g (r ω) = w ω * g (r ω)
      rw [ENNReal.toReal_ofReal (hw₀ ω),smul_eq_mul])
  have hν (g : X → ℝ) (hg : Measurable g) :
      (∫ x, g x ∂νr) = ∫ ω, g (r ω) ∂ν := integral_map hr.aemeasurable hg.aestronglyMeasurable
  have hOrder : μr ≤ ENNReal.ofReal C • νr := by
    apply le_of_continuous_tests hC
    intro g hg hg₀
    rw [hμ g hg.measurable,hν g hg.measurable]
    exact h g hg hg₀
  have hInt : Integrable f νr :=
    Integrable.of_bound hf.aestronglyMeasurable M (.of_forall fun x =>
      (Real.norm_of_nonneg (hf₀ x)).trans_le (hfM x))
  have hTest := integral_mono_measure hOrder (.of_forall hf₀)
    (hInt.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul,hμ f hf,hν f hf] at hTest
  exact hTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
