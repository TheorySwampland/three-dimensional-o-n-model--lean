module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.GCongr

/-! For finite regular measures, continuous nonnegative tests certify
the order of the measures on all measurable events. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Filter MeasureTheory
open scoped Topology

theorem le_of_continuous_tests {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.InnerRegular]
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * ∫ x, f x ∂ν) :
    μ ≤ ENNReal.ofReal C • ν := by
  have hClosed (s : Set X) (hs : IsClosed s) : μ s ≤ ENNReal.ofReal C * ν s := by
    let f (n : ℕ) (x : X) : ℝ := thickenedIndicator (δ := (1:ℝ)/(n+1)) (by positivity) s x
    have hlim (ρ : Measure X) [IsFiniteMeasure ρ] :
        Tendsto (fun n => ∫ x, f n x ∂ρ) atTop (𝓝 (ρ.real s)) :=
      tendsto_integral_thickenedIndicator_of_isClosed ρ hs (δs := fun n => (1:ℝ)/(n+1))
        (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    have ht (n : ℕ) : (∫ x, f n x ∂μ) ≤ C * ∫ x, f n x ∂ν :=
      h (f n) (NNReal.continuous_coe.comp
        (thickenedIndicator (δ := (1:ℝ)/(n+1)) (by positivity) s).continuous)
        fun _ => NNReal.coe_nonneg _
    have he := le_of_tendsto_of_tendsto (hlim μ) ((hlim ν).const_mul C) (.of_forall ht)
    have hh := ENNReal.ofReal_le_ofReal he
    rwa [ofReal_measureReal,ENNReal.ofReal_mul hC,ofReal_measureReal] at hh
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hs.measure_eq_iSup_isCompact μ,smul_apply,smul_eq_mul]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => (hClosed K hK.isClosed).trans ?_
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
