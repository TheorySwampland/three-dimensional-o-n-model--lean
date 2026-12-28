module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Compact
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite measures on report space

Before the independent noise is added, split the signed signal law
into the images weighted by positive and negative parts. A common
second-moment estimate gives one compact set containing both images.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

open Metric
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {S : SpinConfiguration 2 → (Fin m → ℝ)} {B : ℝ}

def momentWeight (S : SpinConfiguration 2 → (Fin m → ℝ)) : Observable := fun σ => 1 + ‖S σ‖ ^ 2

theorem momentWeight_continuous (hS : Continuous S) : Continuous (momentWeight S) :=
  continuous_const.add (hS.norm.pow 2)

theorem momentWeight_integrable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hS : Continuous S) :
    Integrable (fun σ => |X σ| * momentWeight S σ) ν.toMeasure := by
  have h : IsBoundedObservable (fun σ => |X σ|) := by
    obtain ⟨h, A, ha⟩ := hX
    exact ⟨continuous_abs.measurable.comp h, A, fun σ => (abs_abs _).le.trans (ha σ)⟩
  exact (h.mul (.of_continuous (momentWeight_continuous hS))).integrable ν

def part (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (S : SpinConfiguration 2 → (Fin m → ℝ)) : FiniteMeasure (Fin m → ℝ) :=
  let _ := isFiniteMeasure_withDensity_ofReal (hX.integrable ν).hasFiniteIntegral
  ⟨(ν.toMeasure.withDensity (fun σ => ENNReal.ofReal (X σ))).map S, inferInstance⟩

theorem part_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (hS : Continuous S) (f : (Fin m → ℝ) → E) (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(part ν hX S).toMeasure) = ∫ σ, max (X σ) 0 • f (S σ) ∂ν.toMeasure := by
  change (∫ x, f x ∂(ν.toMeasure.withDensity (fun σ => ENNReal.ofReal (X σ))).map S) = _
  rw [integral_map hS.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hX.1.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

theorem negative_bounded (hX : IsBoundedObservable X) : IsBoundedObservable (-X) := by
  simpa only [neg_one_smul] using hX.smul (-1)

theorem part_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (hS : Continuous S) (f : (Fin m → ℝ) →ᵇ E) :
    (∫ x, f x ∂(part ν hX S).toMeasure) -
      (∫ x, f x ∂(part ν (negative_bounded hX) S).toMeasure) =
        ∫ σ, X σ • f (S σ) ∂ν.toMeasure := by
  have hi {Y : Observable} (hY : IsBoundedObservable Y) :
      Integrable (fun σ => max (Y σ) 0 • f (S σ)) ν.toMeasure := by
    obtain ⟨A, ha⟩ := hY.2
    refine Integrable.of_bound ((hY.1.max measurable_const).stronglyMeasurable.smul
      (f.continuous.comp hS).stronglyMeasurable).aestronglyMeasurable (A * ‖f‖) ?_
    filter_upwards with σ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le ((le_abs_self _).trans (ha σ)) ((abs_nonneg _).trans (ha σ)))
      (f.norm_coe_le_norm _) (norm_nonneg _) ((abs_nonneg _).trans (ha σ))
  rw [part_integral ν hX hS _ f.continuous.stronglyMeasurable,
    part_integral ν (negative_bounded hX) hS _ f.continuous.stronglyMeasurable,
    ← integral_sub (hi hX) (hi (negative_bounded hX))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [Pi.neg_apply]
  rw [← sub_smul]
  congr 1
  rcases le_total 0 (X σ) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem part_size (hX : IsBoundedObservable X) (hS : Continuous S)
    (hb : (∫ σ, |X σ| * momentWeight S σ ∂ν.toMeasure) ≤ B)
    {T : Set (Fin m → ℝ)} (hT : MeasurableSet T)
    {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ T, r ≤ 1 + ‖x‖ ^ 2) :
    ((part ν hX S) T : ℝ) ≤ B / r := by
  change (part ν hX S).toMeasure.real T ≤ B / r
  rw [le_div_iff₀ hr, ← smul_eq_mul, ← integral_indicator_const r hT,
    part_integral ν hX hS _ (stronglyMeasurable_const.indicator hT)]
  have hi : Integrable (fun σ => max (X σ) 0 * T.indicator (fun _ => r) (S σ)) ν.toMeasure := by
    obtain ⟨A, ha⟩ := hX.2
    refine Integrable.of_bound ((hX.1.max measurable_const).mul
      ((measurable_const.indicator hT).comp hS.measurable)).aestronglyMeasurable (A * r) ?_
    filter_upwards with σ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
    refine mul_le_mul (max_le ((le_abs_self _).trans (ha σ)) ((abs_nonneg _).trans (ha σ)))
      ?_ (abs_nonneg _) ((abs_nonneg _).trans (ha σ))
    by_cases ht : S σ ∈ T
    · rw [Set.indicator_of_mem ht, abs_of_pos hr]
    · rw [Set.indicator_of_notMem ht, abs_zero]
      exact hr.le
  refine (integral_mono hi (momentWeight_integrable ν hX hS) fun σ => ?_).trans hb
  apply mul_le_mul (max_le (le_abs_self _) (abs_nonneg _)) _ _ (abs_nonneg _)
  · by_cases ht : S σ ∈ T
    · rw [Set.indicator_of_mem ht]
      exact h _ ht
    · rw [Set.indicator_of_notMem ht]
      unfold momentWeight
      positivity
  · exact Set.indicator_nonneg (fun _ _ => hr.le) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
