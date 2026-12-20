module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Probability.CondVar

/-! Passing a deterministic sum-of-squares bound to an arbitrary
subrecord by conditional Jensen, os/vector/surface.md, lines 107–120. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory ProbabilityTheory Filter

theorem condExp_sum_sq_le {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [m₀ : MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ m₀) (E : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) {A : ℝ} (h : ∀ x, (∑ i ∈ E, f i x ^ 2) ≤ A) :
    ∀ᵐ x ∂μ, (∑ i ∈ E, (μ[f i | m] x)^2) ≤ A := by
  let : MeasurableSpace X := m₀
  have hi (i) : MemLp (f i) 2 μ :=
    (hf i).memLp_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hj : ∀ᵐ x ∂μ, ∀ i ∈ E, (μ[f i | m] x)^2 ≤ μ[f i ^ 2 | m] x := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have hv : 0 ≤ᵐ[μ] Var[f i; μ | m] :=
      condExp_nonneg (ae_of_all _ fun x => sq_nonneg _)
    filter_upwards [hv, condVar_ae_eq_condExp_sq_sub_sq_condExp hm (hi i)] with x hx he
    rw [he, Pi.sub_apply, Pi.pow_apply] at hx
    exact sub_nonneg.mp hx
  have hi' (i) (_ : i ∈ E) : Integrable (f i ^ 2) μ := (hi i).integrable_sq
  have hb := condExp_mono (m := m) (integrable_finsetSum' E hi') (integrable_const A)
    (ae_of_all _ fun x => by simpa only [Finset.sum_apply, Pi.pow_apply] using h x)
  rw [condExp_const hm] at hb
  filter_upwards [hj, hb, condExp_finsetSum hi' m] with x hx hA he
  rw [he, Finset.sum_apply] at hA
  exact (Finset.sum_le_sum hx).trans hA

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
