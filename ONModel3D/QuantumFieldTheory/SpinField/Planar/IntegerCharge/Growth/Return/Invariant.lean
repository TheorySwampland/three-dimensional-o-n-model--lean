module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Empirical measures with a moving starting point. The boundary
term is bounded uniformly in that point. A regular representative of
a cluster measure retains the observable and is invariant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

private theorem drift {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : X → X) (x : ℕ → X) (g : X →ᵇ ℝ) :
    Tendsto (fun n => (∫ y, (g ∘ T) y ∂(empiricalMeasure T (x n) n)) -
      ∫ y, g y ∂(empiricalMeasure T (x n) n)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := g.bounded
  have ht : Tendsto (fun n : ℕ => C / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero_norm (fun n => ?_) ht
  simp only [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_comp_apply,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]
  rw [← dist_eq_norm, dist_birkhoffAverage_apply_birkhoffAverage]
  exact div_le_div_of_nonneg_right (hC _ _) (Nat.cast_nonneg _)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {T : X → X}

private theorem represent (hT : Continuous T) (μ : ProbabilityMeasure X)
    (hi : ∀ g : X →ᵇ ℝ, ∫ y, (g ∘ T) y ∂μ = ∫ y, g y ∂μ) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν ∧
      ∀ g : X →ᵇ ℝ, ∫ y, g y ∂μ = ∫ y, g y ∂ν := by
  obtain ⟨ν,hreg,hfin,he⟩ := (μ : Measure X).exists_regular_eq_of_compactSpace
  refine ⟨ν, ⟨?_⟩, ⟨hT.measurable, ?_⟩, he⟩
  · rw [← ENNReal.toReal_eq_one_iff]
    change ν.real Set.univ = 1
    simpa using (he (BoundedContinuousFunction.const X 1)).symm
  · have : (ν.map T).Regular := by
      have := Measure.InnerRegularCompactLTTop.map_of_continuous hT (μ := ν)
      infer_instance
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    rw [integral_map hT.aemeasurable]
    · let G := g.toBoundedContinuousFunction
      exact (he (G.compContinuous ⟨T,hT⟩)).symm.trans ((hi G).trans (he G))
    · exact g.continuous.aestronglyMeasurable

theorem invariant (hT : Continuous T) {g : X →ᵇ ℝ} {γ : ℝ}
    (h : ∀ n : ℕ, ∃ x, γ ≤ birkhoffAverage ℝ T g (n+1) x) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ γ ≤ ∫ x, g x ∂μ := by
  choose x hx using h
  let u (n : ℕ) := (empiricalMeasure T (x n) n).toProbabilityMeasure
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt (u := u) (f := atTop) (by simp)
  obtain ⟨ν,hp,hm,he⟩ := represent hT μ (fun f =>
    ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hμ (drift T x f))
  refine ⟨ν,hp,hm,?_⟩
  rw [← he g]
  have hc : IsClosed {ρ : ProbabilityMeasure X | γ ≤ ∫ y, g y ∂ρ} :=
    isClosed_le continuous_const (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g)
  refine hc.mem_of_mapClusterPt hμ (.of_forall fun n => ?_)
  change γ ≤ ∫ y, g y ∂(empiricalMeasure T (x n) n)
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]
  exact hx n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
