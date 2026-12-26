module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Measurable
import Mathlib.Tactic

/-! Uniform control on the whole product law follows by integrating the
pointwise-in-parameter estimates against the unshifted base law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream MeasureTheory Filter

private theorem product_estimate {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {μ : Measure Q} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} {f : Q × X → ℝ} (hm : Measurable f)
    (hf : ∀ q, Integrable (fun x => (f (q,x))^2) ν ∧ (∫ x, (f (q,x))^2 ∂ν) ≤ ε) :
    Ito.SecondMoment (μ.prod ν) f ε := by
  have hg := (hm.pow_const 2).aestronglyMeasurable (μ := μ.prod ν)
  have hu : Integrable (fun q => ∫ x, (f (q,x))^2 ∂ν) μ := by
    refine Integrable.of_bound hg.integral_prod_right' ε (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hf q).2
  have hi : Integrable (fun z => f z ^ 2) (μ.prod ν) := by
    refine (integrable_prod_iff hg).mpr ⟨ae_of_all _ fun q => (hf q).1,?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hu
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono hu (integrable_const ε) fun q => (hf q).2).trans_eq (by simp)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) {b K ε : ℝ} {n : ℕ}

theorem restricted_eq (b : ℝ) {ω : World N V E (2*n)} (hq : Bounded K ω.1) :
    restricted G t b K n ω = error G t ω.1 b n ω.2 :=
  Set.indicator_of_mem (s := boundedWorld N V E K (2*n)) hq _

theorem restricted_zero (b : ℝ) {ω : World N V E (2*n)} (hq : ¬Bounded K ω.1) :
    restricted G t b K n ω = 0 :=
  Set.indicator_of_notMem (s := boundedWorld N V E K (2*n)) hq _

theorem eventually_restricted (hb : 0 < b) (hK : b*K ≤ 1/8) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Ito.SecondMoment (G.law (2*n) (Ito.size b n)) (restricted G t b K n) ε := by
  filter_upwards [eventually_error G t hb hK hε, eventually_gt_atTop 0] with n he hn
  refine product_estimate (measurable_restricted G t hb hK hn) fun q => ?_
  by_cases hq : Bounded K q
  · have ha (W) := restricted_eq G t b (ω := (q,W)) (n := n) (K := K) hq
    simp only [ha]
    exact he q hq
  have ha (W) := restricted_zero G t b (ω := (q,W)) (n := n) (K := K) hq
  simp [ha,hε.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
