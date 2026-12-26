module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Loss
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.FunProp

/-! Mean displacement and the posterior Jensen deficit of the displacement cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]

omit [Fintype ι] in
theorem continuous_displacement : Continuous (displacement (ι := ι)) :=
  continuous_fst.sub continuous_snd

omit [IsProbabilityMeasure π] in
theorem integrable_displacement (hi : Integrable id π) : Integrable displacement π :=
  hi.fst.sub hi.snd

omit [IsProbabilityMeasure π] in
theorem integrable_point (hi : Integrable id π) (s : ℝ) :
    Integrable (point s) π :=
  (hi.fst.smul (1 - s)).add (hi.snd.smul s)

theorem integrable_conditioned_displacement (hi : Integrable id π) (hσ : 0 < σ)
    (s : ℝ) (z : E) : Integrable displacement (post π (point s) σ z) :=
  integrable_post_table (continuous_point s).measurable hσ z (integrable_displacement hi)

theorem drift_apply (hi : Integrable id π) (hσ : 0 < σ)
    (s : ℝ) (z : E) (i : ι) :
    drift π s σ z i = ∫ u, displacement u i ∂post π (point s) σ z :=
  eval_integral (fun j => (integrable_conditioned_displacement hi hσ s z).eval j) i

theorem continuous_drift (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) :
    Continuous (drift π s σ) := by
  refine continuous_pi fun i => ?_
  simp only [drift_apply hi hσ]
  exact continuous_post_mean (A := fun _ : E => point s)
    (fun _ => (continuous_point s).measurable) (fun _ => continuous_const)
    continuous_id hσ ((integrable_displacement hi).eval i)

theorem integrable_drift (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) :
    Integrable (drift π s σ) (observed π (point s) σ) := by
  refine Integrable.of_eval fun i => ?_
  simp only [drift_apply hi hσ]
  exact integrable_post_mean (continuous_point s).measurable hσ
    ((continuous_apply i).comp continuous_displacement).measurable
    ((integrable_displacement hi).eval i)

theorem drift_mem (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) (z : E)
    {K : Set E} (hK : Convex ℝ K) (hk : IsClosed K) (hπ : ∀ᵐ u ∂π, displacement u ∈ K) :
    drift π s σ z ∈ K := by
  have := probability_post π (continuous_point s).measurable hσ z
  exact hK.integral_mem hk ((post_ac _ _ _ _).ae_le hπ)
    (integrable_conditioned_displacement hi hσ s z)

omit [IsProbabilityMeasure π] in
theorem integrable_cost (hc : RegularCost c L) (hi : Integrable id π) :
    Integrable (cost c) π :=
  integrable_finsetSum _ fun i _ => hc.integrable ((integrable_displacement hi).eval i)

theorem integrable_drift_cost (hc : RegularCost c L) (hi : Integrable id π)
    (hσ : 0 < σ) (s : ℝ) :
    Integrable (fun z => tableCost c (drift π s σ z)) (observed π (point s) σ) :=
  integrable_finsetSum _ fun i _ => hc.integrable ((integrable_drift hi hσ s).eval i)

theorem conditional_loss_le (hc : RegularCost c L) (hi : Integrable id π)
    (hσ : 0 < σ) (s : ℝ) (z : E) :
    (∫ u, error π c s σ u z ∂post π (point s) σ z) / 2 ≤
      (∫ u, cost c u ∂post π (point s) σ z) - tableCost c (drift π s σ z) := by
  have := probability_post π (continuous_point s).measurable hσ z
  exact hc.table_variance_le (integrable_conditioned_displacement hi hσ s z)

theorem measurable_error (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] (s : ℝ) :
    Measurable (fun uz : P × E => error π c s σ uz.1 uz.2) := by
  have h := (continuous_error hc hσ π).measurable.comp (measurable_prodMk_left (x := s))
  exact h

theorem integrable_error (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] (s : ℝ) :
    Integrable (fun ug => error π c s σ ug.1 (read (point s) σ ug)) (π.prod (noise ι)) := by
  have h := measurable_fst.prodMk
    (measurable_read (continuous_point (ι := ι) s).measurable σ)
  have hm := ((measurable_error hc hσ π s).comp h).aestronglyMeasurable
    (μ := π.prod (noise ι))
  refine Integrable.of_bound hm (∑ _i : ι, (L + L)^2) (ae_of_all _ fun ug => ?_)
  exact norm_error_le hc hσ π s ug.1 (read (point s) σ ug)

theorem loss_eq_post (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] (s : ℝ) :
    loss π c σ s = ∫ z, ∫ u, error π c s σ u z ∂post π (point s) σ z
      ∂observed π (point s) σ :=
  integral_read_eq_integral_post (continuous_point s).measurable hσ
    (measurable_error hc hσ π s) (integrable_error hc hσ π s)

/-- Jensen on each posterior, followed by averaging the reading. -/
theorem loss_le_jensen (hc : RegularCost c L) (hi : Integrable id π)
    (hσ : 0 < σ) (s : ℝ) :
    loss π c σ s / 2 ≤ (∫ u, cost c u ∂π) -
      ∫ ug, tableCost c (drift π s σ (read (point s) σ ug)) ∂π.prod (noise ι) := by
  have hw := (continuous_point (ι := ι) s).measurable
  have hE := integrable_integral_post hw hσ (measurable_error hc hσ π s)
    (integrable_error hc hσ π s)
  have hC := (continuous_cost (ι := ι) hc.contDiff.continuous).measurable
  have h1 := integrable_post_mean hw hσ hC (integrable_cost hc hi)
  have h2 := integrable_drift_cost hc hi hσ s
  have he := integral_map (measurable_read hw σ).aemeasurable h2.aestronglyMeasurable
  erw [loss_eq_post hc hσ, ← he, ← integral_post_mean hw hσ hC (integrable_cost hc hi),
    ← integral_div, ← integral_sub h1 h2]
  exact integral_mono (hE.div_const 2) (h1.sub h2) (conditional_loss_le hc hi hσ s)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
