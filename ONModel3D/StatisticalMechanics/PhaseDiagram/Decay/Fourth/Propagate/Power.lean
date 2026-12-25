module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Basic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Real powers near one in the algebra of bounded continuous functions depend
analytically on the function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open BoundedContinuousFunction
open scoped ENNReal NNReal

/-- The bounded continuous functions on the space. -/
abbrev Bounded := Space →ᵇ ℝ

theorem binomial_radius (a : ℝ) : 1 ≤ (binomialSeries Bounded a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C,-,hC⟩ := (binomialSeries ℝ a).norm_mul_pow_le_of_lt_radius
    (hr.trans_le binomialSeries_radius_ge_one)
  refine (binomialSeries Bounded a).le_radius_of_bound C fun n => ?_
  have h := hC n
  unfold binomialSeries at h ⊢
  rw [FormalMultilinearSeries.ofScalars_norm] at h ⊢
  exact h

/-- The real power `(1 + X) ^ a`, given by the binomial series. -/
def power (a : ℝ) (X : Bounded) : Bounded := (binomialSeries Bounded a).sum X

theorem power_series (a : ℝ) :
    HasFPowerSeriesOnBall (power a) (binomialSeries Bounded a) 0 1 :=
  ((binomialSeries Bounded a).hasFPowerSeriesOnBall
    (one_pos.trans_le (binomial_radius a))).mono one_pos (binomial_radius a)

theorem mem_unit {E : Type*} [NormedAddCommGroup E] {X : E} (hX : ‖X‖ < 1) :
    X ∈ Metric.eball (0:E) 1 := by
  rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
  simpa using hX

theorem power_analytic (a : ℝ) {X : Bounded} (hX : ‖X‖ < 1) : AnalyticAt ℝ (power a) X :=
  (power_series a).analyticAt_of_mem (mem_unit hX)

theorem power_apply (a : ℝ) {X : Bounded} (hX : ‖X‖ < 1) (y : Space) :
    power a X y = (1 + X y)^a := by
  have hy : ‖X y‖ < 1 := (X.norm_coe_le_norm y).trans_lt hX
  have h1 := ((power_series a).hasSum (mem_unit hX)).mapL (evalCLM ℝ y)
  have h2 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (mem_unit hy)
  rw [zero_add] at h1 h2
  refine h1.unique (h2.congr_fun fun n => ?_)
  simp [evalCLM,-FormalMultilinearSeries.apply_eq_prod_smul_coeff]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
