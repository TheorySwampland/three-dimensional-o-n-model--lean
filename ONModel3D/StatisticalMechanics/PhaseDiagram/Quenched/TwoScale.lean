module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxCost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxApprox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Scale
public import Mathlib.Order.Filter.Curry
import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Polynomial

/-! Two-scale convergence of box readings in continuity/quenched.md (4).
For each error tolerance the polynomial is chosen before either scale.
The constants in its estimate need not be uniform in the approximation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open Filter MeasureTheory StatMech.FrontierA
open scoped Topology

variable {N : ℕ+} (P : Perturbation N) {β : ℝ} {W : Spin N → ℝ}
  {ι : Type*} {l : Filter ι} {n : ι → ℕ}

theorem tendsto_sq_two_scale (hn : Tendsto n l atTop) (hs : ∀ i, Valid (rate (n i)) P.c)
    (hβ : 0 < β) (x : ℝ) (hW : Continuous W) :
    Tendsto (fun p : ℕ × ι => ∫ σ, (boxMean p.1 W σ - boxMean (middle (n p.2)) W σ)^2
      ∂(P.state β (dyadicProjection (outer (n p.2))) (hs p.2) x).toMeasure)
      (Filter.curry atTop l) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < Real.sqrt (ε / 16) := by positivity
  obtain ⟨Q, hd, hq⟩ := PolynomialField.exists_approximation hβ hW hδ
  obtain ⟨A, D, _, _, hcost⟩ := P.exists_box_cost x Q.continuous hd
  have h₁ : Tendsto (fun a => A / (isingDyadicSide a : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using Periodic.tendsto_inv_side.const_mul A
  have h₂ : Tendsto (fun i => D * (rate (n i) * (isingDyadicSide (middle (n i)) : ℝ)^2))
      l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_rate_mul_middle_sq.comp hn).const_mul D
  have hε' : 0 < ε / 8 := by positivity
  apply eventually_curry_iff.mpr
  filter_upwards [h₁.eventually (gt_mem_nhds hε')] with a ha
  filter_upwards [h₂.eventually (gt_mem_nhds hε'),
    (tendsto_middle.comp hn).eventually (eventually_ge_atTop a)] with i hi hai
  change a ≤ middle (n i) at hai
  have hQ := hcost hai (middle_le_outer (n i)) (hs i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  refine (integral_sq_boxMean_le _ _ _ Q.continuous hW hq).trans_lt ?_
  rw [Real.sq_sqrt (by positivity)]
  linarith only [ha, hi, hQ]

theorem tendsto_abs_two_scale (hn : Tendsto n l atTop) (hs : ∀ i, Valid (rate (n i)) P.c)
    (hβ : 0 < β) (x : ℝ) (hW : Continuous W) :
    Tendsto (fun p : ℕ × ι => ∫ σ, |boxMean p.1 W σ - boxMean (middle (n p.2)) W σ|
      ∂(P.state β (dyadicProjection (outer (n p.2))) (hs p.2) x).toMeasure)
      (Filter.curry atTop l) (𝓝 0) := by
  have h := (P.tendsto_sq_two_scale hn hs hβ x hW).sqrt
  rw [Real.sqrt_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun _ => integral_abs_boxMean_le _ _ _ hW)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
