module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian

/-! Centered exponential and moment bounds for vector readings in an ergodic
Gibbs state, embedding/polynomial.md, lines 83–106. The potential approximants
use the same Green form as in Infrared.Gaussian. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter MeasureTheory Infrared

variable {N M : ℕ+} {β D : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {Q : Spin N → SpinSpace M}

def CenteredBound (D : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (Q : Spin N → SpinSpace M) : Prop :=
  ∀ (f : Source M) (t : ℝ), (∫ σ, Real.exp (t * center μ Q f σ) ∂μ.toMeasure) ≤
    Real.exp (t^2 * (D * greenForm f) / 2)

theorem PeriodicBound.centered (h : PeriodicBound β D Q) (hD : 0 ≤ D)
    (he : IsErgodicGibbsState β μ) (hQ : Continuous Q) : CenteredBound D μ Q := by
  intro f t
  obtain ⟨u, _, hu⟩ := exists_center_subseq he hQ f
  refine exponential_bound_of_limit (l := atTop)
    (A := fun n σ => t * evaluate Q (laplace (potential (u n) f)) σ)
    (fun _ => continuous_const.mul (continuous_evaluate hQ _))
    (continuous_const.mul (continuous_center μ hQ f)) ?_ ?_
  · exact hu.mono fun σ hσ => hσ.const_mul t
  · intro n
    refine (h.laplace_exponential_bound he.2.1 he.1 hQ _ t).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cost_potential_le _ _) hD) (sq_nonneg _)) (by norm_num)

theorem CenteredBound.second_moment (h : CenteredBound D μ Q) (hD : 0 ≤ D) (hQ : Continuous Q)
    (f : Source M) : (∫ σ, center μ Q f σ ^ 2 ∂μ.toMeasure) ≤ D * greenForm f :=
  second_moment_of_exponential_bound (continuous_center μ hQ f)
    (mul_nonneg hD (greenForm_nonneg f)) (h f)

theorem CenteredBound.even_moment (h : CenteredBound D μ Q) (hD : 0 ≤ D) (hQ : Continuous Q)
    (f : Source M) (n : ℕ) :
    (∫ σ, center μ Q f σ ^ (2*n) ∂μ.toMeasure) ≤
      ((2*n).factorial : ℝ) * Real.exp (1/2) * (D * greenForm f)^n :=
  even_moment_of_exponential_bound (continuous_center μ hQ f)
    (mul_nonneg hD (greenForm_nonneg f)) (h f) n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
