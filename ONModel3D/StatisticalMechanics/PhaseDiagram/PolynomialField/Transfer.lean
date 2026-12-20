module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Observable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Transfer

/-! Transfer of periodic exponential bounds for vector readings to stationary
Gibbs states, embedding/polynomial.md, lines 90–96. As in Infrared.Gradient,
disjoint translated windows make the Dirichlet costs additive. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter MeasureTheory Infrared
open XY.Current (packing)

variable {N M : ℕ+} {β D : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {Q : Spin N → SpinSpace M}

def PeriodicBound (β D : ℝ) (Q : Spin N → SpinSpace M) : Prop :=
  ∀ (g : Source M) (t : ℝ), ∀ᶠ k in atTop,
    (∫ σ, Real.exp (t * evaluate Q (laplace g) σ)
      ∂(torusState N β (dyadicProjection k)).toMeasure) ≤ Real.exp (t^2 * (D * cost g) / 2)

theorem PeriodicBound.product_bound (h : PeriodicBound β D Q) (g : Source M) (t : ℝ)
    {I : Type*} (a : I → Site)
    (hd : Pairwise fun i j => Disjoint (move (a i) (window g)) (move (a j) (window g)))
    (S : Finset I) :
    ∀ᶠ k in atTop, (∫ σ, ∏ i ∈ S, Real.exp (t * evaluate Q (laplace g) (shift (a i) σ))
        ∂(torusState N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (t^2 * (D * cost g) / 2) ^ S.card := by
  filter_upwards [h (∑ i ∈ S, relocate (a i) g) t] with k hk
  rw [cost_sum_relocate g a hd S, map_sum] at hk
  simp only [evaluate_sum, laplace_relocate, evaluate_relocate, Finset.mul_sum, Real.exp_sum] at hk
  refine hk.trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

theorem PeriodicBound.laplace_exponential_bound (h : PeriodicBound β D Q)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hQ : Continuous Q)
    (g : Source M) (t : ℝ) :
    (∫ σ, Real.exp (t * evaluate Q (laplace g) σ) ∂μ.toMeasure) ≤
      Real.exp (t^2 * (D * cost g) / 2) := by
  let P := packing (window g)
  refine integral_le_of_periodic_products ht hg (continuous_const.mul (continuous_evaluate hQ _)).rexp
    (fun _ => (Real.exp_pos _).le) ?_ P (Real.exp_pos _).le ?_
  · intro σ τ he
    exact congrArg (fun z => Real.exp (t * z))
      (((evaluate_dependsOn Q (laplace g)).mono (Finset.coe_subset.mpr Finset.subset_union_right)) he)
  · exact fun n => h.product_bound g t (P.shift n) (P.disjoint n)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
