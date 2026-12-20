module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Pairing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Period

/-! Gaussian domination for every stationary Gibbs state on the range
of the lattice Laplacian. Only the auxiliary finite periodic laws are
chosen with periodic boundary conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open XY.Current (packing)

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem periodic_product_bound (g : Source N) (hβ : 0 < β) (t : ℝ)
    {I : Type*} (a : I → Site)
    (hd : Pairwise fun i j => Disjoint (move (a i) (window g)) (move (a j) (window g)))
    (S : Finset I) :
    ∀ᶠ k in atTop, (∫ σ, ∏ i ∈ S, Real.exp (t * couple (laplace g) (shift (a i) σ))
        ∂(torusState N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (t^2 * (cost g / β) / 2) ^ S.card := by
  filter_upwards [periodic_exponential_bound (∑ i ∈ S, relocate (a i) g) hβ t] with k hk
  rw [cost_sum_relocate g a hd S,map_sum] at hk
  simp only [couple_sum,laplace_relocate,couple_relocate,Finset.mul_sum,Real.exp_sum] at hk
  refine hk.trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

theorem laplace_exponential_bound (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hβ : 0 < β) (g : Source N) (t : ℝ) :
    (∫ σ, Real.exp (t * couple (laplace g) σ) ∂μ.toMeasure) ≤
      Real.exp (t^2 * (cost g / β) / 2) := by
  let P := packing (window g)
  refine integral_le_of_periodic_products ht hg (continuous_const.mul (continuous_couple _)).rexp
    (fun _ => (Real.exp_pos _).le) ?_ P (Real.exp_pos _).le ?_
  · intro σ τ h
    exact congrArg (fun z => Real.exp (t * z))
      (((couple_dependsOn (laplace g)).mono (Finset.coe_subset.mpr Finset.subset_union_right)) h)
  · exact fun n => periodic_product_bound g hβ t (P.shift n) (P.disjoint n)

theorem laplace_second_moment (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hβ : 0 < β) (g : Source N) :
    (∫ σ, couple (laplace g) σ ^ 2 ∂μ.toMeasure) ≤ cost g / β :=
  second_moment_of_exponential_bound (continuous_couple _) (div_nonneg (cost_nonneg g) hβ.le)
    (laplace_exponential_bound ht hg hβ g)

theorem laplace_even_moment (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hβ : 0 < β) (g : Source N) (n : ℕ) :
    (∫ σ, couple (laplace g) σ ^ (2*n) ∂μ.toMeasure) ≤
      ((2*n).factorial : ℝ) * Real.exp (1/2) * (cost g / β)^n :=
  even_moment_of_exponential_bound (continuous_couple _) (div_nonneg (cost_nonneg g) hβ.le)
    (laplace_exponential_bound ht hg hβ g) n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
