module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate.Finite

/-! Integrate angle tables, sum record weights and finally sum
the square roots of the absolute covariances. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate

open MeasureTheory
variable {Ω I J ι : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [BorelSpace Ω] [Fintype I] [Fintype J] [Fintype ι]

theorem bound (π : Measure Ω) [IsProbabilityMeasure π] {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (f u : ι → I → Ω → ℝ) (g v : ι → J → Ω → ℝ) (p : ι → I → J → Ω → Ω → ℝ)
    (hf : ∀ i ω, Continuous (f i ω)) (hu : ∀ i ω, Continuous (u i ω))
    (hg : ∀ i ξ, Continuous (g i ξ)) (hv : ∀ i ξ, Continuous (v i ξ))
    (hp : ∀ i ω ξ, Continuous (p i ω ξ).uncurry)
    (hu₀ : ∀ i ω a, 0 ≤ u i ω a) (hv₀ : ∀ i ξ b, 0 ≤ v i ξ b)
    (hu₁ : (∑ i, ∑ ω, ∫ a, u i ω a ∂π) ≤ 16)
    (hv₁ : (∑ i, ∑ ξ, ∫ b, v i ξ b ∂π) ≤ 16)
    (h : ∀ i ω ξ a b, |p i ω ξ a b - f i ω a * g i ξ b| ≤
      C * L * u i ω a * v i ξ b) :
    (∑ i, Real.sqrt |(∑ ω, ∑ ξ, ∫ a, ∫ b, p i ω ξ a b ∂π ∂π) -
      (∑ ω, ∫ a, f i ω a ∂π) * (∑ ξ, ∫ b, g i ξ b ∂π)|) ≤
      16 * Real.sqrt C * Real.sqrt L := by
  refine root (p := fun i => (∑ ω, ∑ ξ, ∫ a, ∫ b, p i ω ξ a b ∂π ∂π) -
      (∑ ω, ∫ a, f i ω a ∂π) * (∑ ξ, ∫ b, g i ξ b ∂π))
    (u := fun i => ∑ ω, ∫ a, u i ω a ∂π) (v := fun i => ∑ ξ, ∫ b, v i ξ b ∂π)
    hC hL (fun i => Finset.sum_nonneg fun ω _ => integral_nonneg (hu₀ i ω))
    (fun i => Finset.sum_nonneg fun ξ _ => integral_nonneg (hv₀ i ξ)) hu₁ hv₁ ?_
  intro i
  exact total (fun ω ξ => pair π (hf i ω) (hu i ω) (hg i ξ) (hv i ξ) (hp i ω ξ) (h i ω ξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate
