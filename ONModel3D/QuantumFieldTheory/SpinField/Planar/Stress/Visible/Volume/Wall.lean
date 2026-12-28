module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Passage

/-!
# Dimension bound with the finite volume constant

The constant in the estimate for observables on a finite box survives
both endpoint limits. The only additional factor in the counting bound
comes from the elementary factorial inequality.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C : ℝ}

theorem dimension_of_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hC : 0 < C) (he : Wall.ContinuousEstimate C) (p : ℝ) :
    FiniteDimensional ℝ (Band (magneticExtension K) Δ p) ∧
      (Module.finrank ℝ (Band (magneticExtension K) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256 : ℝ)^(2*p) := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  have hk : spin (magneticExtension K) = K := funext fun n => funext (magneticExtension_spin K n)
  refine dimension_of_rate hc ho hC ?_ p
  rw [hk]
  exact Endpoint.rate_of_continuous hν hS h ht hC he

theorem dimension_of_finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hC : 0 < C) (he : Wall.FiniteEstimate C) (p : ℝ) :
    FiniteDimensional ℝ (Band (magneticExtension K) Δ p) ∧
      (Module.finrank ℝ (Band (magneticExtension K) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256 : ℝ)^(2*p) := by
  refine dimension_of_continuous hν hS h ht hC ?_ p
  exact fun q n k hq Ω hΩ F G hf hg => he q n k hq Ω hΩ F G
    (fun i => .of_continuous (hf i)) (fun j => .of_continuous (hg j))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
