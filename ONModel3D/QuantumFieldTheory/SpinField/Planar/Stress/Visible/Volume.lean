module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-!
# Finite dimensionality of every magnetic radial band

A uniform exponential rate for fixed endpoint determinants gives a
single counting bound for all cutoffs. The magnetic extension supplies
the radial hypotheses directly from the scaling limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- The endpoint rate is chosen before the energy cutoff. -/
theorem bands_of_estimate (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (he : Endpoint.Estimate (spin G) Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p) ∧
      (Module.finrank ℝ (Band G Δ p) : ℝ) ≤ Real.exp 1 * C^2 * (256 : ℝ)^(2*p) := by
  obtain ⟨C,hC,h⟩ := he
  exact ⟨C,hC,dimension_of_rate hc ho hC h⟩

theorem finite_of_estimate (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (he : Endpoint.Estimate (spin G) Δ) (p : ℝ) :
    FiniteDimensional ℝ (Band G Δ p) := by
  obtain ⟨_,_,h⟩ := bands_of_estimate hc ho he
  exact (h p).1

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem magnetic_bands (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (he : Endpoint.Estimate K Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension K) Δ p) ∧
      (Module.finrank ℝ (Band (magneticExtension K) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256 : ℝ)^(2*p) := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  have hk : spin (magneticExtension K) = K := funext fun n => funext (magneticExtension_spin K n)
  exact bands_of_estimate hc ho (hk.symm ▸ he : Endpoint.Estimate (spin (magneticExtension K)) Δ)

theorem magnetic_finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (he : Endpoint.Estimate K Δ) (p : ℝ) :
    FiniteDimensional ℝ (Band (magneticExtension K) Δ p) := by
  obtain ⟨_,_,hb⟩ := magnetic_bands hν hS h he
  exact (hb p).1


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
