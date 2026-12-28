module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint

/-!
# Magnetic radial spectrum under the cylinder twist bound

The same wall constant bounds the counting function at every energy
and the heat trace at every sufficiently large time.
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
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ τ : ℝ}

theorem result (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ Wall.FiniteEstimate C ∧
      (∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension K) Δ p) ∧
        (Module.finrank ℝ (Band (magneticExtension K) Δ p) : ℝ) ≤
          Real.exp 1 * C^2 * (256 : ℝ)^(2*p)) ∧
      (∀ τ : ℝ, 0 < τ → IsCompactOperator (flow (magneticExtension K) Δ (Real.exp (-τ)))) ∧
      ∀ τ : ℝ, 2 * Real.log 256 < τ →
        ∃ q : ℝ, 0 ≤ q ∧ q ≤ Real.exp 1 * C^2 * 256^2 / (1-Real.exp (-τ)*256^2) ∧
          ∀ (ι : Type*) (e : HilbertBasis ι ℝ (Space (magneticExtension K) Δ)),
            HasSum (fun i => ⟪e i,flow (magneticExtension K) Δ (Real.exp (-τ)) (e i)⟫_ℝ) q := by
  obtain ⟨C,hC,he⟩ := Wall.finiteEstimate ht
  have hc := one_pos.trans_le hC
  exact ⟨C,hC,he,dimension_of_finite hν hS h ht hc he,
    fun _ => magnetic_compact hν hS h (Endpoint.estimate hν hS h ht),
    fun _ => magnetic_trace hν hS h ht hc he⟩

theorem count (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension K) Δ p) ∧
      (Module.finrank ℝ (Band (magneticExtension K) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256 : ℝ)^(2*p) := by
  obtain ⟨C,hC,he⟩ := Wall.finiteEstimate ht
  exact ⟨C,hC,dimension_of_finite hν hS h ht (one_pos.trans_le hC) he⟩

theorem finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (p : ℝ) :
    FiniteDimensional ℝ (Band (magneticExtension K) Δ p) :=
  magnetic_finite hν hS h (Endpoint.estimate hν hS h ht) p

theorem compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (hτ : 0 < τ) :
    IsCompactOperator (flow (magneticExtension K) Δ (Real.exp (-τ))) :=
  magnetic_compact hν hS h (Endpoint.estimate hν hS h ht) hτ

theorem trace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hτ : 2 * Real.log 256 < τ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (ι : Type*) (e : HilbertBasis ι ℝ (Space (magneticExtension K) Δ)),
      HasSum (fun i => ⟪e i,flow (magneticExtension K) Δ (Real.exp (-τ)) (e i)⟫_ℝ) q := by
  obtain ⟨C,hC,he⟩ := Wall.finiteEstimate ht
  obtain ⟨q,hq,_,hs⟩ := magnetic_trace hν hS h ht (one_pos.trans_le hC) he hτ
  exact ⟨q,hq,hs⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
