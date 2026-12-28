module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Wall

/-!
# Compactness and heat trace from the wall estimate

Every positive time gives a compact contraction. At sufficiently large
time all Hilbert bases yield a common finite trace with an explicit bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ τ b A : ℝ}

theorem heat_hasSum (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hb : 1 ≤ b)
    (hf : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p) ∧
      (Module.finrank ℝ (Band G Δ p) : ℝ) ≤ A * b^(2*p))
    (hτ : 2 * Real.log b < τ) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ A * b^2 / (1-Real.exp (-τ)*b^2) ∧
      ∀ (ι : Type*) (e : HilbertBasis ι ℝ (Space G Δ)),
        HasSum (fun i => ⟪e i,flow G Δ (Real.exp (-τ)) (e i)⟫_ℝ) q := by
  have hpos : 0 < τ := lt_of_le_of_lt (mul_nonneg zero_le_two (Real.log_nonneg hb)) hτ
  have ht : UnitRadius (Real.exp (-τ)) :=
    ⟨Real.exp_pos _,(Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)).le⟩
  obtain ⟨_,e,_⟩ := exists_hilbertBasis ℝ (Space G Δ)
  obtain ⟨hs,hle⟩ := heat_trace hc ho hb hf hτ e.orthonormal
  exact ⟨_,tsum_nonneg (fun _ => flow_nonneg hc ho ht _),hle,fun _ f =>
    trace_basis hc ho ht e f hs⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {C : ℝ}

theorem magnetic_compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (he : Endpoint.Estimate K Δ)
    (hτ : 0 < τ) :
    IsCompactOperator (flow (magneticExtension K) Δ (Real.exp (-τ))) := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  exact flow_compact hc ho (magnetic_finite hν hS h he) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ))

theorem magnetic_trace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hC : 0 < C) (he : Wall.FiniteEstimate C) (hτ : 2 * Real.log 256 < τ) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ Real.exp 1 * C^2 * 256^2 / (1-Real.exp (-τ)*256^2) ∧
      ∀ (ι : Type*) (e : HilbertBasis ι ℝ (Space (magneticExtension K) Δ)),
        HasSum (fun i => ⟪e i,flow (magneticExtension K) Δ (Real.exp (-τ)) (e i)⟫_ℝ) q := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  exact heat_hasSum hc ho (by norm_num : (1 : ℝ) ≤ 256)
    (dimension_of_finite hν hS h ht hC he) hτ


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
