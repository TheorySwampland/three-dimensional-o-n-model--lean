module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law

/-!
# Uniform little-o for pin displacements

At the free critical state all choices of the coarse pin radius have
the same zero limit at the Newton scaling. The only scale comparison
assumed is the bound for the standard twist cylinders.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem smallAxis (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    SmallAxis ν := by
  obtain ⟨_, hc⟩ := Law.control hν ht
  exact smallAxis_of_extraction hν ht (Law.extract hν hc)

theorem zeroMass (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ZeroMass ν (H ν) := (smallAxis hν ht).zeroMass hν ht

theorem Law.Limit.zero {s q : ℕ → ℕ} {P : FieldLaw 1}
    (hl : Law.Limit ν s q P) (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) :
    P = zeroLaw 1 :=
  hl.zero_of_smallAxis hν ht (smallAxis hν ht) hs hq

/-- The observation scale tends to infinity along the whole sequence,
with no restriction on the growth rate of the pinning radius. -/
theorem Law.tendsto_zero {s q : ℕ → ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) :
    Tendsto (laws ν s q) atTop (𝓝 (zeroLaw 1)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, P, hψ, hw, hl⟩ := Law.extract_of_twist hν ht (s ∘ φ) (q ∘ φ)
    (fun i => hs (φ i)) (hq.comp hφ)
  have hz := hl.zero hν ht (fun _ => hs _) ((hq.comp hφ).comp hψ.tendsto_atTop)
  rw [hz] at hw
  exact ⟨ψ, hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
