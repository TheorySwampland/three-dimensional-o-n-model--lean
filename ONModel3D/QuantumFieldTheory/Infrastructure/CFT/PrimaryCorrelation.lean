module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.ConformalCovariance
public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Reflection

/-! Bosonic primary correlators in a Euclidean theory admitting reflections.
Scalar, vector and tensor insertions can occur in any order. -/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open scoped ContDiff

variable {d : ℕ} {I : Type*}

/-- Full orthogonal covariance, scale covariance and inversion off the
diagonals and the inversion pole. A polarization transforms by the
orthogonal part of the differential at its own insertion point. -/
structure PrimaryCovariance (G : SeparatedKernel d I ℝ) (weight : I → ℝ)
    (act : Frame d → I → I) : Prop where
  similarity : ∀ n l (x : Config d n), Function.Injective x →
    ∀ (Q : Frame d) (u : Point d) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
    G n (act Q ∘ l) (fun i => r • Q.mulVec (x i) + u) =
      r ^ (-(∑ i, weight (l i))) * G n l x
  inversion : ∀ n l (x : Config d n), Function.Injective x → (∀ i, x i ≠ 0) →
    G n (fun i => act (reflection (x i)) (l i)) (CFT.inversion ∘ x) =
      (∏ i, radius (x i) ^ (2 * weight (l i))) * G n l x

/-- Common conditions for real bosonic primaries. Contact terms,
conservation, internal symmetry and normalization are specified separately. -/
structure IsPrimaryCorrelation (G : SeparatedKernel d I ℝ) (weight : I → ℝ)
    (act : Frame d → I → I) : Prop where
  smooth : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}
  permutation : ∀ n l (x : Config d n), Function.Injective x →
    ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x
  positive : let θ := reflection (axis (0 : Axis d))
             SeparatedKernel.IsReflectionPositive G θ.mulVec (act θ)
  primary : PrimaryCovariance G weight act

end QFTInfra.CFT
end
