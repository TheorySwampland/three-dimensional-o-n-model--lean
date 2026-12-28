module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.ConformalCovariance

/-!
# Euclidean correlation functions of scalar fields and the stress tensor

Each label specifies a real scalar field or a real polarization of one
symmetric stress tensor. These conditions concern distinct points.
The normalization of the stress tensor and the Ward identity at contact
require additional conditions. The reflection acts on both tensor indices.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open scoped ContDiff

/-- Mixed Euclidean correlation functions. A right summand denotes
contraction of the stress tensor against a matrix. -/
abbrev ScalarStressKernel (d : ℕ) (I : Type*) : Type _ :=
  SeparatedKernel d (I ⊕ Frame d) ℝ

namespace ScalarStressKernel

variable {d : ℕ} {I : Type*}

/-- A scalar has the specified dimension. The stress tensor has scaling
dimension equal to the spacetime dimension. -/
def dimension (Δ : I → ℝ) : I ⊕ Frame d → ℝ
  | .inl i => Δ i
  | .inr _ => (d : ℝ) + 1

/-- Transformation of tensor polarizations by the local orthogonal frame. -/
def transform (Q : Frame d) : I ⊕ Frame d → I ⊕ Frame d
  | .inl i => .inl i
  | .inr A => .inr (Q * A * Q.transpose)

/-- A finite product at distinct points in the positive-time half-space. -/
structure PositiveWord (d : ℕ) (I : Type*) where
  /-- Number of insertions, possibly zero. -/
  length : ℕ
  /-- Scalar labels or stress tensor polarizations. -/
  label : Fin length → I ⊕ Frame d
  /-- Insertion points. -/
  point : Config d length
  distinct : Function.Injective point
  positive : ∀ i, 0 < point i 0

variable (G : ScalarStressKernel d I)

/-- Time reflection of the first product, including its tensor indices.
The order of each product is immaterial for permutation-symmetric kernels. -/
def reflectedPairing (a b : PositiveWord d I) : ℝ :=
  let θ := reflection (axis (0 : Axis d))
  G (a.length + b.length) (Fin.append (transform θ ∘ a.label) b.label)
    (Fin.append (fun i => θ.mulVec (a.point i)) b.point)

/-- Reflection positivity for finite sums of real products, including
mixed orders and the empty product. -/
def IsReflectionPositive : Prop :=
  ∀ n (a : Fin n → PositiveWord d I) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * reflectedPairing G (a i) (a j)

/-- The polarized field is linear, symmetric, traceless and conserved
at each insertion away from the other points. -/
def IsConservedTraceless : Prop :=
  ∀ n (l : Fin n → I ⊕ Frame d) (x : Config d n), Function.Injective x →
    ∀ i : Fin n,
      let insert := fun (A : Frame d) (y : Point d) =>
        G n (Function.update l i (.inr A)) (Function.update x i y)
      IsLinearMap ℝ (fun A => insert A (x i)) ∧
      (∀ A, insert A.transpose (x i) = insert A (x i)) ∧
      insert 1 (x i) = 0 ∧
      ∀ b : Axis d, (∑ j : Axis d, fderiv ℝ (insert (Matrix.single j b 1)) (x i) (axis j)) = 0

/-- Primary covariance for all insertions under similarities and inversion.
This real Euclidean formulation includes orientation-reversing isometries. -/
def IsPrimary (Δ : I → ℝ) : Prop :=
  ∀ n (l : Fin n → I ⊕ Frame d) (x : Config d n), Function.Injective x →
    (∀ (Q : Frame d) (b : Point d) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      G n (transform Q ∘ l) (fun i => r • Q.mulVec (x i) + b) =
        r ^ (-(∑ i, dimension Δ (l i))) * G n l x) ∧
    ((∀ i, x i ≠ 0) →
      G n (fun i => transform (reflection (x i)) (l i)) (inversion ∘ x) =
        (∏ i, radius (x i) ^ (2 * dimension Δ (l i))) * G n l x)

/-- Conditions on a single family of mixed scalar and stress tensor
correlators. They do not prescribe products of coincident stress tensors. -/
structure IsConformal (Δ : I → ℝ) : Prop where
  smooth : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}
  permutation : ∀ n l (x : Config d n), Function.Injective x →
    ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x
  positive : IsReflectionPositive G
  primary : IsPrimary G Δ
  stress : IsConservedTraceless G

end ScalarStressKernel
end QFTInfra.CFT
end
