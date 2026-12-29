module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.StressTensorCorrelation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation

/-! A stress tensor from a single bounded local observable of the XY
model. The choice of an explicit stencil and the rate at which other
observables approach a multiple of it are separate problems. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open Critical NonGaussian MeasureTheory QFTInfra.Foundation QFTInfra.CFT

/-- A matrix-valued reading at the origin on the unit lattice. -/
abbrev LocalTensor : Type := SpinConfiguration 2 → Frame 2

/-- One finite support, fixed in lattice units, for both cubic components.
The tensor is a singlet of the internal O(2) and is covariant under the
signed permutations of the three spatial axes. -/
structure IsLocalTensor (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : LocalTensor) : Prop where
  support : ∃ r : ℕ, ∀ σ τ, (∀ x ∈ box r, σ x = τ x) → U σ = U τ
  measurable : ∀ i j, Measurable (fun σ => U σ i j)
  bounded : ∃ c : ℝ, ∀ σ i j, |U σ i j| ≤ c
  centered : ∀ i j, (∫ σ, U σ i j ∂ν.toMeasure) = 0
  symmetric : ∀ σ, (U σ).IsSymm
  traceless : ∀ σ, (U σ).trace = 0
  internal : ∀ (R : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ τ : SpinConfiguration 2),
    (∀ x, (τ x).val = R (σ x).val) → U τ = U σ
  cubic : ∀ (Q : Matrix (Fin 3) (Fin 3) ℤ), Q.transpose * Q = 1 →
    ∀ σ, let R : Frame 2 := Q.map Int.cast
         U (σ ∘ Q.transpose.mulVec) = R * U σ * R.transpose

/-- The fixed observable translated to p and tested against A.
Its scaling dimension is three. -/
def tensorValue (U : LocalTensor) (a : Spacing) (A : Frame 2)
    (p : Site) (σ : SpinConfiguration 2) : ℝ :=
  a.val⁻¹ ^ 3 * ∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j

/-- The two spin labels and one stress tensor in the same lattice units. -/
def stressObservable (z : Spacing → Spacing) (U : LocalTensor) :
    LatticeObservable (Fin 2 ⊕ Frame 2)
  | a, .inl i, p, σ => spinValue z a (Pi.single i 1) p σ
  | a, .inr A, p, σ => tensorValue U a A p σ

/-- Ward-normalized stress two-point function for traceless symmetric
polarizations. C is the coefficient measured on the same mixed kernel. -/
def HasStressCoefficient (G : ScalarStressKernel 2 (Fin 2)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ y : Point 2, y ≠ 0 → ∀ A B : Frame 2, A.IsSymm → A.trace = 0 →
    B.IsSymm → B.trace = 0 →
    let Q := QFTInfra.CFT.reflection y
    G 2 ![.inr A, .inr B] ![0, y] =
      C * (∑ i, ∑ j, A i j * (Q * B * Q.transpose) i j) / radius y ^ 6

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
end
