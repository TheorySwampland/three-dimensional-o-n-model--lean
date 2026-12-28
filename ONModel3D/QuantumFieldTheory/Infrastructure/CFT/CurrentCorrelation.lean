module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.PrimaryCorrelation

/-! Mixed primary correlations of scalar fields and conserved currents.
The current can carry any internal label. In spacetime dimension d + 1
the dimension of a conserved primary current is d. -/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction

/-- A scalar component or a current component with a vector polarization. -/
abbrev CurrentLabel (d : ℕ) (I A : Type*) : Type _ := I ⊕ (A × Point d)

/-- Arbitrary mixed products of scalars and currents at distinct points. -/
abbrev ScalarCurrentKernel (d : ℕ) (I A : Type*) : Type _ :=
  SeparatedKernel d (CurrentLabel d I A) ℝ

namespace ScalarCurrentKernel
variable {d : ℕ} {I A : Type*}

/-- Scaling weight of a scalar or a conserved vector primary. -/
def dimension (Δ : I → ℝ) : CurrentLabel d I A → ℝ
  | .inl i => Δ i
  | .inr _ => d

/-- Spacetime motions act only on the vector polarization. -/
def transform (Q : Frame d) : CurrentLabel d I A → CurrentLabel d I A
  | .inl i => .inl i
  | .inr (a, v) => .inr (a, Q.mulVec v)

/-- Linearity and the divergence equation at every current insertion. -/
def IsConserved (G : ScalarCurrentKernel d I A) : Prop :=
  ∀ n l (x : Config d n), Function.Injective x → ∀ (i : Fin n) (a : A),
    let insert := fun (v : Point d) (y : Point d) =>
      G n (Function.update l i (.inr (a, v))) (Function.update x i y)
    IsLinearMap ℝ (fun v => insert v (x i)) ∧
      ∑ j : Axis d, fderiv ℝ (insert (axis j)) (x i) (axis j) = 0

/-- Conformal current correlators. The internal Ward normalization is
an additional property of the action on the scalar fields. -/
structure IsConformal (G : ScalarCurrentKernel d I A) (Δ : I → ℝ) : Prop where
  correlations : IsPrimaryCorrelation G (dimension Δ) transform
  conserved : IsConserved G

end ScalarCurrentKernel
end QFTInfra.CFT
end
