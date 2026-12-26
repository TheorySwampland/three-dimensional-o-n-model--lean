module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup

/-! Keep the two narrow factors in every term of the two-cluster
comparison. The scales a, b', c stand for ordinary near, intermediate
and far two-point bounds. L and R are the full four-point costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian StatisticalMechanics.PhaseDiagram Filter QFTInfra.Foundation
open scoped Topology

variable {I : Type} {ν : State}

structure Price (a b' c K L R : ℝ) : Prop where
  near : 0 < a
  middle : 0 < b'
  far : 0 < c
  ratio : 0 < K
  left : 0 < L
  right : 0 < R
  ordered : b' ≤ a

structure ReturnCost (A : Table I) (P Q : I × I) (s t : I)
    (a c L R : ℝ) : Prop where
  close_far : f A (P.1,s) (Q.1,t) ≤ c * a
  close : a * f A P (Q.1,t) ≤ c * L
  remote : f A (P.1,s) Q ≤ R

structure UpperCost (A : Table I) (P Q T U : I × I) (a b' K L R : ℝ) : Prop where
  inner : a ≤ K * g A P.1 T.1
  near : f A P T ≤ L
  far : f A Q U ≤ R
  left : ∀ i ∈ [U.1,U.2], a * f A P (T.1,i) ≤ b' * L
  right : f A Q T ≤ R
  both : ∀ u ∈ [T.1,T.2], ∀ i ∈ [U.1,U.2], f A Q (u,i) ≤ R ∧ f A Q (i,u) ≤ R
  pair : ∀ u ∈ [T.1,T.2], g A P.1 u ≤ a
  small : ∀ i ∈ [U.1,U.2], g A P.1 i ≤ b'

structure Costs (A : Table I) (P Q T U : I × I) (a b' c K L R : ℝ) : Prop
    extends UpperCost A P Q T U a b' K L R where
  outer : c ≤ K * g A P.1 Q.1
  direct : a^2 * f A P Q ≤ L * R
  inter : ∀ u ∈ [T.1,T.2], ∀ i ∈ [U.1,U.2], g A u i ≤ b'
  charge : ∀ u ∈ [T.1,T.2], ∀ i ∈ [U.1,U.2], ReturnCost A P Q i u a c L R

structure Signs (A : Table I) (P T U : I × I) : Prop where
  near : 0 ≤ f A P T
  left : ∀ i ∈ [U.1,U.2], 0 ≤ f A P (T.1,i)
  narrow : ∀ u ∈ [T.1,T.2], 0 ≤ g A P.1 u
  wide : ∀ i ∈ [U.1,U.2], 0 ≤ g A P.1 i

structure Moves (A : Table I) (P Q T U : I × I) : Prop where
  main : Up A P Q T U
  straight : Remove A Q P.1 U T.1
  other : ∀ i ∈ [U.1,U.2], Remove A Q P.1 T i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
end
