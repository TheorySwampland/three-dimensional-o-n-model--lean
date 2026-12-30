module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Entropy.Pulse.Net

/-! Spherical rotations in a stereographic chart. The equator has
planar radius two. Covariance is required only for bounded open regions
whose closures avoid the pole of the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Set
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ComplexConjugate

/-- The fractional linear action for the pair of spin coordinates a, b. -/
def rotateSphere (a b z : ℂ) : ℂ := 2*(a*z/2 + b)/(-conj b*z/2 + conj a)

/-- A rotation fixes the vacuum and all source vectors simultaneously. -/
def Rotations {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 → ∃ u : Motion H, u G.vacuum = G.vacuum ∧
    (∀ T, u (ξ T) = ξ T) ∧ ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A →
      Bornology.IsBounded (rotateSphere a b '' A) →
      (∀ z ∈ closure A, -conj b*z/2 + conj a ≠ 0) →
      conjugate u (planeNet G.net A) = planeNet G.net (rotateSphere a b '' A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
