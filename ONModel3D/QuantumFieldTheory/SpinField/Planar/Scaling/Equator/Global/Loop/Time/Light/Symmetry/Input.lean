module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.RectangleCollar
public import UniqueCFT.Geometry.Wedge.Conjugate
public import UniqueCFT.Entropy.WordAlgebra

/-! # Magnetic multipliers and interior transformations with exterior records -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Lower.Contact (openSquare)
open UniqueCFT.Entropy.PulseWord.Algebra (join meet)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The magnetic multipliers acting on the entire physical space. The vacuum
generates precisely the magnetic image under these multipliers. -/
structure Magnetic (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (j : E →ₗᵢ[ℂ] H) (D : VonNeumannAlgebra H) : Prop where
  masa : D.commutant = D
  localize : ∀ X : H →L[ℂ] H, (∀ C : Set ℂ, IsOpen C → Bornology.IsBounded C →
    ∀ A ∈ M C, A ∈ D → Commute X A) → X ∈ D.commutant
  span : closure (Set.range fun A : D => A.val Ω) = Set.range j

/-- The exterior record algebra of a square frame. -/
def remote (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (r : ℝ) :
    VonNeumannAlgebra H :=
  meet D (M (openSquare 0 r)).commutant

/-- Inside a frame a transformed square can be read in a slightly larger
square together with the exterior record. -/
def Inside (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (r : ℝ)
    (u : Motion H) : Prop :=
  ∀ (z : ℂ) (a b : ℝ), 0 < a → a < b → closure (openSquare z b) ⊆ openSquare 0 r →
    conjugate u (M (openSquare z a)) ≤ join (M (openSquare z b)) (remote M D r)

/-- A vector outside the magnetic image is moved by a definite amount
in every frame. The choice of motion can depend on the frame and vector. -/
def Frames (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (j : E →ₗᵢ[ℂ] H) (D : VonNeumannAlgebra H) : Prop :=
  ∀ x ∉ Set.range j, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r →
    ∃ u : Motion H, u.toLinearIsometry.toContinuousLinearMap ∈ D ∧ u Ω = Ω ∧
      ε ≤ ‖u x - x‖ ∧ Inside M D r u ∧ Inside M D r u⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
