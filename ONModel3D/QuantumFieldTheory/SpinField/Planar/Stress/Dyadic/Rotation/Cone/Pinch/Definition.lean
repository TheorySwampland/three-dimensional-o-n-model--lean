module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit

/-! # Dense families of vectors giving actual lattice moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open scoped InnerProductSpace

/-- The first `n` positions are the repeated insertions. Each pair of
successive time coordinates is separated by at least `s` steps. The
other `b` positions, including all endpoint words, are unrestricted. -/
def Spaced {n b : ℕ} (t : Fin 3) (s : ℕ) (x : Fin (n+b) → Site) : Prop :=
  ∀ i j : Fin n, i < j →
    ((j.val - i.val : ℕ) : ℤ) * (s:ℤ) ≤ x (j.castAdd b) t - x (i.castAdd b) t

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only diagonal moments of the generating vectors are needed. All
component labels and the positions of the two exterior words are free. -/
def Realizes {ι : Type*} (ν : Grid.Law) (t : Fin 3) (V : ι → H)
    (B : ℕ → H →L[ℂ] H) : Prop :=
  ∀ a : ι, ∃ b : ℕ, ∀ s k : ℕ, 1 ≤ s →
    ∃ (l : Fin (2*k+b) → Fin 2) (x : Fin (2*k+b) → Site),
      Spaced (n := 2*k) (b := b) t s x ∧
      ⟪V a, ((B s)^(2*k)) (V a)⟫_ℂ = (spinMoment ν l x : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
