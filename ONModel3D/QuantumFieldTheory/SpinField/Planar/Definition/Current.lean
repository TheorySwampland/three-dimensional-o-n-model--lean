module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.CurrentCorrelation
public import ONModel3D.QuantumFieldTheory.Infrastructure.Theory.Symmetry.NoetherCurrent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four

/-!
# The XY Noether current in the unit-charge convention

The spatial polarization is a polar vector. Internal reflections change
the sign of the current. The mixed three-point normalization follows the
ordered components in ising-iii/internal.md (1), (3) and X627.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Theory.Symmetry

/-- Polarization of a real two-component spin field. -/
abbrev SpinVector : Type := Fin 2 → ℝ

/-- XY has one infinitesimal generator. Its current has three spacetime components. -/
abbrev Label : Type := CurrentLabel 2 SpinVector Unit

/-- Real correlators of the two spin components and the polar vector current. -/
abbrev Mixed : Type := ScalarCurrentKernel 2 SpinVector Unit

/-- One component of the spin field in the fixed real basis. -/
def spin (i : Fin 2) : Label := .inl (Pi.single i 1)

/-- Contraction with the coordinate vector in direction i. -/
def vector (i : Fin 3) : Label := .inr ((), axis i)

/-- Orthogonal internal transformations act on the spin doublet and by
the determinant character on the current. -/
def internal (U : Matrix (Fin 2) (Fin 2) ℝ) : Label → Label
  | .inl v => .inl (U.mulVec v)
  | .inr (_, u) => .inr ((), U.det • u)

/-- The variation of a spin polarization is minus the rotation generator.
The adjoint action of SO(2) on its own current vanishes. -/
def vary : Label → Label
  | .inl v => .inl ![v 1, -v 0]
  | .inr _ => .inr ((), 0)

/-- Antisymmetric internal tensor with ε₀₁ = 1. -/
def orientation (i j : Fin 2) : ℝ :=
  if i = j then 0 else if i = 0 then 1 else -1

/-- The single-current three-point coefficient is −1/(4π) in the order
J, first real component, second real component. -/
def HasCurrentThreePoint (G : Mixed) (Δ : ℝ) : Prop :=
  ∀ i j : Fin 2, ∀ u x y : Point 2, u ≠ x → u ≠ y → x ≠ y → ∀ k : Fin 3,
    G 3 ![vector k, spin i, spin j] ![u, x, y] =
      -(orientation i j) / (4 * Real.pi) *
        ((inversion (x - u) k - inversion (y - u) k) /
          (radius (x - y) ^ (2 * Δ - 1) * radius (x - u) * radius (y - u)))

/-- The normalization in the conserved vector two-point function is C. -/
def HasCurrentTwoPoint (G : Mixed) (C : ℝ) : Prop :=
  ∀ i j : Fin 3, ∀ x y : Point 2, x ≠ y →
    let v := x - y
    G 2 ![vector i, vector j] ![x, y] =
      C * ((if i = j then 1 else 0) - 2 * v i * v j / radius v ^ 2) / radius v ^ 4

/-- The unit-charge current of the same normalized magnetic field.
All mixed Ward fluxes use this current. A particular lattice observable
or magnetic pair construction is not part of this property. -/
structure IsCurrentKernel (K : Kernel 2) (Δ C : ℝ) (G : Mixed) : Prop where
  positive : 0 < C
  magnetic : ∀ n l (x : Config 2 n), Function.Injective x → G n (spin ∘ l) x = K n l x
  conformal : ScalarCurrentKernel.IsConformal G (fun _ => Δ)
  linear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : SpinVector => G n (Function.update l i (.inl v)) x)
  symmetry : ∀ n l (x : Config 2 n), Function.Injective x →
    ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U.transpose * U = 1 → G n (internal U ∘ l) x = G n l x
  twoPoint : HasCurrentTwoPoint G C
  threePoint : HasCurrentThreePoint G Δ
  charge : HasInternalWardIdentity G (fun _ : Unit => vector) (fun _ => vary)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
