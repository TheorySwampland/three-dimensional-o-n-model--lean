module

public import ONModel3D.Definition.SpinSpectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Internal symmetry on a square cylinder

We use finite-dimensional complex representations of O(N), including
reflections. Internal degree records the first tensor power of the defining
representation containing the given type. The Casimir uses rotations at
unit angular speed, as in the bulk stiffness.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

open scoped InnerProductSpace

/-- The full internal orthogonal group. -/
abbrev GroupO (N : ℕ+) : Type := Matrix.orthogonalGroup (Fin N) ℝ

/-- Model space for a complex representation of dimension d. -/
abbrev Carrier (d : ℕ+) : Type := EuclideanSpace ℂ (Fin d)

/-- A linear action of the internal group. -/
abbrev Action (N d : ℕ+) : Type := Representation ℂ (GroupO N) (Carrier d)

variable {N d : ℕ+}

/-- A continuous irreducible unitary representation. -/
def IsType (R : Action N d) : Prop :=
  R.IsIrreducible ∧ (∀ v, Continuous (fun g => R g v)) ∧
    ∀ g v, ‖R g v‖ = ‖v‖

/-- A tensor with one standard complexified spin index for each slot. -/
abbrev Tensor (N : ℕ+) (J : Type) : Type := (J → Fin N) → ℂ

/-- The simultaneous action on every index of a tensor. -/
def rotate {J : Type} [Fintype J] [DecidableEq J] (g : GroupO N) (v : Tensor N J) : Tensor N J :=
  fun i => ∑ j : J → Fin N, (∏ a, (g.val (i a) (j a) : ℂ)) * v j

/-- Degree at most b means that R embeds into some tensor power of
integer order at most b. The zeroth power is the trivial representation. -/
def DegreeLE (R : Action N d) (b : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ b ∧ ∃ F : Carrier d →ₗ[ℂ] Tensor N (Fin n),
    Function.Injective F ∧ ∀ g v, F (R g v) = rotate g (F v)

/-- Matrix rotating coordinate i towards coordinate j and fixing the
orthogonal complement. Used only for i < j. -/
def plane (i j : Fin N) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b =>
    if a = b then (if a = i ∨ a = j then Real.cos t else 1)
    else if a = j ∧ b = i then Real.sin t
    else if a = i ∧ b = j then -Real.sin t else 0

/-- The scalar of the negative sum of the squared infinitesimal rotations.
Each unordered coordinate pair occurs once. -/
def HasCasimir (R : Action N d) (c : ℝ) : Prop :=
  ∃ D : Fin N → Fin N → Module.End ℂ (Carrier d),
    (∀ i j, i < j → ∃ r : ℝ → GroupO N, (∀ t, (r t).val = plane i j t) ∧
      ∀ v, HasDerivAt (fun t => R (r t) v) (D i j v) 0) ∧
    ∀ v, -(∑ i, ∑ j ∈ Finset.Ioi i, D i j (D i j v)) = (c : ℂ) • v

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
end
