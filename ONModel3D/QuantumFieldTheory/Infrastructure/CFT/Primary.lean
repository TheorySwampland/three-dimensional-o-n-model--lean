module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Euclidean
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Conformal action on local fields

A field is its state at the origin. The local field space is algebraic:
null descendants have already been identified with zero. The translation
maps generate the physical descendants, including their linear relations.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation

/-- A Cartesian direction in Euclidean spacetime. -/
abbrev Axis (d : ℕ) : Type := Fin (d + 1)

/-- Matrices on the tangent space. Constraints on the frame are specified separately. -/
abbrev Frame (d : ℕ) : Type := Matrix (Axis d) (Axis d) ℝ

/-- A proper rotation. No parity symmetry is assumed. -/
def IsRotation {d : ℕ} (Q : Frame d) : Prop := Q.transpose * Q = 1 ∧ Q.det = 1

/-- Local generators in the radial convention K = P†. -/
structure ConformalAction (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Dilatations. -/
  D : V →ₗ[ℂ] V
  /-- Translation derivatives. -/
  P : Axis d → V →ₗ[ℂ] V
  /-- Special conformal generators at the origin. -/
  K : Axis d → V →ₗ[ℂ] V
  /-- Infinitesimal rotations in the ij plane, sending the j axis towards the i axis. -/
  M : Axis d → Axis d → V →ₗ[ℂ] V
  /-- Rotation group action, used only for matrices in SO(d+1). -/
  rotate : Frame d → V →ₗ[ℂ] V

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Fields at a fixed radial energy. -/
def IsHomogeneous (A : ConformalAction d V) (Δ : ℝ) (v : V) : Prop :=
  A.D v = (Δ : ℂ) • v

/-- Membership in the lowest-weight space. Zero is allowed so that all
polarizations and arbitrary linear combinations can be tested. -/
def IsPrimary (A : ConformalAction d V) (Δ : ℝ) (v : V) : Prop :=
  IsHomogeneous A Δ v ∧ ∀ i, A.K i v = 0

/-- All physical descendants at precisely the indicated level, starting
with a primary rotation multiplet at level zero. -/
def descendantSpace (A : ConformalAction d V) (S : Submodule ℂ V) : ℕ → Submodule ℂ V
  | 0 => S
  | n + 1 => ⨆ i, (descendantSpace A S n).map (A.P i)

/-- The rotation subspace is nonzero, invariant and irreducible over ℂ. -/
def IsIrreducibleSpin (A : ConformalAction d V) (S : Submodule ℂ V) : Prop :=
  S ≠ ⊥ ∧ (∀ Q, IsRotation Q → ∀ v ∈ S, A.rotate Q v ∈ S) ∧
    ∀ U : Submodule ℂ V, U ≤ S → (∀ Q, IsRotation Q → ∀ v ∈ U, A.rotate Q v ∈ U) →
      U = ⊥ ∨ U = S

end QFTInfra.CFT
end
