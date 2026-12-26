module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Symmetry
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The transverse oscillator multiplicity

Each nonzero integer wave vector carries a copy of the complexified plane
perpendicular to the first spin axis. Tensors are symmetric within each
momentum. The empty occupation gives the trivial one-dimensional module.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

/-- Transverse momentum in integer Fourier labels. -/
abbrev Momentum : Type := Fin 2 → ℤ

/-- The constant mode belongs to the collective rotation, so the oscillators
are indexed by nonzero momenta. -/
abbrev Mode : Type := {p : Momentum // p ≠ 0}

/-- Finite bosonic occupation numbers, with k and -k distinguished. -/
abbrev Occupation : Type := Mode →₀ ℕ

/-- The sum of the frequencies 2π times the Euclidean lengths. -/
def frequency (a : Occupation) : ℝ :=
  2 * Real.pi * a.sum fun k n => Real.sqrt (∑ i, (k.val i : ℝ) ^ 2) * n

/-- Momentum of the oscillator state before reduction modulo the width. -/
def totalMomentum (a : Occupation) : Momentum :=
  a.sum fun k n => n • k.val

/-- A tensor slot specifies an occupied mode and one copy of that mode. -/
abbrev Slot (a : Occupation) : Type := Σ k : ↥a.support, Fin (a k.val)

variable {N d : ℕ+}

/-- Symmetric tensors in the transverse coordinates, with a separate
symmetrization for each mode. Coordinate zero is the fixed spin axis. -/
def IsPolarization (a : Occupation) (v : Tensor N (Slot a)) : Prop :=
  (∀ i, (∃ t, i t = 0) → v i = 0) ∧
    ∀ π : Equiv.Perm (Slot a), (∀ t, (π t).1 = t.1) → ∀ i, v (i ∘ π) = v i

/-- Multiplicity space for the restriction of R to the full stabilizer
O(N-1). The conditions on the linear maps are homogeneous and linear. -/
def branchingSpace (R : Action N d) (a : Occupation) :
    Submodule ℂ (Carrier d →ₗ[ℂ] Tensor N (Slot a)) :=
  Submodule.span ℂ {F | (∀ x, IsPolarization a (F x)) ∧
    ∀ g : GroupO N, (∀ i, g.val i 0 = if i = 0 then 1 else 0) →
      ∀ x, F (R g x) = rotate g (F x)}

/-- Number of copies of the internal type, without a factor of its dimension. -/
def multiplicity (R : Action N d) (a : Occupation) : ℕ :=
  Module.finrank ℂ (branchingSpace R a)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
end
